//! Witness loading for Falcon algebraic-check IOP benchmarks and tests.

use crate::{
    field::{falcon::Fp12289, field::Field},
    ring_iop::{
        ntt::{matmul, ntt},
        ring_ops::ring_mul_negacyclic_ntt_with_omegas,
        test_vectors::falcon_multisig as tv,
    },
};


type F = Fp12289;

pub const FALCON_RING_DEGREE: usize = tv::RING_DEGREE;
pub const FALCON_OMEGA_2N: F = Fp12289(tv::OMEGA_2N);
pub const FALCON_OMEGA_N: F = Fp12289(tv::OMEGA_N);
pub const FALCON_N_FIELD: F = Fp12289(tv::RING_DEGREE as u16);

/// Maximum batch size N = 2^mu; equals the number of committed Falcon signatures.
pub const MAX_NUM_SIGNATURES: usize = tv::NUM_SIGNERS;

const OMEGA_2N: F = FALCON_OMEGA_2N;
const OMEGA_N: F = FALCON_OMEGA_N;
const N_FIELD: F = FALCON_N_FIELD;

/// Raw Falcon multisignature witness over `F_p` before extension-field lifting.
pub struct FalconAlgebraicCheckWitness {
    pub ring_degree: usize,
    pub num_signers: usize,
    pub t: Vec<F>,
    pub s0: Vec<Vec<F>>,
    pub s1: Vec<Vec<F>>,
    pub s1_c: Vec<Vec<F>>,
    pub c: Vec<F>,
    pub c_inv: Vec<F>,
    pub h_c: Vec<Vec<F>>,
}

fn coeffs_from_row(row: &[u16]) -> Vec<F> {
    row.iter().map(|&c| Fp12289(c)).collect()
}

/// `C_{k, ell} = omega_2n^{(2k + 1) * ell}` flattened row-major.
fn crt_matrix(n: usize, omega_2n: F) -> Vec<F> {
    use crate::field::field::Field;
    let mut c = vec![F::ZERO; n * n];
    for k in 0..n {
        for ell in 0..n {
            c[k * n + ell] = omega_2n.power(((2 * k + 1) * ell) as u32);
        }
    }
    c
}

fn inverse_crt_matrix(n: usize, omega_2n: F) -> Vec<F> {
    use crate::field::field::Field;
    let omega_2n_inv = omega_2n.invert();
    let n_inv = Fp12289(n as u16).invert();
    let mut c_inv = vec![F::ZERO; n * n];
    for ell in 0..n {
        for k in 0..n {
            c_inv[ell * n + k] = n_inv * omega_2n_inv.power(((2 * k + 1) * ell) as u32);
        }
    }
    c_inv
}

/// Load the first `num_signatures` entries from committed Falcon test vectors.
pub fn load_from_test_vectors(num_signatures: usize) -> FalconAlgebraicCheckWitness {
    assert!(
        num_signatures.is_power_of_two(),
        "num_signatures must be a power of two, got {num_signatures}"
    );
    assert!(
        num_signatures <= MAX_NUM_SIGNATURES,
        "test vectors contain {MAX_NUM_SIGNATURES} signatures, requested {num_signatures}"
    );

    let n = tv::RING_DEGREE;
    let t = coeffs_from_row(&tv::T);
    let h: Vec<Vec<F>> = tv::H[..num_signatures]
        .iter()
        .map(|row| coeffs_from_row(row))
        .collect();
    let s0: Vec<Vec<F>> = tv::S0[..num_signatures]
        .iter()
        .map(|row| coeffs_from_row(row))
        .collect();
    let s1: Vec<Vec<F>> = tv::S1[..num_signatures]
        .iter()
        .map(|row| coeffs_from_row(row))
        .collect();

    for sigma in 0..num_signatures {
        let h_times_s1 = ring_mul_negacyclic_ntt_with_omegas(
            h[sigma].clone(),
            s1[sigma].clone(),
            n,
            OMEGA_2N,
            OMEGA_N,
            N_FIELD,
        );
        for j in 0..n {
            debug_assert_eq!(
                s0[sigma][j] + h_times_s1[j],
                t[j],
                "Falcon check s0 + s1*h = t failed at sigma={sigma}, coeff={j}"
            );
        }
    }


    let s1_c: Vec<Vec<F>> = s1
        .iter()
        .map(|s1_sigma| {
            let mut row = s1_sigma.clone();
            for i in 0..n {
                row[i] *= OMEGA_2N.power(i as u32);
            }
            ntt(&mut row, OMEGA_N);
            row
        })
        .collect();
    let c = crt_matrix(n, OMEGA_2N);
    let c_inv = inverse_crt_matrix(n, OMEGA_2N);
    let h_c: Vec<Vec<F>> = h.iter().map(|hi| matmul(&c, hi, n, n, 1)).collect();

    FalconAlgebraicCheckWitness {
        ring_degree: n,
        num_signers: num_signatures,
        t,
        s0,
        s1,
        s1_c,
        c,
        c_inv,
        h_c,
    }
}
