//! Falcon CRT / twisted-NTT conversion helpers.

use crate::{falcon::ring_ops::ntt::ntt, field::field::Field};

/// `C_{k, ell} = omega_2n^{(2k + 1) * ell}` flattened row-major.
pub(crate) fn crt_matrix<F: Field>(n: usize, omega_2n: F) -> Vec<F> {
    assert!(n.is_power_of_two());
    let mut c = vec![F::ZERO; n * n];
    for k in 0..n {
        for ell in 0..n {
            c[k * n + ell] = omega_2n.power(((2 * k + 1) * ell) as u32);
        }
    }
    c
}

/// Inverse of [`crt_matrix`], flattened row-major as `(ell, k)`.
pub(crate) fn inverse_crt_matrix<F: Field>(n: usize, omega_2n: F) -> Vec<F> {
    assert!(n.is_power_of_two() && n > 0);
    let omega_2n_inv = omega_2n.invert();
    let mut n_field = F::ONE;
    for _ in 0..n.trailing_zeros() {
        n_field = n_field + n_field;
    }
    let n_inv = n_field.invert();
    let mut c_inv = vec![F::ZERO; n * n];
    for ell in 0..n {
        for k in 0..n {
            c_inv[ell * n + k] = n_inv * omega_2n_inv.power(((2 * k + 1) * ell) as u32);
        }
    }
    c_inv
}

/// Apply the same forward CRT convention as [`crt_matrix`] via twist + NTT.
pub(crate) fn forward_crt<F: Field>(coeffs: &[F], omega_2n: F, omega_n: F) -> Vec<F> {
    assert!(coeffs.len().is_power_of_two());
    let mut out = coeffs.to_vec();
    let mut twist = F::ONE;
    for value in &mut out {
        *value *= twist;
        twist *= omega_2n;
    }
    ntt(&mut out, omega_n);
    out
}
