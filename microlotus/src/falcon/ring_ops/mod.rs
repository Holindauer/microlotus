pub mod crt;
pub mod ntt;

use crate::{
    falcon::ring_ops::ntt::{intt, ntt},
    field::field::Field,
};

/// Slow reference: f-circulant matrix-vector product (tests only).
#[cfg(test)]
pub(crate) fn circulant_matrix_ring_mul<F: Field>(a: &[F], b: &[F]) -> Vec<F> {
    assert_eq!(a.len(), b.len());
    assert!(a.len().is_power_of_two());

    let n = a.len();
    let mut out = vec![F::ZERO; n];
    for row in 0..n {
        let mut acc = F::ZERO;
        for col in 0..n {
            let a_idx = if row >= col { row - col } else { n + row - col };
            let sign = if row >= col { F::ONE } else { -F::ONE };
            acc += sign * a[a_idx] * b[col];
        }
        out[row] = acc;
    }
    out
}

/// Negacyclic ring multiply via twist + NTT.
pub(crate) fn ring_mul_negacyclic_ntt<F: Field>(
    a: &[F],
    b: &[F],
    omega_2n: F,
    omega_n: F,
) -> Vec<F> {
    assert_eq!(a.len(), b.len());
    let n = a.len();
    assert!(n.is_power_of_two());

    let mut a = a.to_vec();
    let mut b = b.to_vec();
    let mut twist = F::ONE;
    for i in 0..n {
        a[i] *= twist;
        b[i] *= twist;
        twist *= omega_2n;
    }

    ntt(&mut a, omega_n);
    ntt(&mut b, omega_n);

    let mut c = vec![F::ZERO; n];
    for i in 0..n {
        c[i] = a[i] * b[i];
    }
    intt(&mut c, omega_n);

    let mut twist = F::ONE;
    for i in 0..n {
        c[i] *= twist.invert();
        twist *= omega_2n;
    }
    c
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::falcon::ring_ops::ntt;
    use rand::{SeedableRng, rngs::StdRng};

    fn assert_ring_multiplications_match<F: Field>(n: usize, omega_2n: F, omega_n: F, seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        let a = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let c_by_ntt = ring_mul_negacyclic_ntt(&a, &b, omega_2n, omega_n);
        let a_times_b = circulant_matrix_ring_mul(&a, &b);
        assert_eq!(a_times_b, c_by_ntt);
    }

    #[test]
    fn test_fermat_ring_multiplications_match() {
        assert_ring_multiplications_match(
            ntt::fermat::N,
            ntt::fermat::OMEGA_2N,
            ntt::fermat::OMEGA_N,
            0,
        );
    }

    #[test]
    fn test_falcon_ring_multiplications_match() {
        assert_ring_multiplications_match(
            ntt::falcon::N,
            ntt::falcon::OMEGA_2N,
            ntt::falcon::OMEGA_N,
            0,
        );
    }
}
