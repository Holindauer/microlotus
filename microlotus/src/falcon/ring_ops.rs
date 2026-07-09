use crate::{
    falcon::ntt::{intt, ntt},
    field::field::Field,
};

/// Builds an nxn f-circulant matrix for n-d vector a w/ f
pub fn f_circulant_matrix<F: Field>(a: &[F], f: F) -> Vec<Vec<F>> {
    let n = a.len();
    let mut matrix = vec![vec![F::ZERO; n]; n];

    for row in 0..n {
        for col in 0..n {
            // f-circulant matrix row indexing of (row, col) element of a
            let a_idx = match row >= col {
                true => row - col,
                false => n + row - col,
            };

            // determine if we are in the f triangle, if so select
            // -1 for the skew matrix property
            match row >= col {
                true => matrix[row][col] = a[a_idx],
                false => matrix[row][col] = f * a[a_idx],
            };
        }
    }

    matrix
}

/// Computes a ring multiplication via f-circulant matrix-vector product technique
pub fn circulant_matrix_ring_mul<F: Field>(a: &[F], b: &[F]) -> Vec<F> {
    debug_assert_eq!(a.len(), b.len());

    let n = a.len();
    let mut out = vec![F::ZERO; n];

    for row in 0..n {
        let mut acc = F::ZERO;

        for col in 0..n {
            // f-circulant matrix row indexing of (row, col) element of a
            let a_idx = match row >= col {
                true => row - col,
                false => n + row - col,
            };

            // determine if we are in the f triangle, if so select
            // -1 for the skew matrix property
            let sign = if row >= col { F::ONE } else { -F::ONE };

            // acc into the output vector
            acc += sign * a[a_idx] * b[col];
        }

        out[row] = acc;
    }

    out
}

/// Negacyclic ring multiply via NTT with caller-supplied roots.
pub fn ring_mul_negacyclic_ntt_with_omegas<F: Field>(
    mut a: Vec<F>,
    mut b: Vec<F>,
    n: usize,
    omega_2n: F,
    omega_n: F,
    n_field: F,
) -> Vec<F> {
    // build twist vec for negacyclic convolution
    let mut twist_vector = vec![F::ONE];
    let mut acc = omega_2n;
    for _ in 0..(n - 1) {
        twist_vector.push(acc);
        acc *= omega_2n;
    }

    // apply twist to a, b
    let mut c = vec![F::ZERO; n];
    for i in 0..n {
        a[i] = a[i] * twist_vector[i];
        b[i] = b[i] * twist_vector[i];
    }

    // ntt, a, b
    ntt(&mut a, omega_n);
    ntt(&mut b, omega_n);

    // hadamard product a and b in frequency domain, producing c = ab in freq domain
    for i in 0..n {
        c[i] = a[i] * b[i];
    }

    // intt c
    intt(&mut c, omega_n, n_field);

    // untwist
    for i in 0..n {
        c[i] = c[i] * twist_vector[i].invert();
    }

    c
}

#[cfg(test)]
#[allow(non_snake_case)]
mod tests {
    use super::*;
    use crate::falcon::ntt;
    use rand::{SeedableRng, rngs::StdRng};

    fn assert_ring_multiplications_match<F: Field>(
        n: usize,
        omega_2n: F,
        omega_n: F,
        n_field: F,
        seed: u64,
    ) {
        let mut rng = StdRng::seed_from_u64(seed);

        let a = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let c_by_ntt = ring_mul_negacyclic_ntt_with_omegas(
            a.clone(),
            b.clone(),
            n,
            omega_2n,
            omega_n,
            n_field,
        );
        let a_times_b = circulant_matrix_ring_mul(&a, &b);

        assert_eq!(a_times_b, c_by_ntt);
    }

    #[test]
    fn test_fermat_ring_multiplications_match() {
        assert_ring_multiplications_match(
            ntt::fermat::N,
            ntt::fermat::OMEGA_2N,
            ntt::fermat::OMEGA_N,
            ntt::fermat::N_FIELD,
            0,
        );
    }

    #[test]
    fn test_falcon_ring_multiplications_match() {
        assert_ring_multiplications_match(
            ntt::falcon::N,
            ntt::falcon::OMEGA_2N,
            ntt::falcon::OMEGA_N,
            ntt::falcon::N_FIELD,
            0,
        );
    }
}
