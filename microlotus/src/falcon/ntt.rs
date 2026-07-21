use crate::field::field::Field;

#[cfg(test)]
pub mod fermat {
    use crate::field::fermat::Fp257;

    pub type F = Fp257;
    pub const N: usize = 64;
    pub const OMEGA_2N: F = Fp257(42);
    pub const OMEGA_N: F = Fp257(222);
    pub const N_FIELD: F = Fp257(N as u16);
}

#[cfg(test)]
pub mod falcon {
    use crate::field::falcon::Fp12289;

    pub type F = Fp12289;
    pub const N: usize = 64;
    pub const OMEGA_2N: F = Fp12289(12149);
    pub const OMEGA_N: F = Fp12289(7311);
    pub const N_FIELD: F = Fp12289(N as u16);
}

#[inline]
pub fn bit_reverse(mut x: usize, bits: u32) -> usize {
    let mut r = 0usize;
    for _ in 0..bits {
        r = (r << 1) | (x & 1);
        x >>= 1;
    }
    r
}

pub fn ntt<F: Field>(vector: &mut [F], omega: F) {
    let n = vector.len();
    assert!(n.is_power_of_two());

    // bit rev perm
    let bits = (n as u64).ilog2() as u32;
    for i in 0..n {
        let j = bit_reverse(i, bits);
        if i < j {
            vector.swap(i, j);
        }
    }

    // precompute powers of omega
    let mut omega_pows = vec![F::ONE; n];
    for t in 1..n {
        omega_pows[t] = omega_pows[t - 1] * omega;
    }

    // ntt
    let mut size = 2;
    while size <= n {
        let half = size / 2;
        let step = n / size;
        let mut k = 0;
        while k < n {
            for j in 0..half {
                let u = vector[k + j];
                let v = vector[k + j + half] * omega_pows[j * step];
                vector[k + j] = u + v;
                vector[k + j + half] = u - v;
            }
            k += size;
        }

        size <<= 1;
    }
}

pub fn intt<F: Field>(vector: &mut [F], omega: F, n: F) {
    assert!(vector.len().is_power_of_two());

    // ntt w/ inverse omega
    ntt(vector, omega.invert());

    // scale
    let n_inv = n.invert();
    for x in vector.iter_mut() {
        *x = *x * n_inv;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{SeedableRng, rngs::StdRng};

    fn dft_matrix<F: Field>(n: usize, omega_n: F) -> Vec<F> {
        let mut dft_matrix = vec![vec![F::ZERO; n]; n];
        for i in 0..n {
            for j in 0..n {
                dft_matrix[i][j] = omega_n.power((i * j) as u32);
            }
        }

        dft_matrix.into_iter().flatten().collect()
    }

    fn matmul<F: Field>(
        a: &Vec<F>,
        b: &Vec<F>,
        a_rows: usize,
        a_cols: usize,
        b_cols: usize,
    ) -> Vec<F> {
        let mut result = vec![F::ZERO; a_rows * b_cols];
        for i in 0..a_rows {
            for j in 0..b_cols {
                for k in 0..a_cols {
                    result[i * b_cols + j] += a[i * a_cols + k] * b[k * b_cols + j];
                }
            }
        }

        result
    }

    fn assert_primitive_2n_root<F: Field>(omega_2n: F, two_n: usize) {
        for i in 1..(two_n - 1) {
            assert!(omega_2n.power(i as u32) != F::ONE);
        }
        assert!(omega_2n.power(two_n as u32) == F::ONE);
    }

    fn assert_primitive_n_root<F: Field>(omega_n: F, n: usize) {
        for i in 1..(n - 1) {
            assert!(omega_n.power(i as u32) != F::ONE);
        }
        assert!(omega_n.power(n as u32) == F::ONE);
    }

    fn assert_dft_matrix_matches_ntt<F: Field>(omega_n: F, n: usize) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let dft = dft_matrix(n, omega_n);
        let poly = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let poly_freq_dft_matrix = matmul(&dft, &poly, n, n, 1);

        let mut poly_freq_cooley_tukey = poly.clone();
        ntt(&mut poly_freq_cooley_tukey, omega_n);

        assert_eq!(poly_freq_cooley_tukey, poly_freq_dft_matrix);
    }

    fn assert_ntt_intt_roundtrip<F: Field>(omega_n: F, n_field: F, n: usize) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mut input = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let original_input = input.clone();

        ntt(&mut input, omega_n);
        intt(&mut input, omega_n, n_field);

        assert_eq!(input, original_input);
    }

    #[test]
    fn test_fermat_primitive_2n_root_of_unity() {
        assert_primitive_2n_root(fermat::OMEGA_2N, 2 * fermat::N);
    }

    #[test]
    fn test_fermat_primitive_n_root_of_unity() {
        assert_primitive_n_root(fermat::OMEGA_N, fermat::N);
    }

    #[test]
    fn test_fermat_dft_matrix() {
        assert_dft_matrix_matches_ntt(fermat::OMEGA_N, fermat::N);
    }

    #[test]
    fn test_fermat_ntt_intt_roundtrip() {
        assert_ntt_intt_roundtrip(fermat::OMEGA_N, fermat::N_FIELD, fermat::N);
    }

    #[test]
    fn test_falcon_primitive_2n_root_of_unity() {
        assert_primitive_2n_root(falcon::OMEGA_2N, 2 * falcon::N);
    }

    #[test]
    fn test_falcon_primitive_n_root_of_unity() {
        assert_primitive_n_root(falcon::OMEGA_N, falcon::N);
    }

    #[test]
    fn test_falcon_dft_matrix() {
        assert_dft_matrix_matches_ntt(falcon::OMEGA_N, falcon::N);
    }

    #[test]
    fn test_falcon_ntt_intt_roundtrip() {
        assert_ntt_intt_roundtrip(falcon::OMEGA_N, falcon::N_FIELD, falcon::N);
    }
}
