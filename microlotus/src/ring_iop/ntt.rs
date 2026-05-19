use crate::field::{fermat::Fp257, field::Field};

pub type F = Fp257;
pub const N: usize = 64;
pub const OMEGA_2N: F = Fp257(42 as u16);
pub const OMEGA_N: F = Fp257(222 as u16);

#[inline]
pub fn bit_reverse(mut x: usize, bits: u32) -> usize {
    let mut r = 0usize;
    for _ in 0..bits {
        r = (r << 1) | (x & 1);
        x >>= 1;
    }
    r
}

pub fn ntt(vector: &mut [F], omega: F) {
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

pub fn intt(vector: &mut [F], omega: F, n: F) {
    assert!(vector.len().is_power_of_two());

    // ntt w/ inverse omega
    ntt(vector, omega.invert());

    // scale
    let n_inv = n.invert();
    for x in vector.iter_mut() {
        *x = *x * n_inv;
    }
}

pub fn dft_matrix(n: usize, omega_n: F) -> Vec<F> {
    let mut dft_matrix = vec![vec![F::ZERO; n]; n];
    for i in 0..n {
        for j in 0..n {
            dft_matrix[i][j] = omega_n.power((i * j) as u32);
        }
    }

    dft_matrix.into_iter().flatten().collect()
}

pub fn matmul(a: &Vec<F>, b: &Vec<F>, a_rows: usize, a_cols: usize, b_cols: usize) -> Vec<F> {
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

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{SeedableRng, rngs::StdRng};

    #[test]
    fn test_primitive_2n_root_of_unity() {
        for i in 1..(2 * N - 1) {
            assert!(OMEGA_2N.power(i as u32) != F::ONE);
        }
        assert!(OMEGA_2N.power(2 * N as u32) == F::ONE);
    }

    #[test]
    fn test_primitive_n_root_of_unity() {
        for i in 1..(N - 1) {
            assert!(OMEGA_N.power(i as u32) != F::ONE);
        }
        assert!(OMEGA_N.power(N as u32) == F::ONE);
    }

    #[test]
    fn test_dft_matrix() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let dft_matrix = dft_matrix(N, OMEGA_N);
        let poly = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // compute ntt of poly by direct dft matrix mul
        let poly_freq_dft_matrix = matmul(&dft_matrix, &poly, N, N, 1);

        // compute ntt of poly using cooley-tukey
        let mut poly_freq_cooley_tukey = poly.clone();
        ntt(&mut poly_freq_cooley_tukey, OMEGA_N);

        assert_eq!(poly_freq_cooley_tukey, poly_freq_dft_matrix);
    }

    #[test]
    fn test_ntt_intt_roundtrip() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mut input = (0..(N)).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let original_input = input.clone();

        ntt(&mut input, OMEGA_N);
        intt(&mut input, OMEGA_N, Fp257(N as u16));

        assert_eq!(input, original_input);
    }
}
