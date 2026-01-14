use crate::{
    core::utils::{inner_product},
    field::{fermat::Fp257, field::Field},
    circuits::swifft::reference::ntt
};

type F = Fp257;

const N: usize = 64;
const OMEGA_2N: F = Fp257(42 as u16);
const OMEGA_N: F = Fp257(222 as u16);

fn f_circulant_matrix() {

}

fn dft_matrix(n: usize, omega_n: F) -> Vec<F> {
    let mut dft_matrix = vec![vec![F::ZERO; n]; n];
    for i in 0..n {
        for j in 0..n {
            dft_matrix[i][j] = omega_n.power((i * j) as u32);
        }
    }

    dft_matrix.into_iter().flatten().collect()
}

fn matmul(a: &Vec<F>, b: &Vec<F>, a_rows: usize, a_cols: usize, b_cols: usize) -> Vec<F> {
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
    use rand::{rngs::StdRng, SeedableRng};

    #[test]
    fn test_primitive_2n_root_of_unity() {
        for i in 1..(2 * N - 1) { assert!(OMEGA_2N.power(i as u32) != F::ONE); }
        assert!(OMEGA_2N.power(2 * N as u32) == F::ONE);
    }

    #[test]
    fn test_primitive_n_root_of_unity() {
        for i in 1..(N - 1) { assert!(OMEGA_N.power(i as u32) != F::ONE); }
        assert!(OMEGA_N.power(N as u32) == F::ONE);
    }

    #[test]
    fn test() {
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
}