use crate::{
    core::utils::{inner_product},
    field::{fermat::Fp257, field::Field},
    circuits::swifft::reference::ntt
};

type F = Fp257;

const N: usize = 64;
const OMEGA_2N: F = Fp257(42 as u16);
const OMEGA_N: F = Fp257(222 as u16);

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

pub fn intt(vector: &mut [F], omega: F, n: F) {
    assert!(vector.len().is_power_of_two());

    // ntt w/ inverse omega
    ntt(vector, omega.invert());

    // scale
    let n_inv = n.invert();
    for x in vector.iter_mut() { *x = *x * n_inv; }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};

    fn circulant_matrix_ring_mul(a: &[F], b: &[F]) -> Vec<F> {
        debug_assert_eq!(a.len(), b.len());

        let n = a.len();
        let mut out = vec![F::ZERO; n];

        for row in 0..N {
            let mut acc = F::ZERO;

            for col in 0..N {
                // f-circulant matrix row indexing of (row, col) element of a
                let a_idx = match row >= col {
                    true => row - col,
                    false => N + row - col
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

    #[test]
    fn test_ring_multiplication() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let a_time = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b_time = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // twist vec for negacyclic convolution
        let mut twist_vector = vec![F::ONE];
        let mut acc = OMEGA_2N;
        for _ in 0..(N - 1) {
            twist_vector.push(acc);
            acc *= OMEGA_2N;
        }
        let mut a_freq = a_time.clone();
        let mut b_freq = b_time.clone();
        let mut c = vec![F::ZERO; N];
        for i in 0..N {
            a_freq[i] = a_freq[i] * twist_vector[i];
            b_freq[i] = b_freq[i] * twist_vector[i];
        }
        ntt(&mut a_freq, OMEGA_N);
        ntt(&mut b_freq, OMEGA_N);

        for i in 0..N {
            c[i] = a_freq[i] * b_freq[i];
        }
        intt(&mut c, OMEGA_N, Fp257(N as u16));
        for i in 0..N {
            c[i] = c[i] * twist_vector[i].invert();
        }
        

        let iter_vec = (0..8).map(|i| Fp257(i as u16)).collect::<Vec<F>>();
        println!("iter_vec: {:?}", iter_vec);

        let negative_one = -F::ONE;
        let a_times_b = circulant_matrix_ring_mul(&a_time, &b_time);

        assert_eq!(a_times_b, c);
    }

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