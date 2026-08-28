use crate::{core::utils::batch_invert, field::field::Field, profile};

#[cfg(test)]
pub mod falcon {
    use crate::field::falcon::Fp12289;

    pub const N: usize = 64;
    pub const OMEGA_2N: Fp12289 = Fp12289(12149);
    pub const OMEGA_N: Fp12289 = Fp12289(7311);
}

/// Cached twiddles, twists, and bit-reversal for a fixed-length negacyclic NTT.
///
/// This is not a generic FFT planner: one plan per `(n, ω_{2n}, ω_n)`.
pub struct NttPlan<F: Field> {
    pub n: usize,
    twiddles: Vec<F>,
    inv_twiddles: Vec<F>,
    pub twist: Vec<F>,
    pub inv_twist: Vec<F>,
    bitrev: Vec<usize>,
    n_inv: F,
}

impl<F: Field> NttPlan<F> {
    /// Three field inversions, batched into one (`ω_n`, `ω_{2n}`, `n`).
    pub fn new(n: usize, omega_2n: F, omega_n: F) -> Self {
        assert!(n.is_power_of_two() && n > 0);
        debug_assert_eq!(
            omega_2n * omega_2n,
            omega_n,
            "NttPlan: omega_n must be omega_2n^2"
        );
        debug_assert_eq!(
            omega_n.power(n as u32),
            F::ONE,
            "NttPlan: omega_n must be an n-th root of unity"
        );
        let bits = n.ilog2();
        let bitrev: Vec<usize> = (0..n).map(|i| bit_reverse(i, bits)).collect();

        let mut n_field = F::ONE;
        for _ in 0..n.trailing_zeros() {
            n_field = n_field + n_field;
        }
        let invs = batch_invert(&[omega_n, omega_2n, n_field]);
        let omega_n_inv = invs[0];
        let omega_2n_inv = invs[1];
        let n_inv = invs[2];

        let mut twiddles = vec![F::ONE; n];
        let mut inv_twiddles = vec![F::ONE; n];
        for t in 1..n {
            twiddles[t] = twiddles[t - 1] * omega_n;
            inv_twiddles[t] = inv_twiddles[t - 1] * omega_n_inv;
        }

        let mut twist = vec![F::ONE; n];
        let mut inv_twist = vec![F::ONE; n];
        for i in 1..n {
            twist[i] = twist[i - 1] * omega_2n;
            inv_twist[i] = inv_twist[i - 1] * omega_2n_inv;
        }

        Self {
            n,
            twiddles,
            inv_twiddles,
            twist,
            inv_twist,
            bitrev,
            n_inv,
        }
    }

    pub fn ntt(&self, vector: &mut [F]) {
        debug_assert_eq!(vector.len(), self.n);
        ntt_with_twiddles(vector, &self.twiddles, &self.bitrev);
    }

    pub fn intt(&self, vector: &mut [F]) {
        debug_assert_eq!(vector.len(), self.n);
        ntt_with_twiddles(vector, &self.inv_twiddles, &self.bitrev);
        for x in vector.iter_mut() {
            *x *= self.n_inv;
        }
    }

    pub fn mul_negacyclic(&self, a: &[F], b: &[F]) -> Vec<F> {
        assert_eq!(a.len(), self.n);
        assert_eq!(b.len(), self.n);
        let n = self.n;
        let mut a = a.to_vec();
        let mut b = b.to_vec();
        for i in 0..n {
            a[i] *= self.twist[i];
            b[i] *= self.twist[i];
        }
        self.ntt(&mut a);
        self.ntt(&mut b);
        for (x, y) in a.iter_mut().zip(&b) {
            *x *= *y;
        }
        self.intt(&mut a);
        for (x, tw) in a.iter_mut().zip(&self.inv_twist) {
            *x *= *tw;
        }
        a
    }

    pub fn forward_crt(&self, coeffs: &[F]) -> Vec<F> {
        debug_assert_eq!(coeffs.len(), self.n);
        let mut out = coeffs.to_vec();
        for (x, tw) in out.iter_mut().zip(&self.twist) {
            *x *= *tw;
        }
        self.ntt(&mut out);
        out
    }

    pub fn forward_crt_rows(&self, coeffs: &[F]) -> Vec<F> {
        profile!("forward_crt_rows");
        debug_assert_eq!(coeffs.len() % self.n, 0);
        let n = self.n;
        #[cfg(feature = "parallel")]
        {
            if coeffs.len() / n >= 2 {
                use rayon::prelude::*;
                let mut out = vec![F::ZERO; coeffs.len()];
                out.par_chunks_exact_mut(n)
                    .zip(coeffs.par_chunks_exact(n))
                    .for_each(|(dst, row)| {
                        dst.copy_from_slice(&self.forward_crt(row));
                    });
                return out;
            }
        }
        coeffs
            .chunks_exact(n)
            .flat_map(|row| self.forward_crt(row))
            .collect()
    }
}

#[inline]
pub(crate) fn bit_reverse(mut x: usize, bits: u32) -> usize {
    let mut r = 0usize;
    for _ in 0..bits {
        r = (r << 1) | (x & 1);
        x >>= 1;
    }
    r
}

fn ntt_with_twiddles<F: Field>(vector: &mut [F], twiddles: &[F], bitrev: &[usize]) {
    let n = vector.len();
    debug_assert_eq!(twiddles.len(), n);
    debug_assert_eq!(bitrev.len(), n);

    for (i, &j) in bitrev.iter().enumerate() {
        if i < j {
            vector.swap(i, j);
        }
    }

    let mut size = 2;
    while size <= n {
        let half = size / 2;
        let step = n / size;
        let mut k = 0;
        while k < n {
            for j in 0..half {
                let u = vector[k + j];
                let v = vector[k + j + half] * twiddles[j * step];
                vector[k + j] = u + v;
                vector[k + j + half] = u - v;
            }
            k += size;
        }
        size <<= 1;
    }
}

pub(crate) fn ntt<F: Field>(vector: &mut [F], omega: F) {
    let n = vector.len();
    assert!(n.is_power_of_two());
    let bits = n.ilog2();
    let bitrev: Vec<usize> = (0..n).map(|i| bit_reverse(i, bits)).collect();
    let mut twiddles = vec![F::ONE; n];
    for t in 1..n {
        twiddles[t] = twiddles[t - 1] * omega;
    }
    ntt_with_twiddles(vector, &twiddles, &bitrev);
}

#[cfg(test)]
pub(crate) fn intt<F: Field>(vector: &mut [F], omega: F) {
    let n = vector.len();
    assert!(n.is_power_of_two() && n > 0);
    ntt(vector, omega.invert());
    let mut n_inv = F::ONE;
    for _ in 0..n.trailing_zeros() {
        n_inv = n_inv + n_inv;
    }
    n_inv = n_inv.invert();
    for x in vector.iter_mut() {
        *x *= n_inv;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        falcon::params::{FALCON_OMEGA_2N, FALCON_OMEGA_N, FALCON_RING_DEGREE},
        field::falcon::Fp12289,
    };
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

    fn assert_ntt_intt_roundtrip<F: Field>(omega_n: F, n: usize) {
        let mut rng = StdRng::seed_from_u64(0u64);
        let mut input = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let original_input = input.clone();
        ntt(&mut input, omega_n);
        intt(&mut input, omega_n);
        assert_eq!(input, original_input);
    }

    fn assert_plan_matches_naive<F: Field>(n: usize, omega_2n: F, omega_n: F) {
        let mut rng = StdRng::seed_from_u64(1u64);
        let plan = NttPlan::new(n, omega_2n, omega_n);
        let input: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();

        let mut naive = input.clone();
        ntt(&mut naive, omega_n);
        let mut planned = input.clone();
        plan.ntt(&mut planned);
        assert_eq!(planned, naive);

        let mut naive_inv = naive.clone();
        intt(&mut naive_inv, omega_n);
        let mut planned_inv = naive.clone();
        plan.intt(&mut planned_inv);
        assert_eq!(planned_inv, naive_inv);
        assert_eq!(planned_inv, input);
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
        assert_ntt_intt_roundtrip(falcon::OMEGA_N, falcon::N);
    }

    #[test]
    fn test_plan_matches_naive_ntt() {
        assert_plan_matches_naive(falcon::N, falcon::OMEGA_2N, falcon::OMEGA_N);
        assert_plan_matches_naive(FALCON_RING_DEGREE, FALCON_OMEGA_2N, FALCON_OMEGA_N);
    }

    #[test]
    fn test_plan_twist_is_omega_2n_powers() {
        let plan = NttPlan::<Fp12289>::new(FALCON_RING_DEGREE, FALCON_OMEGA_2N, FALCON_OMEGA_N);
        let mut twist = Fp12289::ONE;
        for i in 0..FALCON_RING_DEGREE {
            assert_eq!(plan.twist[i], twist);
            assert_eq!(plan.inv_twist[i] * plan.twist[i], Fp12289::ONE);
            twist *= FALCON_OMEGA_2N;
        }
    }
}
