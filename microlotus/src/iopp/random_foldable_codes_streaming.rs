use crate::{core::utils::batch_invert, field::field::Field, profile};
use blake3::Hasher;
use chacha20::{
    ChaCha20,
    cipher::{KeyIvInit, StreamCipher, StreamCipherSeek},
};
use rand::Rng;
use std::marker::PhantomData;

#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// Streaming random foldable code: table entries are derived on demand from ChaCha20
/// instead of being materialized up front.
#[derive(Clone, Copy, Debug)]
pub struct RandomFoldableCode<F: Field> {
    pub max_log_h: usize,
    pub log_rate: usize,
    pub seed: u64,
    _phantom: PhantomData<F>,
}

impl<F: Field> RandomFoldableCode<F> {
    pub fn new(max_log_h: usize, log_rate: usize, rng: &mut impl Rng) -> Self {
        Self {
            max_log_h,
            log_rate,
            seed: rng.random(),
            _phantom: PhantomData,
        }
    }

    pub fn encode(&self, coeffs: &[F]) -> Vec<F> {
        #[cfg(feature = "parallel")]
        {
            self.encode_par(coeffs)
        }
        #[cfg(not(feature = "parallel"))]
        {
            self.encode_seq(coeffs)
        }
    }

    pub fn encode_seq(&self, coeffs: &[F]) -> Vec<F> {
        profile!("RandomFoldableCode::encode");

        let k = coeffs.len();
        assert!(k.is_power_of_two(), "input length must be a power of 2");
        assert!(k <= (1 << self.max_log_h), "input too large");

        let cl = k << self.log_rate;
        let rate = 1 << self.log_rate;
        let log_k = k.ilog2() as usize;

        let mut coeffs_with_rep = vec![F::ZERO; cl];
        for i in 0..k {
            for j in 0..rate {
                coeffs_with_rep[i * rate + j] = coeffs[i];
            }
        }

        let mut chunk_size = rate;
        for stage in 0..log_k {
            chunk_size <<= 1;
            let half_chunk = chunk_size >> 1;

            let mut cipher = chacha20_init::<F>(stage + self.log_rate, self.seed);
            let mut tmp_bytes = vec![0u8; F::N_BYTES];

            for j in 0..half_chunk {
                tmp_bytes.fill(0);
                cipher.apply_keystream(&mut tmp_bytes);
                let level_j = nonzero_from_bytes::<F>(&tmp_bytes);

                for chunk_offset in (0..cl).step_by(chunk_size) {
                    let idx_low = chunk_offset + j;
                    let idx_high = chunk_offset + half_chunk + j;

                    let low = coeffs_with_rep[idx_low];
                    let high = coeffs_with_rep[idx_high];
                    let diff = (high - low) * level_j;
                    coeffs_with_rep[idx_low] = low + diff;
                    coeffs_with_rep[idx_high] = low - diff;
                }
            }
        }

        coeffs_with_rep
    }

    #[cfg(feature = "parallel")]
    pub fn encode_par(&self, coeffs: &[F]) -> Vec<F> {
        profile!("RandomFoldableCode::encode");

        let k = coeffs.len();
        assert!(k.is_power_of_two(), "input length must be a power of 2");
        assert!(k <= (1 << self.max_log_h), "input too large");

        let cl = k << self.log_rate;
        let rate = 1 << self.log_rate;
        let log_k = k.ilog2() as usize;

        // repetition
        let mut code = vec![F::ZERO; cl];
        code.par_chunks_mut(rate)
            .zip(coeffs.par_iter().copied())
            .for_each(|(chunk, v)| {
                for x in chunk {
                    *x = v;
                }
            });

        // butterfly
        let mut chunk_size = rate;
        for stage in 0..log_k {
            // chunk size doubles each stage
            chunk_size <<= 1;
            let half_chunk = chunk_size >> 1;

            // init chacha20 cipher stream
            let mut c = chacha20_init::<F>(stage + self.log_rate, self.seed);
            let mut tmp_bytes = vec![0u8; F::N_BYTES];

            for j in 0..half_chunk {
                // move stream forward, retrieving elm
                tmp_bytes.fill(0);
                c.apply_keystream(&mut tmp_bytes);
                let level_j = nonzero_from_bytes::<F>(&tmp_bytes);

                // parallelize butterfly ops across disjoint chunks of the final output
                code.par_chunks_mut(chunk_size).for_each(|chunk| {
                    let (lo, hi) = chunk.split_at_mut(half_chunk);
                    let a = lo[j];
                    let b = hi[j];
                    let diff = (b - a) * level_j;
                    lo[j] = a + diff;
                    hi[j] = a - diff;
                });
            }
        }

        code
    }

    /// Encode several equal-length messages, sharing one ChaCha20 table stream.
    ///
    /// Each output codeword is identical to `encode` on the corresponding input.
    pub fn encode_batch(&self, polynomials: &[&[F]]) -> Vec<Vec<F>> {
        profile!("RandomFoldableCode::encode_batch");

        if polynomials.len() <= 1 {
            return polynomials.iter().map(|p| self.encode(p)).collect();
        }

        let k = polynomials[0].len();
        assert!(k.is_power_of_two(), "input length must be a power of 2");
        assert!(k <= (1 << self.max_log_h), "input too large");
        for coeffs in polynomials {
            assert_eq!(
                coeffs.len(),
                k,
                "batched RFC messages must have equal length"
            );
        }

        let cl = k << self.log_rate;
        let rate = 1 << self.log_rate;
        let log_k = k.ilog2() as usize;

        let mut codewords: Vec<Vec<F>> = polynomials
            .iter()
            .map(|coeffs| {
                let mut code = vec![F::ZERO; cl];
                for i in 0..k {
                    let v = coeffs[i];
                    for j in 0..rate {
                        code[i * rate + j] = v;
                    }
                }
                code
            })
            .collect();

        let mut chunk_size = rate;
        for stage in 0..log_k {
            chunk_size <<= 1;
            let half_chunk = chunk_size >> 1;

            let mut cipher = chacha20_init::<F>(stage + self.log_rate, self.seed);
            let mut tmp_bytes = vec![0u8; F::N_BYTES];

            for j in 0..half_chunk {
                tmp_bytes.fill(0);
                cipher.apply_keystream(&mut tmp_bytes);
                let level_j = nonzero_from_bytes::<F>(&tmp_bytes);

                for code in codewords.iter_mut() {
                    #[cfg(feature = "parallel")]
                    {
                        code.par_chunks_mut(chunk_size).for_each(|chunk| {
                            let (lo, hi) = chunk.split_at_mut(half_chunk);
                            let a = lo[j];
                            let b = hi[j];
                            let diff = (b - a) * level_j;
                            lo[j] = a + diff;
                            hi[j] = a - diff;
                        });
                    }
                    #[cfg(not(feature = "parallel"))]
                    {
                        for chunk_offset in (0..cl).step_by(chunk_size) {
                            let idx_low = chunk_offset + j;
                            let idx_high = chunk_offset + half_chunk + j;
                            let low = code[idx_low];
                            let high = code[idx_high];
                            let diff = (high - low) * level_j;
                            code[idx_low] = low + diff;
                            code[idx_high] = low - diff;
                        }
                    }
                }
            }
        }

        codewords
    }

    /// Full `(r, w)` level for `stage_idx` (`w = (-2r)^{-1}`).
    pub fn get_level(&self, stage_idx: usize) -> Vec<(F, F)> {
        let rs = self.get_full_level_r(stage_idx);
        let denom: Vec<F> = rs.iter().map(|&r| -(r + r)).collect();
        let weights = batch_invert(&denom);
        rs.into_iter().zip(weights).collect()
    }

    /// Single `(r, w)` entry without materializing the whole level.
    pub fn get_level_pair(&self, stage_idx: usize, j: usize) -> (F, F) {
        let r = self.get_level_elm(stage_idx, j);
        let w = (-(r + r)).invert();
        (r, w)
    }

    fn get_full_level_r(&self, stage_idx: usize) -> Vec<F> {
        let mut out = vec![0u8; (1 << stage_idx) * F::N_BYTES];
        chacha20_fill::<F>(stage_idx, self.seed, &mut out);
        out.chunks(F::N_BYTES)
            .map(|chunk| nonzero_from_bytes::<F>(chunk))
            .collect()
    }

    pub fn get_level_elm(&self, stage_idx: usize, j: usize) -> F {
        let mut c = chacha20_init::<F>(stage_idx, self.seed);
        let mut tmp_bytes = vec![0u8; F::N_BYTES];
        c.seek((j * F::N_BYTES) as u64);
        c.apply_keystream(&mut tmp_bytes);
        nonzero_from_bytes::<F>(&tmp_bytes)
    }
}

fn nonzero_from_bytes<F: Field>(bytes: &[u8]) -> F {
    let r = F::from_bytes(bytes);
    if r.is_zero() { F::ONE } else { r }
}

fn level_key(level_idx: usize, seed: u64) -> [u8; 32] {
    let mut hasher = Hasher::new();
    hasher.update(&level_idx.to_le_bytes());
    hasher.update(&seed.to_le_bytes());
    *hasher.finalize().as_bytes()
}

fn chacha20_init<F: Field>(level_idx: usize, seed: u64) -> ChaCha20 {
    let key = level_key(level_idx, seed);

    // set nonce nonce the level index
    let mut nonce = [0u8; 12];
    nonce[..8].copy_from_slice(&level_idx.to_le_bytes());
    ChaCha20::new(&key.into(), &nonce.into())
}

fn chacha20_fill<F: Field>(level_idx: usize, seed: u64, out: &mut [u8]) {
    let key = level_key(level_idx, seed);
    let mut nonce = [0u8; 12];
    nonce[..8].copy_from_slice(&level_idx.to_le_bytes());
    let mut cipher = ChaCha20::new(&key.into(), &nonce.into());
    cipher.apply_keystream(out);
}

/// Interpolates w/ precomputed weight so we don't have to invert
#[inline(always)]
pub fn interpolate2_with_weight<F: Field>(points: &[(F, F)], x: F, w: F) -> F {
    debug_assert_eq!(points.len(), 2);
    let (a0, a1) = points[0];
    let (_b0, b1) = points[1];
    a1 + (x - a0) * (b1 - a1) * w
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{core::test_utils::random_mle, core::utils::interpolate2, field::BabyBearField};
    use rand::{SeedableRng, rngs::StdRng};

    type F = BabyBearField;

    #[test]
    fn test_linearity() {
        let mut rng = rand::rng();
        let max_log_h = 8;
        let log_rate = 4;
        let code = RandomFoldableCode::<F>::new(max_log_h, log_rate, &mut rng);

        let k = 1 << max_log_h;
        let x = vec![F::random(&mut rng); k];
        let y = vec![F::random(&mut rng); k];
        let x_plus_y: Vec<F> = x.iter().zip(y.iter()).map(|(a, b)| *a + *b).collect();

        let encoded_x = code.encode(&x);
        let encoded_y = code.encode(&y);
        let encoded_x_plus_y = code.encode(&x_plus_y);
        let encoded_sum: Vec<F> = encoded_x
            .iter()
            .zip(encoded_y.iter())
            .map(|(a, b)| *a + *b)
            .collect();
        assert_eq!(encoded_x_plus_y, encoded_sum);
    }

    #[test]
    fn test_encode_batch_matches_encode() {
        let mut rng = rand::rng();
        let code = RandomFoldableCode::<F>::new(6, 2, &mut rng);
        let k = 1 << 6;
        let xs: Vec<Vec<F>> = (0..3)
            .map(|_| (0..k).map(|_| F::random(&mut rng)).collect())
            .collect();
        let refs: Vec<&[F]> = xs.iter().map(|x| x.as_slice()).collect();
        let batched = code.encode_batch(&refs);
        for (x, batched_x) in xs.iter().zip(batched.iter()) {
            assert_eq!(batched_x, &code.encode(x));
        }
    }

    #[cfg(feature = "parallel")]
    #[test]
    fn test_encode_parallel_consistent() {
        let mut rng = rand::rng();
        let code = RandomFoldableCode::<F>::new(8, 4, &mut rng);
        let x = vec![F::random(&mut rng); 1 << 8];
        assert_eq!(code.encode_seq(&x), code.encode_par(&x));
    }

    #[test]
    fn test_get_level_pair_matches_get_level() {
        let mut rng = StdRng::seed_from_u64(0);
        let code = RandomFoldableCode::<F>::new(6, 2, &mut rng);
        let stage = 4;
        let level = code.get_level(stage);
        for (j, &(r, w)) in level.iter().enumerate() {
            assert_eq!(code.get_level_pair(stage, j), (r, w));
        }
    }

    #[test]
    fn test_interp_with_weights_correct() {
        let mut rng = rand::rng();
        let mut r = F::random(&mut rng);
        while r.is_zero() {
            r = F::random(&mut rng);
        }
        let y0 = F::random(&mut rng);
        let y1 = F::random(&mut rng);
        let x = F::random(&mut rng);
        let points = [(r, y0), (-r, y1)];
        let w = (-(r + r)).invert();
        assert_eq!(
            interpolate2(&points, x),
            interpolate2_with_weight(&points, x, w)
        );
    }

    #[test]
    fn test_rfc_can_encode_multiple_sizes() {
        let mut rng = StdRng::seed_from_u64(0);
        let code = RandomFoldableCode::<F>::new(8, 2, &mut rng);
        assert_eq!(
            code.encode(&random_mle::<F>(&mut rng, 8)).len(),
            1 << (8 + 2)
        );
        assert_eq!(
            code.encode(&random_mle::<F>(&mut rng, 7)).len(),
            1 << (7 + 2)
        );
    }
}
