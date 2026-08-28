use crate::{core::utils::batch_invert, field::field::Field, profile};
use rand::Rng;

#[cfg(feature = "parallel")]
use rayon::prelude::*;

#[derive(Clone, Debug)]
pub struct RandomFoldableCode<F: Field> {
    pub max_log_h: usize,
    pub log_rate: usize,
    pub table_w_weights: Vec<Vec<(F, F)>>, // (r, w) where w = 2r.inv
}

impl<F: Field> RandomFoldableCode<F> {
    pub fn new(max_log_h: usize, log_rate: usize, rng: &mut impl Rng) -> Self {
        let table_w_weights = (0..max_log_h + log_rate)
            .map(|i| {
                let level_size = 1 << i;
                let mut table_r = Vec::with_capacity(level_size);

                // Generate random nonzero r values
                for _ in 0..level_size {
                    let mut r = F::random(rng);
                    while r.is_zero() {
                        r = F::random(rng);
                    }
                    table_r.push(r);
                }

                // Compute denominator -2r
                let denom: Vec<F> = table_r.iter().map(|&r| -(r + r)).collect();

                // Batch invert denominator to get weights w = -2r.inv
                let weights = batch_invert(&denom);

                // Store (r, w) pairs
                table_r
                    .into_iter()
                    .zip(weights.into_iter())
                    .map(|(r, w)| (r, w))
                    .collect::<Vec<(F, F)>>()
            })
            .collect::<Vec<Vec<(F, F)>>>();

        Self {
            max_log_h,
            log_rate,
            table_w_weights,
        }
    }

    pub fn encode(&self, coeffs: &[F]) -> Vec<F> {
        profile!("RandomFoldableCode::encode");

        let k = coeffs.len();

        assert!(k.is_power_of_two(), "input length must be a power of 2");
        assert!(k <= (1 << self.max_log_h), "input too large");

        // overall codeword length = k * 2^log_rate
        let cl = k << self.log_rate;
        let rate = 1 << self.log_rate;
        let log_k = k.ilog2() as usize;

        // 1) Base code: repetition
        let mut coeffs_with_rep = vec![F::ZERO; cl];
        for i in 0..k {
            for j in 0..rate {
                coeffs_with_rep[i * rate + j] = coeffs[i];
            }
        }

        // 2) The "butterfly" transforms across log_k stages
        let mut chunk_size = rate;
        for stage in 0..log_k {
            let level = &self.table_w_weights[stage + self.log_rate];

            // chunk size doubles each stage
            chunk_size <<= 1;
            let half_chunk = chunk_size >> 1;

            if level.len() != half_chunk {
                panic!();
            }

            // perform in place butterfly
            for chunk_offset in (0..cl).step_by(chunk_size) {
                for j in 0..half_chunk {
                    let idx_low = chunk_offset + j;
                    let idx_high = chunk_offset + half_chunk + j;

                    let low = coeffs_with_rep[idx_low];
                    let high = coeffs_with_rep[idx_high];

                    let (r, _w) = level[j];

                    let diff = (high - low) * r;
                    coeffs_with_rep[idx_low] = low + diff;
                    coeffs_with_rep[idx_high] = low - diff;
                }
            }
        }

        coeffs_with_rep
    }

    /// Encode several equal-length messages, sharing one pass over the foldable-code table.
    ///
    /// Each output codeword is identical to `encode` on the corresponding input.
    pub fn encode_batch(&self, polynomials: &[&[F]]) -> Vec<Vec<F>> {
        profile!("RandomFoldableCode::encode_batch");

        if polynomials.len() <= 1 {
            return polynomials.iter().map(|p| self.encode(p)).collect();
        }

        #[cfg(feature = "parallel")]
        {
            // Prebuilt `encode` is sequential, so independent messages can run concurrently.
            polynomials.par_iter().map(|p| self.encode(p)).collect()
        }

        #[cfg(not(feature = "parallel"))]
        {
            self.encode_batch_shared(polynomials)
        }
    }

    #[cfg(not(feature = "parallel"))]
    fn encode_batch_shared(&self, polynomials: &[&[F]]) -> Vec<Vec<F>> {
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
            let level = &self.table_w_weights[stage + self.log_rate];
            chunk_size <<= 1;
            let half_chunk = chunk_size >> 1;
            debug_assert_eq!(level.len(), half_chunk);

            for chunk_offset in (0..cl).step_by(chunk_size) {
                for j in 0..half_chunk {
                    let (r, _) = level[j];
                    let idx_low = chunk_offset + j;
                    let idx_high = chunk_offset + half_chunk + j;
                    for code in codewords.iter_mut() {
                        let low = code[idx_low];
                        let high = code[idx_high];
                        let diff = (high - low) * r;
                        code[idx_low] = low + diff;
                        code[idx_high] = low - diff;
                    }
                }
            }
        }

        codewords
    }

    /// Full `(r, w)` level for `stage_idx` (`w = (-2r)^{-1}`).
    pub fn get_level(&self, stage_idx: usize) -> Vec<(F, F)> {
        self.table_w_weights[stage_idx].clone()
    }

    /// Single `(r, w)` entry without cloning the whole level.
    pub fn get_level_pair(&self, stage_idx: usize, j: usize) -> (F, F) {
        self.table_w_weights[stage_idx][j]
    }
}

/// Interpolates w/ precomputed weight so we don't have to invert
#[inline(always)]
pub fn interpolate2_with_weight<F: Field>(points: &[(F, F)], x: F, w: F) -> F {
    debug_assert_eq!(points.len(), 2);
    let (a0, a1) = points[0]; // a0 = r
    let (_b0, b1) = points[1]; // b0 = -r
    a1 + (x - a0) * (b1 - a1) * w
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{core::utils::interpolate2, field::BabyBearField};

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

        let x_plus_y = x
            .iter()
            .zip(y.iter())
            .map(|(xi, yi)| *xi + *yi)
            .collect::<Vec<F>>();

        let encoded_x = code.encode(&x);
        let encoded_y = code.encode(&y);

        let encoded_x_plus_y = code.encode(&x_plus_y);

        let encoded_x_plus_encoded_y = encoded_x
            .iter()
            .zip(encoded_y.iter())
            .map(|(ex, ey)| *ex + *ey)
            .collect::<Vec<F>>();

        // encode(x + y) = encode(x) + encode(y)
        assert_eq!(encoded_x_plus_y, encoded_x_plus_encoded_y);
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

    #[test]
    fn test_interp_with_weights_correct() {
        let mut rng = rand::rng();

        // r != 0
        let mut r = F::random(&mut rng);
        while r.is_zero() {
            r = F::random(&mut rng);
        }

        let y0 = F::random(&mut rng);
        let y1 = F::random(&mut rng);
        let x = F::random(&mut rng);

        let points = [(r, y0), (-r, y1)];

        // compute weight w = -2r.inv
        let w = (-(r + r)).invert();

        assert_eq!(
            interpolate2(&points, x),
            interpolate2_with_weight(&points, x, w)
        );
    }
}
