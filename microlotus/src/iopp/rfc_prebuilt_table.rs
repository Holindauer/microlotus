use crate::{field::field::Field, profile};
use rand::{Rng, SeedableRng, rngs::StdRng};

use rayon::prelude::*;

#[derive(Clone, Debug)]
pub struct RandomFoldableCode<F: Field> {
    pub max_log_h: usize,
    pub log_rate: usize,
    pub table: Vec<Vec<F>>,
}

impl<F: Field> RandomFoldableCode<F> {
    pub fn new(max_log_h: usize, log_rate: usize, rng: &mut impl Rng) -> Self {

        let table = (0..max_log_h + log_rate).map(|i|
                (0..(1 << i)).map(|_| F::random(rng)).collect::<Vec<F>>()
            ).collect::<Vec<Vec<F>>>();

        Self { max_log_h, log_rate, table }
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
            // The random "level" for this stage is table[stage + log_rate]
            let level = &self.table[stage + self.log_rate];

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

                    // pair difference (high - low)
                    let diff = (high - low) * level[j];

                    let a = low + diff;
                    let b = low - diff;

                    coeffs_with_rep[idx_low] = a;
                    coeffs_with_rep[idx_high] = b;
                }
            }
        }

        coeffs_with_rep
    }

    pub fn get_level(&self, stage_idx: usize) -> &[F] {
        &self.table[stage_idx]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::BabyBearField;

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
}