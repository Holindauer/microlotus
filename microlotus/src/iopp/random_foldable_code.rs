use crate::{field::field::Field, profile};
use rand::{Rng, SeedableRng, rngs::StdRng};
use chacha20::{ChaCha20, cipher::{KeyIvInit, StreamCipher, StreamCipherSeek}};
use blake3::Hasher;
use std::marker::PhantomData;
use rayon::prelude::*;


#[derive(Clone, Debug)]
pub struct RandomFoldableCode<F: Field> {
    pub max_log_h: usize,
    pub log_rate: usize,
    pub seed: u64,
    _phantom: PhantomData<F>,
}

impl<F: Field> RandomFoldableCode<F> {
    pub fn new(max_log_h: usize, log_rate: usize, rng: &mut impl Rng) -> Self {

        let seed = 0u64;

        Self { max_log_h, log_rate, seed, _phantom: PhantomData }
    }

    pub fn encode(&self, coeffs: &[F]) -> Vec<F> {
        if cfg!(feature = "parallel") {
            self.encode_par(coeffs)
        } else {
            self.encode_seq(coeffs)
        }
    }

    pub fn encode_seq(&self, coeffs: &[F]) -> Vec<F> {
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
            let mut cipher = chacha20_init::<F>(stage + self.log_rate, self.seed);
            let mut bytes = vec![0u8; F::N_BYTES];

            // chunk size doubles each stage
            chunk_size <<= 1;
            let half_chunk = chunk_size >> 1;

            // perform in place butterfly
            for j in 0..half_chunk {

                // progress to next field elm position in chacha20 cipher
                bytes.fill(0);                         
                cipher.apply_keystream(&mut bytes);
                let level_j = F::from_bytes(&bytes);

                for chunk_offset in (0..cl).step_by(chunk_size) {

                    let idx_low = chunk_offset + j;
                    let idx_high = chunk_offset + half_chunk + j;

                    let low = coeffs_with_rep[idx_low];
                    let high = coeffs_with_rep[idx_high];

                    // pair difference (high - low)
                    let diff = (high - low) * level_j;

                    let a = low + diff;
                    let b = low - diff;

                    coeffs_with_rep[idx_low] = a;
                    coeffs_with_rep[idx_high] = b;
                }
            }
        }

        coeffs_with_rep
    }


    /// Parallel version of encode
    /// Parallelizes the repetition phase and uses a different approach for butterfly transform
    pub fn encode_par(&self, coeffs: &[F]) -> Vec<F>  {
        profile!("RandomFoldableCode::encode_par");
        
        let k = coeffs.len();

        assert!(k.is_power_of_two(), "input length must be a power of 2");
        assert!(k <= (1 << self.max_log_h), "input too large");

        // overall codeword length = k * 2^log_rate
        let cl = k << self.log_rate;
        let rate = 1 << self.log_rate;
        let log_k = k.ilog2() as usize;

        // 1) Base code: repetition - parallelized
        let mut coeffs_with_rep = vec![F::ZERO; cl];
        coeffs_with_rep.par_iter_mut().enumerate().for_each(|(idx, val)| {

            let i = idx / rate;
            if i < k {
                *val = coeffs[i];
            }
        });

        // 2) The "butterfly" transforms across log_k stages
        let mut chunk_size = rate;
        for stage in 0..log_k {
            // The random "level" for this stage is table[stage + log_rate]
            let level = self.get_full_level(stage + self.log_rate);

            // chunk size doubles each stage
            chunk_size <<= 1;
            let half_chunk = chunk_size >> 1;

            if level.len() != half_chunk {
                panic!();
            }

            // Pre-allocate a buffer for the next stage
            let mut next_stage = vec![F::ZERO; cl];
            
            // Copy the current state to the next stage first
            next_stage.copy_from_slice(&coeffs_with_rep);
            
            // Parallelize by processing each position in the output buffer
            next_stage.par_iter_mut().enumerate().for_each(|(idx, val)| {

                // Calculate which chunk and position within chunk this index belongs to
                let chunk_idx = idx / chunk_size;
                let pos_in_chunk = idx % chunk_size;
                
                // Determine if this is a low or high position in a pair
                let is_high = pos_in_chunk >= half_chunk;
                let j = if is_high { pos_in_chunk - half_chunk } else { pos_in_chunk };
                
                let chunk_offset = chunk_idx * chunk_size;
                let idx_low = chunk_offset + j;
                let idx_high = chunk_offset + half_chunk + j;

                let low = coeffs_with_rep[idx_low];
                let high = coeffs_with_rep[idx_high];

                // pair difference (high - low)
                let diff = (high - low) * level[j];

                let a = low + diff;
                let b = low - diff;

                // Write the appropriate value based on position
                *val = if is_high { b } else { a };
            });
            
            // Swap the buffers for the next iteration
            coeffs_with_rep = next_stage;
        }

        coeffs_with_rep
    }

    pub fn get_full_level(&self, stage_idx: usize) -> Vec<F> {
        let mut out = vec![0u8; (1 << stage_idx) * F::N_BYTES];
        chacha20_fill::<F>(stage_idx, self.seed, &mut out);
        out.chunks(F::N_BYTES).map(|chunk| F::from_bytes(&chunk)).collect::<Vec<F>>()
    }

    pub fn get_level_elm(&self, level_idx: usize, j: usize) -> F {
        let mut c = chacha20_init::<F>(level_idx, self.seed);
        let mut bytes = vec![0u8; F::N_BYTES];
    
        // Absolute byte offset for the j-th coeff in this row
        // let off = (j as u128 * F::N_BYTES as u128) as u64;
    
        // IMPORTANT: seek is absolute; buffer is XORed, so zero it first
        use chacha20::cipher::StreamCipherSeek;
        c.seek(j * F::N_BYTES);
        bytes.fill(0);
        c.apply_keystream(&mut bytes);
    
        F::from_bytes(&bytes)
    }
}

/// computes a chacha20 key for a given rfc level as a blake3  
/// hash of the level index and an overall seed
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

/// fills a buffer of bytes for a given row of the rfc table w/ chacha20 
/// stream cipher deterministically based on level idx and seed
fn chacha20_fill<F: Field>(level_idx: usize, seed: u64, out: &mut [u8]) {

    let key = level_key(level_idx, seed);

    // set nonce nonce the level index
    let mut nonce = [0u8; 12];
    nonce[..8].copy_from_slice(&level_idx.to_le_bytes());

    let mut cipher = ChaCha20::new(&key.into(), &nonce.into());
    cipher.apply_keystream(out);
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

    #[test]
    fn test_encode_parallel_consistent() {
        let mut rng = rand::rng();

        let max_log_h = 8;
        let log_rate = 4;

        let code = RandomFoldableCode::<F>::new(max_log_h, log_rate, &mut rng);

        let k = 1 << max_log_h;
        let x = vec![F::random(&mut rng); k];

        let encoded_sequential = code.encode(&x);
        let encoded_parallel = code.encode_par(&x);

        assert_eq!(encoded_sequential, encoded_parallel);
    }

    #[test]
    fn test_chacha20_stream_same_as_fill() {
        let level = 4;
        let seed = 0u64;
        let mut out = vec![0u8; (1 << level) * F::N_BYTES];
        chacha20_fill::<F>(level, seed, &mut out);

        let row = out.chunks(F::N_BYTES).map(|chunk| F::from_bytes(&chunk)).collect::<Vec<F>>();
        assert_eq!(row.len(), 1 << level);

        // reading directly from the cipher stream should be the same as the filled buffer
        let mut cipher = chacha20_init::<F>(level, seed);
        let mut bytes = [0u8; F::N_BYTES];
        for i in 0..(1 << level) {
            bytes.fill(0);
            cipher.apply_keystream(&mut bytes);
            let elm = F::from_bytes(&bytes);
            assert_eq!(elm, row[i]);
        }
    }
}
