
#[allow(unused_imports)]
#[cfg(feature = "parallel")]
use rayon::prelude::*;

use crate::{
    field::Field, 
    core::{utils::{tensor_expand, fold_mle_low_to_high, Error}, transcript::{ProverTranscript, VerifierTranscript}, parallel}, 
    sumcheck::sumcheck::{check_round_msg_consistency_quadratic, check_round_msg_consistency_deg_generic},
    snark::shout::{ShoutReadCheck, PrefixSuffixTable},
    profile,
};

#[allow(non_snake_case)]
pub struct SHOUTReadCheckBatched<F: Field> {
    val: Vec<F>,
    addr_A_d: Vec<Vec<F>>,
    addr_B_d: Vec<Vec<F>>,
    addr_C_d: Vec<Vec<F>>,
    prefix_suffix_table_A: PrefixSuffixTable<F>,
    prefix_suffix_table_B: PrefixSuffixTable<F>,
    prefix_suffix_table_C: PrefixSuffixTable<F>,
    r_cycle: Vec<F>,
    eval_claim_A: F,
    eval_claim_B: F,
    eval_claim_C: F,
    log_k: usize,
    log_t: usize,
    d: usize
}

#[allow(non_snake_case)]
impl <F: Field> SHOUTReadCheckBatched<F> {
    // Assume a commitment has already been made to ~ra_M
    pub fn new(
        addr_A_d: Vec<Vec<F>>, 
        addr_B_d: Vec<Vec<F>>,
        addr_C_d: Vec<Vec<F>>,
        indices_A: Vec<usize>,
        indices_B: Vec<usize>,
        indices_C: Vec<usize>,
        log_k: usize,
        log_t: usize,
        val: Vec<F>,
        eval_claim_A: F,
        eval_claim_B: F,
        eval_claim_C: F,
        r_cycle: Vec<F>,
        d: usize
    ) -> Self {
        debug_assert!(addr_A_d.len() == d);
        debug_assert!(addr_B_d.len() == d);
        debug_assert!(addr_C_d.len() == d);

        let t = 1 << log_t;

        // Maintain per-chunk (address polynomial only) and fixed k_i vars prefixes.
        // Seed the fixed prefix with eq_r_cycle so we don't multiply eq in the hot loop.
        let eq_r_cycle = tensor_expand(&r_cycle);
        let  prefix_suffix_table_A = PrefixSuffixTable::new(eq_r_cycle.clone(), indices_A, t, d, log_k);
        let  prefix_suffix_table_B = PrefixSuffixTable::new(eq_r_cycle.clone(), indices_B, t, d, log_k);
        let  prefix_suffix_table_C = PrefixSuffixTable::new(eq_r_cycle, indices_C, t, d, log_k);

        Self { 
            val, addr_A_d, addr_B_d, addr_C_d, 
            prefix_suffix_table_A,
            prefix_suffix_table_B,
            prefix_suffix_table_C,
            r_cycle, eval_claim_A, eval_claim_B, eval_claim_C, 
            log_k, log_t, d
        }
    }

    /// The prover comes to the protocol with an evaluation point provided by the verifier 
    /// by some means. The prove computes an evaluation of tilde_rv at the eval point, which
    /// forms the sumcheck claim. Then the prover engages in the SHOUT read checking sumcheck
    /// protocol, this reduces to the following eval claim:
    /// eq(r, r_address, r_cycle) * tilde_ra(r_address, r_cycle) * tilde_val(r_address)
    /// the prover is expected to prove these openings as well.
    pub fn prove(mut self, transcript: &mut ProverTranscript<F>) -> Result<(Vec<F>, Vec<F>, Vec<F>, Vec<F>, Vec<F>, F), Error> {
        profile!("SHOUTReadCheckGeneralDBatched::prove");

        let bits_per_chunk = self.log_k / self.d;

        // evaluation point
        let mut eq_r_fold = tensor_expand(&self.r_cycle);

        // Next, engage in SHOUT protocol for read checking
        let mut val_fold = self.val;
        let mut addr_A_d_fold = self.addr_A_d;
        let mut addr_B_d_fold = self.addr_B_d;
        let mut addr_C_d_fold = self.addr_C_d;

        let mut r_address = Vec::with_capacity(self.log_k);
        let mut r_cycle = Vec::with_capacity(self.log_t);

        let batching_scalars = transcript.sample_field_vector(3);

        // first log(K) rounds
        let mut claim_batched = 
            batching_scalars[0] * self.eval_claim_A + 
            batching_scalars[1] * self.eval_claim_B + 
            batching_scalars[2] * self.eval_claim_C;

        for k_idx in 0..self.log_k {
                        
            let bit_chunk_idx = k_idx / bits_per_chunk;
            let bit_position_in_chunk = k_idx % bits_per_chunk;

            // write round msgs to transcript
            let (g_A, g_B, g_C) = parallel::maybe_join3(
                || ShoutReadCheck::round_message_k_variables(&val_fold, &self.prefix_suffix_table_A, bit_chunk_idx, bit_position_in_chunk, k_idx),
                || ShoutReadCheck::round_message_k_variables(&val_fold, &self.prefix_suffix_table_B, bit_chunk_idx, bit_position_in_chunk, k_idx),
                || ShoutReadCheck::round_message_k_variables(&val_fold, &self.prefix_suffix_table_C, bit_chunk_idx, bit_position_in_chunk, k_idx),
            );

            let g_batched = [
                batching_scalars[0]*g_A[0] + batching_scalars[1]*g_B[0] + batching_scalars[2]*g_C[0],
                batching_scalars[0]*g_A[1] + batching_scalars[1]*g_B[1] + batching_scalars[2]*g_C[1],
                batching_scalars[0]*g_A[2] + batching_scalars[1]*g_B[2] + batching_scalars[2]*g_C[2],
            ];

            transcript.write_field_vec(&g_batched);

            // sample challenge
            r_address.push(transcript.sample_field_elm());

            // check round msg consistency
            claim_batched = check_round_msg_consistency_quadratic(&g_batched, claim_batched, r_address[k_idx]);

            // update prefix for the active chunk
            parallel::maybe_join3(
                || self.prefix_suffix_table_A.update(r_address[k_idx], bit_chunk_idx, bit_position_in_chunk),
                || self.prefix_suffix_table_B.update(r_address[k_idx], bit_chunk_idx, bit_position_in_chunk),
                || self.prefix_suffix_table_C.update(r_address[k_idx], bit_chunk_idx, bit_position_in_chunk),
            );

            // Now that we have selected the correct address polynomial, we must also fold it at
            // the correct variable position, which in this case is always 0.
            let b = self.d - 1 - bit_chunk_idx;
            let fold_position_in_chunk = 0;
            parallel::maybe_join4(
                || fold_mle_low_to_high(&mut val_fold, r_address[k_idx]),
                || ShoutReadCheck::fold_addr_chunk_by_bit(&mut addr_A_d_fold[b], fold_position_in_chunk, r_address[k_idx]),
                || ShoutReadCheck::fold_addr_chunk_by_bit(&mut addr_B_d_fold[b], fold_position_in_chunk, r_address[k_idx]),
                || ShoutReadCheck::fold_addr_chunk_by_bit(&mut addr_C_d_fold[b], fold_position_in_chunk, r_address[k_idx]),
            );

            // if var chunk complete, roll into prefix weights for the fixed variables
            if bit_position_in_chunk + 1 == bits_per_chunk {
                parallel::maybe_join3(
                    || self.prefix_suffix_table_A.roll_into_fixed_prefix_weights(bit_chunk_idx),
                    || self.prefix_suffix_table_B.roll_into_fixed_prefix_weights(bit_chunk_idx),
                    || self.prefix_suffix_table_C.roll_into_fixed_prefix_weights(bit_chunk_idx),
                );
            }
        }
        for i in 0..self.log_t {
            // write round msgs to transcript
            let (g_A, g_B, g_C) = parallel::maybe_join3(
                || ShoutReadCheck::round_message_j_variables(&eq_r_fold, &addr_A_d_fold, val_fold[0]),
                || ShoutReadCheck::round_message_j_variables(&eq_r_fold, &addr_B_d_fold, val_fold[0]),
                || ShoutReadCheck::round_message_j_variables(&eq_r_fold, &addr_C_d_fold, val_fold[0]),
            );

            // batch round msgs and write to transcript
            let mut g_batched = vec![F::ZERO; g_A.len()];
            for k in 0..g_A.len() {
                g_batched[k] = batching_scalars[0]*g_A[k] + batching_scalars[1]*g_B[k] + batching_scalars[2]*g_C[k];
            }
            transcript.write_field_vec(&g_batched);
            
            // sample challenge
            r_cycle.push(transcript.sample_field_elm());

            // next round claim (mainly a sanity check)
            claim_batched = check_round_msg_consistency_deg_generic(&g_batched, claim_batched, r_cycle[i]);
            
            // fold
            let r_cycle_val = r_cycle[i];
            #[cfg(feature = "parallel")] {
                rayon::join( // fold eq_r and address mles in parallel
                    || fold_mle_low_to_high(&mut eq_r_fold, r_cycle_val),
                    || {
                        addr_A_d_fold
                            .par_iter_mut()
                            .zip(addr_B_d_fold.par_iter_mut())
                            .zip(addr_C_d_fold.par_iter_mut())
                            .for_each(|((a_chunk, b_chunk), c_chunk)| {
                                fold_mle_low_to_high(a_chunk, r_cycle_val);
                                fold_mle_low_to_high(b_chunk, r_cycle_val);
                                fold_mle_low_to_high(c_chunk, r_cycle_val);
                            });
                    }
                );
            }
            #[cfg(not(feature = "parallel"))] {
                fold_mle_low_to_high(&mut eq_r_fold, r_cycle_val);
                for d_idx in 0..self.d {
                    fold_mle_low_to_high(&mut addr_A_d_fold[d_idx], r_cycle_val);
                    fold_mle_low_to_high(&mut addr_B_d_fold[d_idx], r_cycle_val);
                    fold_mle_low_to_high(&mut addr_C_d_fold[d_idx], r_cycle_val);
                }
            }
        }

        // now that addr_M_fold only have one elm per chunk, flatten them for the return
        let addr_A_d_flattened: Vec<F> = addr_A_d_fold.into_iter().flatten().collect();
        let addr_B_d_flattened: Vec<F> = addr_B_d_fold.into_iter().flatten().collect();
        let addr_C_d_flattened: Vec<F> = addr_C_d_fold.into_iter().flatten().collect();

        Ok((r_address, r_cycle, addr_A_d_flattened, addr_B_d_flattened, addr_C_d_flattened, val_fold[0]))
    }

    /// The verifier has provided the prover with an evaluation point. The prover computes the evaluation
    /// of tilde_rv at this point, which forms the overall sumcheck claim. The verifier then checks that 
    /// the prover has correctly sum checked the SHOUT read checking argument. After this sumcheck, the 
    /// verifier must also check that the prover has correctly opened the polynomials and they match the 
    /// sumcheck final claim by asserting the final sumcheck claim matches the openings
    /// 
    /// Returns the final sumcheck claim which the verifier must further check against openings that 
    /// it matches:
    /// 
    /// eq(r, r_address, r_cycle) * tilde_ra(r_address, r_cycle) * tilde_val(r_address)
    pub fn verify(
        log_k: usize,
        log_t: usize,
        tilde_rv_A_at_eval_point: F,
        tilde_rv_B_at_eval_point: F,
        tilde_rv_C_at_eval_point: F,
        transcript: &mut VerifierTranscript<F>
    ) -> Result<(F, Vec<F>, Vec<F>, Vec<F>), Error> {
        profile!("SHOUTReadCheckGeneralDBatched::verify");

        let batching_scalars = transcript.sample_field_vector(3);

        let tilde_rv_batched_at_eval_point = 
            batching_scalars[0] * tilde_rv_A_at_eval_point + 
            batching_scalars[1] * tilde_rv_B_at_eval_point + 
            batching_scalars[2] * tilde_rv_C_at_eval_point;

        // read the round msgs and challenges from the shout proof
        let mut round_msgs_k_rounds = Vec::with_capacity(log_k);
        let mut round_msgs_j_rounds = Vec::with_capacity(log_t);
        let mut r_address = Vec::with_capacity(log_k);
        let mut r_cycle = Vec::with_capacity(log_t);
    
        // inital log(K) rounds
        for _ in 0..log_k {
            round_msgs_k_rounds.push(transcript.read_field_vec());
            r_address.push(transcript.sample_field_elm());
        }
        // next log(T) rounds
        for _ in 0..log_t {
            round_msgs_j_rounds.push(transcript.read_field_vec());
            r_cycle.push(transcript.sample_field_elm());
        }
        
        // Next verify the SHOUT proof 
        let mut claim = tilde_rv_batched_at_eval_point;
        for i in 0..log_k {
            claim = check_round_msg_consistency_quadratic(&round_msgs_k_rounds[i], claim, r_address[i]);
        }
        for i in 0..log_t { 
            claim = check_round_msg_consistency_deg_generic(&round_msgs_j_rounds[i], claim, r_cycle[i]);
        }
    
        Ok((claim, r_address, r_cycle, batching_scalars))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        compiler::circuit::example_circuit_log_k_valid,
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        core::utils::{tensor_expand, inner_product, flatten_matrix, d_dim_one_hot_matrix},
    };

    type F = FermatPrimeField;
    type K = FermatTower<FermatPrimeField>;

    #[allow(non_snake_case)]
    fn run_shout_read_check_batched(d: usize, valid_claim: bool) {
        let mut rng = StdRng::seed_from_u64(0u64);

        // setup polynomials for shout read check
        let circuit = example_circuit_log_k_valid::<F, K>(4);
        let tilde_val = circuit.z;
        // let A = circuit.A;
        // let B = circuit.B;
        // let C = circuit.C;

        // let k = A[0].len();
        let k = circuit.n;
        let t = circuit.m;

        let A_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_A, k, d);
        let B_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_B, k, d);
        let C_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_C, k, d);

        let addr_A_d = (0..d).map(|i| flatten_matrix(&A_d[i])).collect::<Vec<Vec<F>>>();
        let addr_B_d = (0..d).map(|i| flatten_matrix(&B_d[i])).collect::<Vec<Vec<F>>>();
        let addr_C_d = (0..d).map(|i| flatten_matrix(&C_d[i])).collect::<Vec<Vec<F>>>();

        // let (k, t) = (A[0].len(), A.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);

        // verifier sends this eval point to the prover
        let eval_point = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // The prover comptues the evaluation of tilde_rv at the eval point
        let tilde_rv_A = (0..(1 << log_t)).map(|i| tilde_val[circuit.raw_addresses_A[i]]).collect::<Vec<F>>();
        let tilde_rv_B = (0..(1 << log_t)).map(|i| tilde_val[circuit.raw_addresses_B[i]]).collect::<Vec<F>>();
        let tilde_rv_C = (0..(1 << log_t)).map(|i| tilde_val[circuit.raw_addresses_C[i]]).collect::<Vec<F>>();
        // let tilde_rv_A = (0..(1 << log_t)).map(|i| (0..(1 << log_k)).fold(F::ZERO, |acc, j| acc + A[i][j] * tilde_val[j])).collect::<Vec<F>>();
        // let tilde_rv_B = (0..(1 << log_t)).map(|i| (0..(1 << log_k)).fold(F::ZERO, |acc, j| acc + B[i][j] * tilde_val[j])).collect::<Vec<F>>();
        // let tilde_rv_C = (0..(1 << log_t)).map(|i| (0..(1 << log_k)).fold(F::ZERO, |acc, j| acc + C[i][j] * tilde_val[j])).collect::<Vec<F>>();

        // evaluate at the verifier provided point
        let eq_eval_point = tensor_expand(&eval_point);
        let tilde_rv_A_at_eval_point = inner_product(&eq_eval_point, &tilde_rv_A);
        let tilde_rv_B_at_eval_point = inner_product(&eq_eval_point, &tilde_rv_B);
        let tilde_rv_C_at_eval_point = match valid_claim {
            true => inner_product(&eq_eval_point, &tilde_rv_C),
            false => inner_product(&eq_eval_point, &tilde_rv_C) + F::ONE,
        };

        // init prover
        let shout = SHOUTReadCheckBatched::new(
            addr_A_d.clone(), 
            addr_B_d.clone(), 
            addr_C_d.clone(), 
            circuit.raw_addresses_A.clone(),
            circuit.raw_addresses_B.clone(),
            circuit.raw_addresses_C.clone(),
            log_k,
            log_t,
            tilde_val.clone(), 
            tilde_rv_A_at_eval_point, 
            tilde_rv_B_at_eval_point, 
            tilde_rv_C_at_eval_point, 
            eval_point.clone(),
            d
        );

        // prove 
        let mut prover_transcript = ProverTranscript::<F>::new();
        let (
            r_address, 
            r_cycle, 
            returned_tilde_ra_A_at_r_address_cycle, 
            returned_tilde_ra_B_at_r_address_cycle, 
            returned_tilde_ra_C_at_r_address_cycle, 
            returned_tilde_val_at_r_address
        ) = shout.prove(&mut prover_transcript).unwrap();

        // The prover is expected to prove these openings as well... But for this test we just 
        // assume this is these are correct. This is done in the speedy spartan snark context
        let mut r_address_cycle = r_address.clone();
        r_address_cycle.extend(r_cycle.clone());

        let eq_r_address = tensor_expand(&r_address);

        // 'open' each addr poly at its chunk of r_address
        let mut addr_A_openings = Vec::with_capacity(d);
        let mut addr_B_openings = Vec::with_capacity(d);
        let mut addr_C_openings = Vec::with_capacity(d);

        for i in 0..d {
            let mut r_addr_chunk_cycle = r_address_chunk(&r_address, log_k, d, i);
            r_addr_chunk_cycle.extend(r_cycle.iter().cloned());
            let eq_r_addr_chunk_cycle = tensor_expand(&r_addr_chunk_cycle);

            addr_A_openings.push(inner_product(&eq_r_addr_chunk_cycle, &addr_A_d[i]));
            addr_B_openings.push(inner_product(&eq_r_addr_chunk_cycle, &addr_B_d[i]));
            addr_C_openings.push(inner_product(&eq_r_addr_chunk_cycle, &addr_C_d[i]));
        }

        let expected_tilde_val_at_r_address = inner_product(&tilde_val, &eq_r_address);

        // check final folding results match the true evaluations
        for i in 0..d {
            assert_eq!(returned_tilde_ra_A_at_r_address_cycle[i], addr_A_openings[i]);
            assert_eq!(returned_tilde_ra_B_at_r_address_cycle[i], addr_B_openings[i]);
            assert_eq!(returned_tilde_ra_C_at_r_address_cycle[i], addr_C_openings[i]);
        }
        assert_eq!(returned_tilde_val_at_r_address, expected_tilde_val_at_r_address);
        
        // verify
        let mut verifier_transcript = prover_transcript.to_verifier();
       let (claim, _r_address, r_cycle, batching_scalars) = SHOUTReadCheckBatched::verify(
            log_k, 
            log_t, 
            tilde_rv_A_at_eval_point, 
            tilde_rv_B_at_eval_point, 
            tilde_rv_C_at_eval_point, 
            &mut verifier_transcript
        ).unwrap();

        let eq_r = tensor_expand(&eval_point);
        let eq_r_cycle = tensor_expand(&r_cycle);
        let eq_r_at_r_cycle = inner_product(&eq_r, &eq_r_cycle);

        let mut prod_A_openings = F::ONE;
        let mut prod_B_openings = F::ONE;
        let mut prod_C_openings = F::ONE;
        for i in 0..d {
            prod_A_openings *= addr_A_openings[i];
            prod_B_openings *= addr_B_openings[i];
            prod_C_openings *= addr_C_openings[i];
        }
        let batched_tilde_ra_at_r_address_cycle = 
            batching_scalars[0] * prod_A_openings + 
            batching_scalars[1] * prod_B_openings + 
            batching_scalars[2] * prod_C_openings;
        
        assert_eq!(claim, eq_r_at_r_cycle * batched_tilde_ra_at_r_address_cycle * expected_tilde_val_at_r_address);
    }

    fn r_address_chunk<F: Field>(r_address: &[F], log_k: usize, d: usize, i: usize) -> Vec<F> {
        let bits_per = log_k / d;
        let start = (d - 1 - i) * bits_per; // chunk i, msb first
        (0..bits_per).map(|off| r_address[start + off]).collect()
    }

    #[test]
    fn test_batched_shout_d_eq_1_valid() { 
        run_shout_read_check_batched(1, true); 
    }

    #[test]
    fn test_batched_shout_d_eq_2_valid() { 
        run_shout_read_check_batched(2, true); 
    }

    #[test]
    fn test_batched_shout_d_eq_4_valid() { 
        run_shout_read_check_batched(4, true); 
    }

    #[test]
    #[should_panic]
    fn test_batched_shout_d_eq_1_invalid() { 
        run_shout_read_check_batched(1, false); 
    }

    #[test]
    #[should_panic]
    fn test_batched_shout_d_eq_2_invalid() { 
        run_shout_read_check_batched(2, false); 
    }

    #[test]
    #[should_panic]
    fn test_batched_shout_d_eq_4_invalid() { 
        run_shout_read_check_batched(4, false); 
    }
}