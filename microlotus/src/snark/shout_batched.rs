use crate::{
    field::Field, profile, 
    core::{utils::{tensor_expand, fold_mle_low_to_high, Error}, transcript::{ProverTranscript, VerifierTranscript}}, 
    sumcheck::sumcheck::check_round_msg_consistency_quadratic,
    snark::shout::SHOUTReadCheck,
};
pub struct SHOUTReadCheckBatched<F: Field> {
    tilde_val: Vec<F>,
    tilde_ra_A: Vec<F>,
    tilde_ra_B: Vec<F>,
    tilde_ra_C: Vec<F>,
    eval_point: Vec<F>,
    eval_claim_A: F,
    eval_claim_B: F,
    eval_claim_C: F,
    log_k: usize,
    log_t: usize,
}

impl <F: Field> SHOUTReadCheckBatched<F> {

    // Assume a commitment has already been made to ~ra
    pub fn new(
        tilde_ra_A: Vec<F>, 
        tilde_ra_B: Vec<F>,
        tilde_ra_C: Vec<F>,
        log_k: usize,
        log_t: usize,
        // one_hot_matrix_A: &Vec<Vec<F>>,
        // one_hot_matrix_B: &Vec<Vec<F>>,
        // one_hot_matrix_C: &Vec<Vec<F>>,
        tilde_val: Vec<F>,
        eval_claim_A: F,
        eval_claim_B: F,
        eval_claim_C: F,
        eval_point: Vec<F>,
    ) -> Self {

        // let (k, t) = (one_hot_matrix_A[0].len(), one_hot_matrix_A.len());
        // let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);

        // assert!(k.is_power_of_two());
        // assert!(t.is_power_of_two());

        Self { 
            tilde_val, 
            tilde_ra_A, 
            tilde_ra_B, 
            tilde_ra_C, 
            eval_point, 
            eval_claim_A, 
            eval_claim_B, 
            eval_claim_C, 
            log_k, 
            log_t
        }
    }

    /// The prover comes to the protocol with an evaluation point provided by the verifier 
    /// by some means. The prove computes an evaluation of tilde_rv at the eval point, which
    /// forms the sumcheck claim. Then the prover engages in the SHOUT read checking sumcheck
    /// protocol, this reduces to the following eval claim:
    /// eq(r, r_address, r_cycle) * tilde_ra(r_address, r_cycle) * tilde_val(r_address)
    /// the prover is expected to prove these openings as well.
    pub fn prove_non_interactive(self, transcript: &mut ProverTranscript<F>) -> Result<(Vec<F>, Vec<F>, F, F, F, F), Error> {

        // evaluation point
        // let r = self.eval_point.clone();
        let mut eq_r_fold = tensor_expand(&self.eval_point);

        // Next, engage in SHOUT protocol for read checking
        let mut tilde_val_fold = self.tilde_val.clone();
        let mut tilde_ra_A_fold = self.tilde_ra_A.clone();
        let mut tilde_ra_B_fold = self.tilde_ra_B.clone();
        let mut tilde_ra_C_fold = self.tilde_ra_C.clone();

        let mut r_address = Vec::with_capacity(self.log_k);
        let mut r_cycle = Vec::with_capacity(self.log_t);

        let batching_scalars = transcript.sample_field_vector(3);

        // first log(K) rounds
        let mut claim_batched = 
            batching_scalars[0] * self.eval_claim_A + 
            batching_scalars[1] * self.eval_claim_B + 
            batching_scalars[2] * self.eval_claim_C;

        for i in 0..self.log_k {
            // write round msgs to transcript
            let g_A = SHOUTReadCheck::round_message_k_variables(&eq_r_fold, &tilde_ra_A_fold, &tilde_val_fold);
            let g_B = SHOUTReadCheck::round_message_k_variables(&eq_r_fold, &tilde_ra_B_fold, &tilde_val_fold);
            let g_C = SHOUTReadCheck::round_message_k_variables(&eq_r_fold, &tilde_ra_C_fold, &tilde_val_fold);

            let g_batched = [
                batching_scalars[0]*g_A[0] + batching_scalars[1]*g_B[0] + batching_scalars[2]*g_C[0],
                batching_scalars[0]*g_A[1] + batching_scalars[1]*g_B[1] + batching_scalars[2]*g_C[1],
                batching_scalars[0]*g_A[2] + batching_scalars[1]*g_B[2] + batching_scalars[2]*g_C[2],
            ];

            transcript.write_field_vec(&g_batched);

            // sample challenge
            r_address.push(transcript.sample_field_vector(1)[0]);

            // check round msg consistency
            claim_batched = check_round_msg_consistency_quadratic(&g_batched, claim_batched, r_address[i]);

            fold_mle_low_to_high(&mut tilde_val_fold, r_address[i]);
            fold_mle_low_to_high(&mut tilde_ra_A_fold, r_address[i]);
            fold_mle_low_to_high(&mut tilde_ra_B_fold, r_address[i]);
            fold_mle_low_to_high(&mut tilde_ra_C_fold, r_address[i]);
        }
        for i in 0..self.log_t {
            // write round msgs to transcript
            let g_A = SHOUTReadCheck::round_message_j_variables(&eq_r_fold, &tilde_ra_A_fold, &tilde_val_fold);
            let g_B = SHOUTReadCheck::round_message_j_variables(&eq_r_fold, &tilde_ra_B_fold, &tilde_val_fold);
            let g_C = SHOUTReadCheck::round_message_j_variables(&eq_r_fold, &tilde_ra_C_fold, &tilde_val_fold);

            let g_batched = [
                batching_scalars[0]*g_A[0] + batching_scalars[1]*g_B[0] + batching_scalars[2]*g_C[0],
                batching_scalars[0]*g_A[1] + batching_scalars[1]*g_B[1] + batching_scalars[2]*g_C[1],
                batching_scalars[0]*g_A[2] + batching_scalars[1]*g_B[2] + batching_scalars[2]*g_C[2],
            ];
            transcript.write_field_vec(&g_batched);

            // sample challenge
            r_cycle.push(transcript.sample_field_vector(1)[0]);

            // check round msg consistency
            claim_batched = check_round_msg_consistency_quadratic(&g_batched, claim_batched, r_cycle[i]);

            fold_mle_low_to_high(&mut eq_r_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut tilde_ra_A_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut tilde_ra_B_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut tilde_ra_C_fold, r_cycle[i]);
        }

        Ok((r_address, r_cycle, tilde_ra_A_fold[0], tilde_ra_B_fold[0], tilde_ra_C_fold[0], tilde_val_fold[0]))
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
    pub fn verify_non_interactive(
        log_k: usize,
        log_t: usize,
        tilde_rv_A_at_eval_point: F,
        tilde_rv_B_at_eval_point: F,
        tilde_rv_C_at_eval_point: F,
        transcript: &mut VerifierTranscript<F>
    ) -> Result<(F, Vec<F>, Vec<F>, Vec<F>), Error> {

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
            r_address.push(transcript.sample_field_vector(1)[0]);
        }
        // next log(T) rounds
        for _ in 0..log_t {
            round_msgs_j_rounds.push(transcript.read_field_vec());
            r_cycle.push(transcript.sample_field_vector(1)[0]);
        }
        
        // Next verify the SHOUT proof 
        let mut claim = tilde_rv_batched_at_eval_point;
        for i in 0..log_k {
            claim = check_round_msg_consistency_quadratic(&round_msgs_k_rounds[i], claim, r_address[i]);
        }
        for i in 0..log_t { 
            claim = check_round_msg_consistency_quadratic(&round_msgs_j_rounds[i], claim, r_cycle[i]);
        }
    
        Ok((claim, r_address, r_cycle, batching_scalars))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        snark::plonkish_circuit::example_plonkish_circuit_valid,
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        core::utils::{tensor_expand, inner_product, flatten_matrix},
        iopp::{random_foldable_code::RandomFoldableCode},
    };

    type F = FermatTower<FermatPrimeField>;
    const INV_LOG_RATE: usize = 1;

    #[allow(non_snake_case)]
    fn run_shout_read_check_batched(valid_claim: bool) {
        let mut rng = StdRng::seed_from_u64(0u64);

        // setup polynomials for shout read check
        let circuit = example_plonkish_circuit_valid::<F>();
        let tilde_val = circuit.z;
        let A = circuit.A;
        let B = circuit.B;
        let C = circuit.C;
        let tilde_ra_A = flatten_matrix(&A);
        let tilde_ra_B = flatten_matrix(&B);
        let tilde_ra_C = flatten_matrix(&C);

        let (k, t) = (A[0].len(), A.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);

        // verifier sends this eval point to the prover
        let eval_point = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // The prover comptues the evaluation of tilde_rv at the eval point
        let tilde_rv_A = (0..(1 << log_t)).map(|i| (0..(1 << log_k)).fold(F::ZERO, |acc, j| acc + A[i][j] * tilde_val[j])).collect::<Vec<F>>();
        let tilde_rv_B = (0..(1 << log_t)).map(|i| (0..(1 << log_k)).fold(F::ZERO, |acc, j| acc + B[i][j] * tilde_val[j])).collect::<Vec<F>>();
        let tilde_rv_C = (0..(1 << log_t)).map(|i| (0..(1 << log_k)).fold(F::ZERO, |acc, j| acc + C[i][j] * tilde_val[j])).collect::<Vec<F>>();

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
            tilde_ra_A.clone(), 
            tilde_ra_B.clone(), 
            tilde_ra_C.clone(), 
            log_k,
            log_t,
            tilde_val.clone(), 
            tilde_rv_A_at_eval_point, 
            tilde_rv_B_at_eval_point, 
            tilde_rv_C_at_eval_point, 
            eval_point.clone()
        );

        // prove 
        let mut prover_transcript = ProverTranscript::<F>::new(0u64);
        let (
            r_address, 
            r_cycle, 
            returned_tilde_ra_A_at_r_address_cycle, 
            returned_tilde_ra_B_at_r_address_cycle, 
            returned_tilde_ra_C_at_r_address_cycle, 
            returned_tilde_val_at_r_address
        ) = shout.prove_non_interactive(&mut prover_transcript).unwrap();

        // The prover is expected to prove these openings as well... But for this test we just 
        // assume this is these are correct. This is done in the speedy spartan snark context
        let mut r_address_cycle = r_address.clone();
        r_address_cycle.extend(r_cycle.clone());

        let eq_r_address = tensor_expand(&r_address);
        let eq_r_address_cycle = tensor_expand(&r_address_cycle);

        let expected_tilde_ra_A_at_r_address_cycle = inner_product(&tilde_ra_A, &eq_r_address_cycle);
        let expected_tilde_ra_B_at_r_address_cycle = inner_product(&tilde_ra_B, &eq_r_address_cycle);
        let expected_tilde_ra_C_at_r_address_cycle = inner_product(&tilde_ra_C, &eq_r_address_cycle);
        let expected_tilde_val_at_r_address = inner_product(&tilde_val, &eq_r_address);

        assert_eq!(returned_tilde_ra_A_at_r_address_cycle, expected_tilde_ra_A_at_r_address_cycle);
        assert_eq!(returned_tilde_ra_B_at_r_address_cycle, expected_tilde_ra_B_at_r_address_cycle);
        assert_eq!(returned_tilde_ra_C_at_r_address_cycle, expected_tilde_ra_C_at_r_address_cycle);
        assert_eq!(returned_tilde_val_at_r_address, expected_tilde_val_at_r_address);
        
        // verify
        let mut verifier_transcript = prover_transcript.to_verifier();
       let (claim, r_address, r_cycle, batching_scalars) = SHOUTReadCheckBatched::verify_non_interactive(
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

        // this opening must be proven too, but for this test we only care about the sumcheck
        let batched_tilde_ra_at_r_address_cycle = 
            batching_scalars[0] * expected_tilde_ra_A_at_r_address_cycle + 
            batching_scalars[1] * expected_tilde_ra_B_at_r_address_cycle + 
            batching_scalars[2] * expected_tilde_ra_C_at_r_address_cycle;
        
        assert_eq!(claim, eq_r_at_r_cycle * batched_tilde_ra_at_r_address_cycle * expected_tilde_val_at_r_address);
    }

    #[test]
    fn test_shout_valid() { 
        run_shout_read_check_batched(true); 
    }

    #[test]
    #[should_panic]
    fn test_shout_invalid() { 
        run_shout_read_check_batched(false); 
    }

    #[allow(non_snake_case)]
    #[test]
    fn test_batched_codeword_linearity() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_plonkish_circuit_valid::<F>();

        let (A, B, C) = (circuit.A, circuit.B, circuit.C);

        let (k, t) = (A[0].len(), A.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);
        assert!(k.is_power_of_two());
        assert!(t.is_power_of_two());

        let tilde_ra_A = flatten_matrix(&A);
        let tilde_ra_B = flatten_matrix(&B);
        let tilde_ra_C = flatten_matrix(&C);

        let encoding_scheme_ra: RandomFoldableCode<F> = RandomFoldableCode::new(log_k + log_t, INV_LOG_RATE, &mut rng);

        let batching_scalars = (0..3).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let tilde_ra_batched = (0..tilde_ra_A.len()).map(|i| {
            batching_scalars[0] * tilde_ra_A[i] + 
            batching_scalars[1] * tilde_ra_B[i] + 
            batching_scalars[2] * tilde_ra_C[i]
        }).collect::<Vec<F>>();

        let tilde_ra_batched_encoded = encoding_scheme_ra.encode(&tilde_ra_batched);

        let tilde_ra_A_encoded = encoding_scheme_ra.encode(&tilde_ra_A);
        let tilde_ra_B_encoded = encoding_scheme_ra.encode(&tilde_ra_B);
        let tilde_ra_C_encoded = encoding_scheme_ra.encode(&tilde_ra_C);

        // test code linearity
        for i in 0..tilde_ra_batched_encoded.len() {
            assert_eq!(
                tilde_ra_batched_encoded[i], 
                batching_scalars[0] * tilde_ra_A_encoded[i] + 
                batching_scalars[1] * tilde_ra_B_encoded[i] + 
                batching_scalars[2] * tilde_ra_C_encoded[i]
            );
        }
    }

    /// A sumcheck can be batched by sampling batching scalars and using these to take a linear combination
    /// of the polynomials involved in the sum. 
    #[allow(non_snake_case)]
    #[test]
    fn test_batched_shout_algebra() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_plonkish_circuit_valid::<F>();

        let tilde_val = circuit.z;

        let (A, B, C) = (circuit.A, circuit.B, circuit.C);

        let (k, t) = (A[0].len(), A.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);
        assert!(k.is_power_of_two());
        assert!(t.is_power_of_two());

        let tilde_ra_A = flatten_matrix(&A);
        let tilde_ra_B = flatten_matrix(&B);
        let tilde_ra_C = flatten_matrix(&C);

        let encoding_scheme_ra: RandomFoldableCode<F> = RandomFoldableCode::new(log_k + log_t, INV_LOG_RATE, &mut rng);

        let batching_scalars = (0..3).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let tilde_ra_batched = (0..tilde_ra_A.len()).map(|i| {
            batching_scalars[0] * tilde_ra_A[i] + 
            batching_scalars[1] * tilde_ra_B[i] + 
            batching_scalars[2] * tilde_ra_C[i]
        }).collect::<Vec<F>>();

        let tilde_ra_batched_encoded = encoding_scheme_ra.encode(&tilde_ra_batched);

        let tilde_ra_A_encoded = encoding_scheme_ra.encode(&tilde_ra_A);
        let tilde_ra_B_encoded = encoding_scheme_ra.encode(&tilde_ra_B);
        let tilde_ra_C_encoded = encoding_scheme_ra.encode(&tilde_ra_C);

        // test code linearity
        for i in 0..tilde_ra_batched_encoded.len() {
            assert_eq!(
                tilde_ra_batched_encoded[i], 
                batching_scalars[0] * tilde_ra_A_encoded[i] + 
                batching_scalars[1] * tilde_ra_B_encoded[i] + 
                batching_scalars[2] * tilde_ra_C_encoded[i]
            );
        }

        let tilde_rv_A = (0..t).map(|i| (0..k).fold(F::ZERO, |acc, j| acc + A[i][j] * tilde_val[j])).collect::<Vec<F>>();
        let tilde_rv_B = (0..t).map(|i| (0..k).fold(F::ZERO, |acc, j| acc + B[i][j] * tilde_val[j])).collect::<Vec<F>>();
        let tilde_rv_C = (0..t).map(|i| (0..k).fold(F::ZERO, |acc, j| acc + C[i][j] * tilde_val[j])).collect::<Vec<F>>();

        // evaluation point
        let r = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let mut eq_r_fold = tensor_expand(&r);

        // evaluate rv polynomials at the eval point
        let tilde_rv_A_at_r = inner_product(&eq_r_fold, &tilde_rv_A);
        let tilde_rv_B_at_r = inner_product(&eq_r_fold, &tilde_rv_B);
        let tilde_rv_C_at_r = inner_product(&eq_r_fold, &tilde_rv_C);


        // Next, engage in SHOUT protocol for read checking
        let mut lookup_table_fold = tilde_val.clone();
        let mut tilde_ra_fold_A = tilde_ra_A.clone();
        let mut tilde_ra_fold_B = tilde_ra_B.clone();
        let mut tilde_ra_fold_C = tilde_ra_C.clone();

        let mut r_address = Vec::with_capacity(log_k);
        let mut r_cycle = Vec::with_capacity(log_t);

        // first log(K) rounds
        let mut claim_batched = 
            batching_scalars[0] * tilde_rv_A_at_r + 
            batching_scalars[1] * tilde_rv_B_at_r + 
            batching_scalars[2] * tilde_rv_C_at_r;

        for i in 0..log_k {
            // write round msgs to transcript
            let g_A = SHOUTReadCheck::round_message_k_variables(&eq_r_fold, &tilde_ra_fold_A, &lookup_table_fold);
            let g_B = SHOUTReadCheck::round_message_k_variables(&eq_r_fold, &tilde_ra_fold_B, &lookup_table_fold);
            let g_C = SHOUTReadCheck::round_message_k_variables(&eq_r_fold, &tilde_ra_fold_C, &lookup_table_fold);

            let g_batched = [
                batching_scalars[0]*g_A[0] + batching_scalars[1]*g_B[0] + batching_scalars[2]*g_C[0],
                batching_scalars[0]*g_A[1] + batching_scalars[1]*g_B[1] + batching_scalars[2]*g_C[1],
                batching_scalars[0]*g_A[2] + batching_scalars[1]*g_B[2] + batching_scalars[2]*g_C[2],
            ];

            // sample challenge
            r_address.push(F::random(&mut rng));

            // check round msg consistency
            claim_batched = check_round_msg_consistency_quadratic(&g_batched, claim_batched, r_address[i]);

            fold_mle_low_to_high(&mut lookup_table_fold, r_address[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold_A, r_address[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold_B, r_address[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold_C, r_address[i]);
        }
        for i in 0..log_t {
            // write round msgs to transcript
            let g_A = SHOUTReadCheck::round_message_j_variables(&eq_r_fold, &tilde_ra_fold_A, &lookup_table_fold);
            let g_B = SHOUTReadCheck::round_message_j_variables(&eq_r_fold, &tilde_ra_fold_B, &lookup_table_fold);
            let g_C = SHOUTReadCheck::round_message_j_variables(&eq_r_fold, &tilde_ra_fold_C, &lookup_table_fold);

            let g_batched = [
                batching_scalars[0]*g_A[0] + batching_scalars[1]*g_B[0] + batching_scalars[2]*g_C[0],
                batching_scalars[0]*g_A[1] + batching_scalars[1]*g_B[1] + batching_scalars[2]*g_C[1],
                batching_scalars[0]*g_A[2] + batching_scalars[1]*g_B[2] + batching_scalars[2]*g_C[2],
            ];

            // sample challenge
            r_cycle.push(F::random(&mut rng));

            // check round msg consistency
            claim_batched = check_round_msg_consistency_quadratic(&g_batched, claim_batched, r_cycle[i]);

            fold_mle_low_to_high(&mut eq_r_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold_A, r_cycle[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold_B, r_cycle[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold_C, r_cycle[i]);
        }

        // concatenate r_address and r_cycle
        let mut r_addres_cycle = r_address.clone();
        r_addres_cycle.extend(r_cycle.clone());

        let eq_r = tensor_expand(&r);
        let eq_r_addres_cycle = tensor_expand(&r_addres_cycle);
        let eq_r_cycle = tensor_expand(&r_cycle);
        let eq_r_address = tensor_expand(&r_address);

        let eq_r_at_r_cycle = inner_product(&eq_r, &eq_r_cycle);
        let tilde_ra_A_at_claim = inner_product(&tilde_ra_A, &eq_r_addres_cycle);
        let tilde_ra_B_at_claim = inner_product(&tilde_ra_B, &eq_r_addres_cycle);
        let tilde_ra_C_at_claim = inner_product(&tilde_ra_C, &eq_r_addres_cycle);
        let z_at_claim = inner_product(&tilde_val, &eq_r_address);

        // batched final assertion
        assert_eq!(claim_batched, eq_r_at_r_cycle * (
            batching_scalars[0] * tilde_ra_A_at_claim + 
            batching_scalars[1] * tilde_ra_B_at_claim + 
            batching_scalars[2] * tilde_ra_C_at_claim
        ) * z_at_claim);
    }
}