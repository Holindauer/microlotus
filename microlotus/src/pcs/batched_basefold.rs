use crate::{
    field::field::Field,
    sumcheck::sumcheck::{FoldDirection, SumcheckProver, check_round_msg_consistency_quadratic},
    sumcheck::mlecheck::MleCheckProver,
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::Error},
    iopp::{
        batched_fri::{BatchedFRI, BatchedFRIProver},
        fri::{interp_from_challenge_points, determine_interp_indices},
        random_foldable_code::RandomFoldableCode,
        merkle_tree::{MerkleTree, KeccakDigest, InclusionProof, MerkleTreeKeccak},
    },
    pcs::{pcs::BatchedPCSProver, basefold::BasefoldProver},
    profile,
};

/// Batched Basefold/FRI Prover Described In:
/// https://eprint.iacr.org/2024/1571.pdf
/// https://eprint.iacr.org/2023/1071.pdf
#[derive(Clone, Debug)]
pub struct BatchedBasefold<'a, F: Field, MT: MerkleTree> {
    log_n: usize,
    inv_log_rate: usize,
    num_fri_queries: usize,
    fri_folding_arities: Option<Vec<usize>>,
    eval_claim: Option<F>,
    batched_fri: Option<BatchedFRI<'a, F, MT>>,
    aggregate_sumcheck: Option<MleCheckProver<F>>,
    num_polynomials: Option<usize>,
}
    
impl<'a, F: Field, MT: MerkleTree> BatchedBasefold<'a, F, MT> {
    pub fn new(
        log_n: usize, 
        inv_log_rate: usize, 
        num_fri_queries: usize, 
        fri_folding_arities: Option<Vec<usize>>
    ) -> Self {
        
        Self {
            log_n,
            inv_log_rate,
            num_fri_queries,
            fri_folding_arities,
            eval_claim: None,
            batched_fri: None,
            num_polynomials: None,
            aggregate_sumcheck: None,
        }
    }
}


impl<'a, F: Field, MT: MerkleTree> BatchedPCSProver<'a, F, MT> for BatchedBasefold<'a, F, MT> {
    fn commit(
        &mut self,
        mles: &Vec<Vec<F>>,
        encoding_scheme: &'a RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error> {
        profile!("Basefold::commit");

        self.batched_fri = Some(BatchedFRI::<F, MT>::new(
            self.log_n,
            self.inv_log_rate,
            self.fri_folding_arities.clone(),
            encoding_scheme,
        ));
        self.batched_fri.as_mut().unwrap().commit(mles, transcript)?;
        self.num_polynomials = Some(mles.len());
        Ok(())
    }

    fn set_eval_claim(&mut self, _eval_claim: F) { unimplemented!(); }
    fn set_mle(&mut self, _mles: Vec<Vec<F>>) { unimplemented!(); }
    fn set_eval_point(&mut self, _eval_point: Vec<F>) { unimplemented!(); }

    fn setup_sumcheck(&mut self, eval_claims: Vec<F>, mles: Vec<Vec<F>>, transparent_mle: Vec<F>) {
        profile!("Basefold::setup_sumcheck_batched");
        assert!(self.aggregate_sumcheck.is_none() && self.batched_fri.is_some());
        
        // get batching scalars set by in fri commitment
        let batched_fri = self.batched_fri.as_ref().unwrap();
        let lambda_powers = batched_fri.lambda_powers.as_ref().unwrap();
        
        // compute aggregate eval claim from fri batching scalar powers
        let mut aggregate_eval_claim = F::ZERO;
        for (i, &eval_claim) in eval_claims.iter().enumerate() {
            aggregate_eval_claim += lambda_powers[i] * eval_claim;
        }
        
        // Build aggregate polynomial that will match the aggregate codeword
        // note random foldable code is linear
        let n = 1 << self.log_n;
        let mut aggregate_polynomial = vec![F::ZERO; n];
        for (i, mle) in mles.iter().enumerate() {
            let lambda_power = lambda_powers[i];
            for j in 0..n {
                aggregate_polynomial[j] += lambda_power * mle[j];
            }
        }
        
        // setup bivariate mlecheck for the aggregate polynomial
        self.eval_claim = Some(aggregate_eval_claim);
        self.aggregate_sumcheck = Some(
            MleCheckProver::new(
                aggregate_polynomial, 
                transparent_mle, 
                aggregate_eval_claim,
                FoldDirection::HighToLow
            )
        );
    }

    fn prove_non_interactive(mut self, transcript: &mut ProverTranscript<F>) -> Result<(), Error> {
        profile!("Basefold::prove_non_interactive");
        
        // run basefold
        let mut claim = self.eval_claim.unwrap();
        for _ in 0..self.log_n {
            let round_msg = self.execute().unwrap();
            transcript.write_field_vec(&round_msg);
            let challenge = transcript.sample_field_elm();
            claim = check_round_msg_consistency_quadratic(&round_msg, claim, challenge);
            self.fold(challenge, transcript).unwrap();
        }

        // write final sumcheck claim
        transcript.write_field_elm(claim);

        // get final fri oracle
        let batched_fri = self.batched_fri.as_ref().unwrap();
        let fri_final_oracle = batched_fri.fri.round_codewords.last().expect("codeword not found")[0];
        transcript.write_field_elm(fri_final_oracle);

        // Prove batched FRI queries
        let batched_fri = self.batched_fri.as_mut().unwrap();
        batched_fri.prove_queries(self.num_fri_queries, transcript)?;

        Ok(())
    }
}

impl<'a, F: Field, MT: MerkleTree> BasefoldProver<F> for BatchedBasefold<'a, F, MT> {

    fn execute(&mut self) -> Result<Vec<F>, Error> {
        profile!("Basefold::execute");
        Ok(self.aggregate_sumcheck.as_mut().unwrap().execute()?)
    }

    fn fold(&mut self, challenge: F, transcript: &mut ProverTranscript<F>) -> Result<(), Error> {
        profile!("Basefold::fold");
        self.aggregate_sumcheck.as_mut().unwrap().fold(challenge)?;
        let batched_fri = self.batched_fri.as_mut().expect("batched_fri not initialized");
        batched_fri.fold(challenge, transcript)?;
        Ok(())
    }

    fn finalize(self, transcript: &mut ProverTranscript<F>) -> Result<(Vec<F>, Vec<F>), Error> {
        profile!("Basefold::finalize");
        let batched_fri = self.batched_fri.as_ref().expect("batched_fri not initialized");
        let fri_final_oracle = batched_fri.finalize(transcript)?;
        let sumcheck_final_claim = self.aggregate_sumcheck.unwrap().finalize()?;
        Ok((vec![fri_final_oracle], sumcheck_final_claim))
    }
}

// relate final FRI oracle to the sumcheck claim
pub fn check_fri_sumcheck_consistency<F: Field>(
    fri_final_oracle: F,
    sumcheck_final_claim: F,
    eq_at_r: F,
) {
    assert_eq!(fri_final_oracle * eq_at_r, sumcheck_final_claim, "basefold fri/sumcheck inconsistent");
}


pub fn verify_batched_basefold_non_interactive_proof<F: Field>(
    eval_claims: Vec<F>,
    log_n: usize,
    num_polynomials: usize,
    num_fri_queries: usize,
    fri_folding_arities: Option<Vec<usize>>,
    encoding_scheme: &RandomFoldableCode<F>,
    transcript: &mut VerifierTranscript<F>,
) -> (F, F, Vec<F>) {
    let fri_folding_arities = fri_folding_arities.unwrap_or(vec![1; log_n]);

    // read unaggregated polynomial commitments
    let mut unaggregated_poly_commitments = Vec::with_capacity(num_polynomials);
    for _ in 0..num_polynomials {
        unaggregated_poly_commitments.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
    }

    // sample batching scalars
    let lambda = transcript.sample_field_elm();
    let mut lambda_pows = Vec::with_capacity(num_polynomials);
    let mut pow = F::ONE;
    for _ in 0..num_polynomials {
        lambda_pows.push(pow);
        pow = pow * lambda;
    }
    
    // Compute aggregate eval_claim
    let mut aggregate_eval_claim = F::ZERO;
    for (i, &eval_claim) in eval_claims.iter().enumerate() {
        aggregate_eval_claim += lambda_pows[i] * eval_claim;
    }

    // read aggregate commitment
    let mut aggregate_commitments = Vec::new();
    aggregate_commitments.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));

    // Read round messages, challenges, and aggregate commitments
    let mut basefold_challenges = Vec::with_capacity(log_n);
    let mut round_msgs = Vec::with_capacity(log_n);
    let mut fold_challenges = Vec::new();
    let mut commit_round_idx = 0;
    let mut folds_in_current_round = 0;

    for _ in 0..log_n {
        // Read Basefold round message
        round_msgs.push(transcript.read_field_vec());
        
        // Read Basefold challenge (same as FRI fold challenge)
        let challenge = transcript.sample_field_elm();
        basefold_challenges.push(challenge);
        fold_challenges.push(challenge);
        folds_in_current_round += 1;

        // Read FRI commit if a commit round
        if commit_round_idx < fri_folding_arities.len() {
            let arity = fri_folding_arities[commit_round_idx];
            if folds_in_current_round == arity {
                aggregate_commitments.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
                commit_round_idx += 1;
                folds_in_current_round = 0;
            }
        }
    }

    // Read final sumcheck claim and FRI oracle
    let sumcheck_final_claim = transcript.read_field_elm();
    let fri_final_oracle = transcript.read_field_elm();

    // verify sumcheck
    let mut claim = aggregate_eval_claim;
    for (round_msg, &challenge) in round_msgs.iter().zip(basefold_challenges.iter()) {
        let next_claim = check_round_msg_consistency_quadratic(round_msg, claim, challenge);
        claim = next_claim;
    }
    assert_eq!(claim, sumcheck_final_claim, "final sumcheck claim inconsistent");

    // 7) Verify FRI queries (including aggregation check at layer-0)
    let initial_codeword_len = 1 << (log_n + encoding_scheme.log_rate);
    let initial_folding_arity = *fri_folding_arities.get(0).unwrap_or(&1);

    for _ in 0..num_fri_queries {
        let mut round_idx = 0usize;
        let mut commit_round = 0usize;
        let mut challenge_idx = transcript.sample_usize() % (initial_codeword_len >> initial_folding_arity);

        for &arity_i in &fri_folding_arities {
            let codeword_curr_len = initial_codeword_len >> round_idx;
            challenge_idx = challenge_idx % (codeword_curr_len >> arity_i);

            let interp_indices = determine_interp_indices(challenge_idx, codeword_curr_len, arity_i);
            let interp_vals = transcript.read_field_vec();

            // Verify aggregate proofs at layer commit_round
            for j in 0..interp_indices.len() {
                let proof = InclusionProof::from_bytes(&transcript.read_bytes());
                assert!(MerkleTreeKeccak::verify_inclusion_proof(
                    &interp_vals[j].to_bytes(), &proof, &aggregate_commitments[commit_round]));
            }

            // Aggregation check only at layer 0
            if commit_round == 0 {
                for pos in 0..interp_indices.len() {
                    let mut lin = F::ZERO;
                    for j in 0..num_polynomials {
                        let unaggregated_value = transcript.read_field_elm();
                        let inclusion_proof = InclusionProof::from_bytes(&transcript.read_bytes());
                        assert!(MerkleTreeKeccak::verify_inclusion_proof(
                            &unaggregated_value.to_bytes(), &inclusion_proof, &unaggregated_poly_commitments[j]));
                        lin = lin + lambda_pows[j] * unaggregated_value;
                    }
                    assert_eq!(lin, interp_vals[pos]);
                }
            }

            // Interpolate the expected next value from the fold challenge
            let challenges_i = &fold_challenges[round_idx .. round_idx + arity_i];
            let interpolated_value = interp_from_challenge_points(
                interp_vals,
                &interp_indices,
                arity_i,
                round_idx,
                log_n,
                encoding_scheme.log_rate,
                encoding_scheme,
                challenges_i,
            );

            let claimed_next_value = transcript.read_field_elm();
            let next_inclusion_proof = InclusionProof::from_bytes(&transcript.read_bytes());

            assert!(MerkleTreeKeccak::verify_inclusion_proof(
                &claimed_next_value.to_bytes(), &next_inclusion_proof, &aggregate_commitments[commit_round + 1]));
            assert_eq!(interpolated_value, claimed_next_value);

            round_idx += arity_i;
            commit_round += 1;
        }
    }

    (fri_final_oracle, sumcheck_final_claim, basefold_challenges)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::baby_bear::BabyBearField,
        core::{utils::{inner_product, tensor_expand, eq_r_eval}, test_utils::random_mle},
        iopp::merkle_tree::MerkleTreeKeccak,
    };
    use rand::{rngs::StdRng, SeedableRng};

    type F = BabyBearField;
    type MT = MerkleTreeKeccak;

    const NUM_FRI_QUERIES: usize = 4;
    const LOG_N: usize = 4;
    const INV_LOG_RATE: usize = 2;
    const RFC_SEED: u64 = 0;
    const NUM_MLES: usize = 3;

    fn run_basefold_prove_and_verify(valid_proof: bool) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mles: Vec<Vec<F>> = (0..NUM_MLES).map(|_| random_mle(&mut rng, LOG_N)).collect();
        let eval_point = (0..LOG_N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eval_point_tensor = tensor_expand(&eval_point);

        let encoding_scheme = RandomFoldableCode::new(LOG_N, INV_LOG_RATE, RFC_SEED);
        let mut transcript: ProverTranscript<F> = ProverTranscript::new(0u64);

        let mut basefold_prover = BatchedBasefold::<'_, F, MT>::new(LOG_N, INV_LOG_RATE, NUM_FRI_QUERIES, None);

        BatchedPCSProver::commit(&mut basefold_prover, &mles, &encoding_scheme, &mut transcript).unwrap();
        
        // Compute individual eval_claims for each MLE
        let mut eval_claims: Vec<F> = mles.iter()
            .map(|mle| inner_product(&eval_point_tensor, mle)).collect();
        
        if !valid_proof { eval_claims[0] = eval_claims[0] + F::ONE; }
        
        BatchedPCSProver::setup_sumcheck(&mut basefold_prover, eval_claims.clone(), mles, eval_point_tensor.clone());
        BatchedPCSProver::prove_non_interactive(basefold_prover, &mut transcript).unwrap();

        let mut verifier_transcript = transcript.to_verifier();

        let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) = verify_batched_basefold_non_interactive_proof(
            eval_claims,
            LOG_N,
            NUM_MLES,
            NUM_FRI_QUERIES,
            None,
            &encoding_scheme,
            &mut verifier_transcript,
        );

        // fri folds high to low atm so we need to reverse the challenges
        let mut rev_basefold_challenges: Vec<F> = basefold_challenges.to_vec();
        rev_basefold_challenges.reverse();

        let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);

        check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);
    }

    #[test]
    fn test_basefold_non_interactive_valid_proof() {
        run_basefold_prove_and_verify(true);
    }

    #[test]
    #[should_panic]
    fn test_basefold_non_interactive_invalid_proof() {
        run_basefold_prove_and_verify(false);
    }
}
