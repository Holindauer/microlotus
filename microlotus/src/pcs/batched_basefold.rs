use crate::{
    core::{
        transcript::{ProverTranscript, VerifierTranscript},
        utils::Error,
    },
    field::field::Field,
    iopp::{
        batched_fri::{BatchedFRI, BatchedFRIProver, verify_batched_fri_queries},
        fri::oracle_skip_by_target_increment,
        merkle_tree::{KeccakDigest, MerkleTree},
        rfc_prebuilt_table::RandomFoldableCode,
    },
    pcs::{basefold::BasefoldProver, pcs::BatchedPCSProver},
    profile,
    sumcheck::bivariate_mlecheck::BivariateMLECheckProver,
    sumcheck::sumcheck::{FoldDirection, SumcheckProver, check_round_msg_consistency_quadratic},
};

/// Batched Basefold/FRI Prover Described In:
/// https://eprint.iacr.org/2024/1571.pdf
/// https://eprint.iacr.org/2023/1071.pdf
#[derive(Clone, Debug)]
pub struct BatchedBasefold<F: Field, MT: MerkleTree> {
    log_n: usize,
    num_fri_queries: usize,
    eval_claim: Option<F>,
    batched_fri: BatchedFRI<F, MT>,
    aggregate_sumcheck: Option<BivariateMLECheckProver<F>>,
    num_polynomials: Option<usize>,
}

impl<F: Field, MT: MerkleTree> BatchedBasefold<F, MT> {
    pub fn new(
        log_n: usize,
        inv_log_rate: usize,
        num_fri_queries: usize,
        target_oracle_skip_arity: usize,
    ) -> Self {
        let batched_fri = BatchedFRI::<F, MT>::new(log_n, inv_log_rate, target_oracle_skip_arity);

        Self {
            log_n,
            num_fri_queries,
            eval_claim: None,
            batched_fri: batched_fri,
            num_polynomials: None,
            aggregate_sumcheck: None,
        }
    }
}

impl<F: Field, MT: MerkleTree> BatchedPCSProver<F, MT> for BatchedBasefold<F, MT> {
    fn commit(
        &mut self,
        mles: &Vec<Vec<F>>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error> {
        profile!("Basefold::commit");

        self.batched_fri
            .commit(mles, &encoding_scheme, transcript)?;
        self.num_polynomials = Some(mles.len());
        Ok(())
    }

    #[inline(always)]
    fn accept_commitments(
        &mut self,
        polynomials: &Vec<Vec<F>>,
        commitments: Vec<(Vec<u8>, Vec<F>, MT)>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error> {
        self.batched_fri.accept_commitments(
            polynomials,
            commitments,
            &encoding_scheme,
            transcript,
        )?;
        self.num_polynomials = Some(polynomials.len());
        Ok(())
    }

    fn set_eval_claims(&mut self, _eval_claim: Vec<F>) {
        unimplemented!();
    }
    fn set_mles(&mut self, _mles: Vec<Vec<F>>) {
        unimplemented!();
    }
    fn set_eval_point(&mut self, _eval_point: Vec<F>) {
        unimplemented!();
    }

    fn setup_sumcheck(&mut self, eval_claims: Vec<F>, mles: Vec<Vec<F>>, transparent_mle: Vec<F>) {
        profile!("Basefold::setup_sumcheck_batched");
        assert!(self.aggregate_sumcheck.is_none());

        // get batching scalars set by in fri commitment
        let lambda_powers = self.batched_fri.lambda_powers.as_ref().unwrap();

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
        self.aggregate_sumcheck = Some(BivariateMLECheckProver::new(
            aggregate_polynomial,
            transparent_mle,
            aggregate_eval_claim,
            FoldDirection::HighToLow,
        ));
    }

    fn prove(
        mut self,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error> {
        profile!("Basefold::prove");

        // run basefold
        let mut claim = self.eval_claim.unwrap();
        for _ in 0..self.log_n {
            let round_msg = self.execute().unwrap();
            transcript.write_field_vec(&round_msg);
            let challenge = transcript.sample_field_elm();
            claim = check_round_msg_consistency_quadratic(&round_msg, claim, challenge);
            self.fold(challenge, &encoding_scheme, transcript).unwrap();
        }

        // write final sumcheck claim
        transcript.write_field_elm(claim);

        // get final fri oracle
        let _fri_final_oracle = self.batched_fri.finalize(transcript).unwrap();

        // Prove batched FRI queries
        self.batched_fri
            .prove_queries(self.num_fri_queries, &encoding_scheme, transcript)?;

        Ok(())
    }
}

impl<F: Field, MT: MerkleTree> BasefoldProver<F> for BatchedBasefold<F, MT> {
    fn execute(&mut self) -> Result<Vec<F>, Error> {
        profile!("Basefold::execute");
        Ok(self.aggregate_sumcheck.as_mut().unwrap().execute()?)
    }

    fn fold(
        &mut self,
        challenge: F,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error> {
        profile!("Basefold::fold");
        self.aggregate_sumcheck.as_mut().unwrap().fold(challenge)?;
        self.batched_fri
            .fold(challenge, &encoding_scheme, transcript)?;
        Ok(())
    }

    fn finalize(self, transcript: &mut ProverTranscript<F>) -> Result<(Vec<F>, Vec<F>), Error> {
        profile!("Basefold::finalize");
        let fri_final_oracle = self.batched_fri.finalize(transcript)?;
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
    assert_eq!(
        fri_final_oracle * eq_at_r,
        sumcheck_final_claim,
        "basefold fri/sumcheck inconsistent"
    );
}

pub fn verify_batched_basefold_non_interactive_proof<F: Field>(
    unaggregated_poly_commitments: &Vec<KeccakDigest>,
    initial_aggregate_commitment: KeccakDigest,
    lambda_powers: Vec<F>,
    eval_claims: Vec<F>,
    log_n: usize,
    inv_log_rate: usize,
    num_polynomials: usize,
    num_fri_queries: usize,
    target_oracle_skip_arity: usize,
    encoding_scheme: &RandomFoldableCode<F>,
    transcript: &mut VerifierTranscript<F>,
) -> Result<(F, F, Vec<F>), Error> {
    let fri_oracle_skipping_arities =
        oracle_skip_by_target_increment(log_n, target_oracle_skip_arity).unwrap();

    // Compute aggregate eval_claim
    let mut aggregate_eval_claim = F::ZERO;
    for (i, &eval_claim) in eval_claims.iter().enumerate() {
        aggregate_eval_claim += lambda_powers[i] * eval_claim;
    }

    // read aggregate commitment
    let mut aggregate_commitments = Vec::new();
    aggregate_commitments.push(initial_aggregate_commitment);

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
        if commit_round_idx < fri_oracle_skipping_arities.len() {
            let arity = fri_oracle_skipping_arities[commit_round_idx];
            if folds_in_current_round == arity {
                aggregate_commitments
                    .push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
                commit_round_idx += 1;
                folds_in_current_round = 0;
            }
        }
    }

    // Read final sumcheck claim
    let sumcheck_final_claim = transcript.read_field_elm();

    // verify final fri oracle is a codeword
    let final_fri_oracle_codeword = transcript.read_field_vec();
    let final_codeword_len = 1 << inv_log_rate;
    assert_eq!(final_fri_oracle_codeword.len(), final_codeword_len);
    assert!(
        final_fri_oracle_codeword
            .iter()
            .all(|&x| x == final_fri_oracle_codeword[0])
    );
    let fri_final_oracle = final_fri_oracle_codeword[0];

    // verify sumcheck
    let mut claim = aggregate_eval_claim;
    for (round_msg, &challenge) in round_msgs.iter().zip(basefold_challenges.iter()) {
        let next_claim = check_round_msg_consistency_quadratic(round_msg, claim, challenge);
        claim = next_claim;
    }
    assert_eq!(
        claim, sumcheck_final_claim,
        "final sumcheck claim inconsistent"
    );

    verify_batched_fri_queries(
        transcript,
        log_n,
        &fri_oracle_skipping_arities,
        encoding_scheme,
        num_polynomials,
        num_fri_queries,
        &unaggregated_poly_commitments,
        &lambda_powers,
        &aggregate_commitments,
        &fold_challenges,
        fri_final_oracle,
    );

    Ok((fri_final_oracle, sumcheck_final_claim, basefold_challenges))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            test_utils::{check_proof_save_load_consistency, random_eval_point, random_mle},
            utils::{eq_r_eval, inner_product, tensor_expand},
        },
        field::{
            baby_bear::BabyBearField,
            fermat::{Fp257, Fp65537},
            odd_prime_tower::OddPrimeTower16,
            trinomial_tower::{TrinomialTower8, TrinomialTower16},
        },
        iopp::{fri::DEFAULT_ORACLE_SKIP, merkle_tree::MerkleTreeKeccak},
    };
    use rand::{SeedableRng, rngs::StdRng};

    type MT = MerkleTreeKeccak;

    const NUM_FRI_QUERIES: usize = 4;
    const LOG_N: usize = 4;
    const INV_LOG_RATE: usize = 2;
    const NUM_MLES: usize = 3;

    fn batched_basefold_prove_verify<F: Field>(valid_proof: bool) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mles: Vec<Vec<F>> = (0..NUM_MLES).map(|_| random_mle(&mut rng, LOG_N)).collect();
        let eval_point = random_eval_point(&mut rng, LOG_N);
        let eval_point_tensor = tensor_expand(&eval_point);

        let encoding_scheme = RandomFoldableCode::new(LOG_N, INV_LOG_RATE, &mut rng);
        let mut transcript: ProverTranscript<F> = ProverTranscript::new();

        let mut basefold_prover = BatchedBasefold::<F, MT>::new(
            LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
        );

        BatchedPCSProver::commit(
            &mut basefold_prover,
            &mles,
            &encoding_scheme,
            &mut transcript,
        )
        .unwrap();

        // Compute individual eval_claims for each MLE
        let mut eval_claims: Vec<F> = mles
            .iter()
            .map(|mle| inner_product(&eval_point_tensor, mle))
            .collect();

        if !valid_proof {
            eval_claims[0] = eval_claims[0] + F::ONE;
        }

        BatchedPCSProver::setup_sumcheck(
            &mut basefold_prover,
            eval_claims.clone(),
            mles,
            eval_point_tensor.clone(),
        );
        BatchedPCSProver::prove(basefold_prover, &encoding_scheme, &mut transcript).unwrap();

        let mut verifier_transcript = transcript.to_verifier();

        // save/load the proof before verifying the in memory proof
        let mut loaded_transcript = check_proof_save_load_consistency(&verifier_transcript);

        // verify both the in memory and loaded proofs
        verify_helper(
            &eval_claims,
            &eval_point,
            &encoding_scheme,
            &mut verifier_transcript,
        );
        verify_helper(
            &eval_claims,
            &eval_point,
            &encoding_scheme,
            &mut loaded_transcript,
        );
    }

    fn verify_helper<F: Field>(
        eval_claims: &Vec<F>,
        eval_point: &Vec<F>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut VerifierTranscript<F>,
    ) {
        let (unaggregated_poly_commitments, aggregate_commitment, lambda_powers) =
            BatchedBasefold::<F, MT>::read_aggregate_commitment(NUM_MLES, transcript).unwrap();

        let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) =
            verify_batched_basefold_non_interactive_proof(
                &unaggregated_poly_commitments,
                aggregate_commitment,
                lambda_powers,
                eval_claims.clone(),
                LOG_N,
                INV_LOG_RATE,
                NUM_MLES,
                NUM_FRI_QUERIES,
                DEFAULT_ORACLE_SKIP,
                &encoding_scheme,
                transcript,
            )
            .unwrap();

        // fri folds high to low atm so we need to reverse the challenges
        let mut rev_basefold_challenges: Vec<F> = basefold_challenges.to_vec();
        rev_basefold_challenges.reverse();

        let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);

        check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);
    }

    #[test]
    fn test_batched_basefold_fp257_valid() {
        batched_basefold_prove_verify::<Fp257>(true);
    }
    #[test]
    fn test_batched_basefold_fp65537_valid() {
        batched_basefold_prove_verify::<Fp65537>(true);
    }
    #[test]
    fn test_batched_basefold_babybear_valid() {
        batched_basefold_prove_verify::<BabyBearField>(true);
    }
    #[test]
    fn test_batched_basefold_trinomial_tower16_fp257_valid() {
        batched_basefold_prove_verify::<TrinomialTower16<Fp257>>(true);
    }
    #[test]
    fn test_batched_basefold_trinomial_tower16_fp65537_valid() {
        batched_basefold_prove_verify::<TrinomialTower16<Fp65537>>(true);
    }
    #[test]
    fn test_batched_basefold_trinomial_tower8_fp257_valid() {
        batched_basefold_prove_verify::<TrinomialTower8<Fp257>>(true);
    }
    #[test]
    fn test_batched_basefold_trinomial_tower8_fp65537_valid() {
        batched_basefold_prove_verify::<TrinomialTower8<Fp65537>>(true);
    }
    #[test]
    fn test_batched_basefold_odd_prime_tower16_fp257_valid() {
        batched_basefold_prove_verify::<OddPrimeTower16<Fp257>>(true);
    }

    #[test]
    #[should_panic]
    fn test_batched_basefold_fp257_invalid() {
        batched_basefold_prove_verify::<Fp257>(false);
    }
    #[test]
    #[should_panic]
    fn test_batched_basefold_fp65537_invalid() {
        batched_basefold_prove_verify::<Fp65537>(false);
    }
    #[test]
    #[should_panic]
    fn test_batched_basefold_babybear_invalid() {
        batched_basefold_prove_verify::<BabyBearField>(false);
    }
    #[test]
    #[should_panic]
    fn test_batched_basefold_trinomial_tower16_fp257_invalid() {
        batched_basefold_prove_verify::<TrinomialTower16<Fp257>>(false);
    }
    #[test]
    #[should_panic]
    fn test_batched_basefold_trinomial_tower16_fp65537_invalid() {
        batched_basefold_prove_verify::<TrinomialTower16<Fp65537>>(false);
    }
    #[test]
    #[should_panic]
    fn test_batched_basefold_trinomial_tower8_fp257_invalid() {
        batched_basefold_prove_verify::<TrinomialTower8<Fp257>>(false);
    }
    #[test]
    #[should_panic]
    fn test_batched_basefold_trinomial_tower8_fp65537_invalid() {
        batched_basefold_prove_verify::<TrinomialTower8<Fp65537>>(false);
    }
    #[test]
    #[should_panic]
    fn test_batched_basefold_odd_prime_tower16_fp257_invalid() {
        batched_basefold_prove_verify::<OddPrimeTower16<Fp257>>(false);
    }
}
