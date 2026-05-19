use crate::{
    core::{
        transcript::{ProverTranscript, VerifierTranscript},
        utils::Error,
    },
    field::field::Field,
    iopp::{
        fri::{FRI, FRIProver, oracle_skip_by_target_increment, verify_fri_queries},
        merkle_tree::{KeccakDigest, MerkleTree},
        rfc_prebuilt_table::RandomFoldableCode,
    },
    pcs::pcs::PCSProver,
    profile,
    sumcheck::bivariate_mlecheck::BivariateMLECheckProver,
    sumcheck::sumcheck::{FoldDirection, SumcheckProver, check_round_msg_consistency_quadratic},
};

pub trait BasefoldProver<F: Field> {
    fn execute(&mut self) -> Result<Vec<F>, Error>;

    fn fold(
        &mut self,
        challenge: F,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;

    fn finalize(self, transcript: &mut ProverTranscript<F>) -> Result<(Vec<F>, Vec<F>), Error>;
}

/// Basefold is a field agnostic pcs protocol that runs Sumcheck and FRI in tandem on
/// shared random challenges. First, a FRI commitment is made to an encoded multilinear
/// extension. FRI is run on the codeword. Sumcheck is run on the non-encoded mle and
/// the equality indicator partially specialized at an evaluation point. This sumcheck
/// composition is chosen to represent the evaluation claim as a sum that can be reduced
/// to an evaluation at a random point. This final evaluation is handled by FRI. After
/// completing all rounds in both protocols, the verifier relates the FRI and Sumcheck
/// proofs via the relation:
///     fri_final * eq_r(r) == final_sumcheck_claim
#[derive(Clone, Debug)]
pub struct Basefold<F: Field, MT: MerkleTree> {
    log_n: usize,
    inv_log_rate: usize,
    num_fri_queries: usize,
    target_oracle_skip_arity: usize,
    eval_claim: Option<F>,
    fri: Option<FRI<F, MT>>,
    sumcheck: Option<BivariateMLECheckProver<F>>,
}

impl<F: Field, MT: MerkleTree> Basefold<F, MT> {
    pub fn new(
        log_n: usize,
        inv_log_rate: usize,
        num_fri_queries: usize,
        target_oracle_skip_arity: usize,
    ) -> Self {
        Self {
            log_n,
            inv_log_rate,
            num_fri_queries,
            target_oracle_skip_arity,
            eval_claim: None,
            fri: None,
            sumcheck: None,
        }
    }
}

impl<F: Field, MT: MerkleTree> PCSProver<F, MT> for Basefold<F, MT> {
    // In some protocols, we may require that a commitment is made first, and the eval claim for
    // that mle is made known later on as a result/output of some other protocol.
    fn commit(
        &mut self,
        mle: &Vec<F>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error> {
        profile!("Basefold::new_with_unknown_eval_claim");

        // Make commitment to mle w/ expectation that the eval claim will be known later
        let mut fri = FRI::new(self.log_n, self.inv_log_rate, self.target_oracle_skip_arity);
        fri.commit(&mle, encoding_scheme, transcript).unwrap();

        self.fri = Some(fri);

        Ok(())
    }

    #[inline(always)]
    fn accept_commitment(
        &mut self,
        commitment: (Vec<u8>, Vec<F>, MT),
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error> {
        self.fri
            .as_mut()
            .unwrap()
            .accept_commitment(commitment, transcript)?;
        Ok(())
    }

    // Method to set the eval claim and initialize sumcheck after the fact
    fn setup_sumcheck(&mut self, eval_claim: F, mle: Vec<F>, transparent_mle: Vec<F>) {
        profile!("Basefold::set_eval_claim");

        assert!(self.eval_claim.is_none(), "eval claim already set");
        assert!(self.sumcheck.is_none(), "sumcheck already initialized");

        self.eval_claim = Some(eval_claim);
        self.sumcheck = Some(BivariateMLECheckProver::new(
            mle,
            transparent_mle,
            eval_claim,
            FoldDirection::HighToLow,
        ));
    }

    // not implemented for basefold
    fn set_mle(&mut self, _mle: Vec<F>) {
        unimplemented!();
    }
    fn set_eval_claim(&mut self, _eval_claim: F) {
        unimplemented!();
    }
    fn set_eval_point(&mut self, _eval_point: Vec<F>) {
        unimplemented!();
    }

    fn prove(
        mut self,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error> {
        profile!("Basefold::prove");

        let mut claim = self.eval_claim.unwrap();
        for _ in 0..self.log_n {
            let round_msg = self.execute().unwrap();

            transcript.write_field_vec(&round_msg);

            let challenge = transcript.sample_field_elm();

            claim = check_round_msg_consistency_quadratic(&round_msg, claim, challenge);

            self.fold(challenge, encoding_scheme, transcript).unwrap();
        }

        let fri_final_oracle = self
            .fri
            .as_ref()
            .unwrap()
            .round_codewords
            .last()
            .expect("codeword not found");

        // write the final fri oracle and sumcheck clm
        transcript.write_field_elm(claim);
        transcript.write_field_vec(fri_final_oracle);

        // prove FRI queries
        self.fri
            .as_mut()
            .unwrap()
            .prove_queries(self.num_fri_queries, encoding_scheme, transcript)
            .unwrap();

        Ok(())
    }
}

impl<F: Field, MT: MerkleTree> BasefoldProver<F> for Basefold<F, MT> {
    fn execute(&mut self) -> Result<Vec<F>, Error> {
        profile!("Basefold::execute");
        Ok(self.sumcheck.as_mut().unwrap().execute()?)
    }

    fn fold(
        &mut self,
        challenge: F,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error> {
        profile!("Basefold::fold");
        self.sumcheck.as_mut().unwrap().fold(challenge)?;
        self.fri
            .as_mut()
            .unwrap()
            .fold(challenge, encoding_scheme, transcript)?;
        Ok(())
    }

    fn finalize(self, transcript: &mut ProverTranscript<F>) -> Result<(Vec<F>, Vec<F>), Error> {
        profile!("Basefold::finalize");
        let fri_final_oracle = self.fri.as_ref().unwrap().finalize(transcript)?;
        let sumcheck_final_claim = self.sumcheck.unwrap().finalize()?;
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

/// Sometimes we may want to commit up front to a multlilienar, then verify the
/// evaluation claim once it is avaialble, this function is the same as
/// verify_basefold_non_interactive_proof except that it is passed the commitment
/// rather than reading it from the transcript.
pub fn verify_basefold_non_interactive_proof<F: Field>(
    eval_claim: F,
    log_n: usize,
    num_fri_queries: usize,
    target_oracle_skip_arity: usize,
    encoding_scheme: &RandomFoldableCode<F>,
    transcript: &mut VerifierTranscript<F>,
    initial_fri_commitment: KeccakDigest,
) -> (F, F, Vec<F>) {
    let fri_oracle_skipping_arities =
        oracle_skip_by_target_increment(log_n, target_oracle_skip_arity).unwrap();

    // read round commits/msgs/challenges from transcript
    let (mut basefold_challenges, mut round_msgs, mut fri_commits) =
        (vec![], vec![], vec![initial_fri_commitment]);

    // Verify that oracle_skipping_arities sums to log_n
    let total_folds: usize = fri_oracle_skipping_arities.iter().sum();
    debug_assert_eq!(total_folds, log_n);

    // Track which commit round we're in to know when to read commitments
    let mut commit_round_idx = 0;
    let mut folds_in_current_round = 0;

    for _ in 0..log_n {
        round_msgs.push(transcript.read_field_vec());
        basefold_challenges.push(transcript.sample_field_elm());

        // FRI fold happens here
        folds_in_current_round += 1;

        // Check if this round makes a commit
        if commit_round_idx < fri_oracle_skipping_arities.len() {
            let arity = fri_oracle_skipping_arities[commit_round_idx];
            if folds_in_current_round == arity {
                // This fold completed a commit round, read the commitment
                fri_commits.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
                commit_round_idx += 1;
                folds_in_current_round = 0;
            }
        }
    }

    // Verify we read all expected commitments
    debug_assert_eq!(fri_commits.len(), 1 + fri_oracle_skipping_arities.len());

    // read final sumcheck claim and fri oracle from transcript
    let sumcheck_final_claim = transcript.read_field_elm();
    let fri_final_oracle = transcript.read_field_vec();

    // ensure final oracle is a codeword
    assert_eq!(fri_final_oracle.len(), 1 << encoding_scheme.log_rate);
    assert!(fri_final_oracle.iter().all(|&x| x == fri_final_oracle[0]));
    let fri_final_oracle = fri_final_oracle[0];

    verify_fri_queries(
        transcript,
        &fri_commits,
        &basefold_challenges,
        num_fri_queries,
        log_n,
        &fri_oracle_skipping_arities,
        &encoding_scheme,
    );

    // verify basefold main loop from each round msg and challenge read
    let mut claim = eval_claim;
    for (round_msg, &challenge) in round_msgs.iter().zip(basefold_challenges.iter()) {
        let next_claim = check_round_msg_consistency_quadratic(round_msg, claim, challenge);
        claim = next_claim;
    }

    assert_eq!(
        claim, sumcheck_final_claim,
        "final sumcheck claim inconsistent"
    );

    (fri_final_oracle, sumcheck_final_claim, basefold_challenges)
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

    fn basefold_prove_verify<F: Field>(valid_proof: bool) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mle = random_mle(&mut rng, LOG_N);
        let eval_point = random_eval_point(&mut rng, LOG_N);
        let eval_point_tensor = tensor_expand(&eval_point);

        // compute mle evaluation at eval_point
        let eval_claim = match valid_proof {
            true => inner_product(&eval_point_tensor, &mle),
            false => inner_product(&eval_point_tensor, &mle) + F::ONE,
        };

        let encoding_scheme = RandomFoldableCode::new(LOG_N, INV_LOG_RATE, &mut rng);
        let mut transcript: ProverTranscript<F> = ProverTranscript::new();

        let mut basefold_prover =
            Basefold::<F, MT>::new(LOG_N, INV_LOG_RATE, NUM_FRI_QUERIES, DEFAULT_ORACLE_SKIP);

        basefold_prover
            .commit(&mle, &encoding_scheme, &mut transcript)
            .unwrap();
        basefold_prover.setup_sumcheck(eval_claim, mle, eval_point_tensor.clone());
        basefold_prover
            .prove(&encoding_scheme, &mut transcript)
            .unwrap();

        let mut verifier_transcript = transcript.to_verifier();

        // save/load the proof before verifying the in memory proof
        let mut loaded_transcript = check_proof_save_load_consistency(&verifier_transcript);

        // verify both the in memory and loaded proofs
        verify_helper(
            eval_claim,
            &eval_point,
            &encoding_scheme,
            &mut verifier_transcript,
        );
        verify_helper(
            eval_claim,
            &eval_point,
            &encoding_scheme,
            &mut loaded_transcript,
        );
    }

    fn verify_helper<F: Field>(
        eval_claim: F,
        eval_point: &Vec<F>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut VerifierTranscript<F>,
    ) {
        let commitment = KeccakDigest(transcript.read_bytes().try_into().unwrap());

        let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) =
            verify_basefold_non_interactive_proof(
                eval_claim,
                LOG_N,
                NUM_FRI_QUERIES,
                DEFAULT_ORACLE_SKIP,
                &encoding_scheme,
                transcript,
                commitment,
            );

        // fri folds high to low atm so we need to reverse the challenges
        let mut rev_basefold_challenges: Vec<F> = basefold_challenges.to_vec();
        rev_basefold_challenges.reverse();

        let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);

        check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);
    }

    #[test]
    fn test_basefold_baby_bear_valid() {
        basefold_prove_verify::<BabyBearField>(true);
    }
    #[test]
    fn test_basefold_fp257_valid() {
        basefold_prove_verify::<Fp257>(true);
    }
    #[test]
    fn test_basefold_fp65537_valid() {
        basefold_prove_verify::<Fp65537>(true);
    }
    #[test]
    fn test_basefold_trionomial_tower16_fp257_valid() {
        basefold_prove_verify::<TrinomialTower16<Fp257>>(true);
    }
    #[test]
    fn test_basefold_trionomial_tower16_fp65537_valid() {
        basefold_prove_verify::<TrinomialTower16<Fp65537>>(true);
    }
    #[test]
    fn test_basefold_trionomial_tower8_fp257_valid() {
        basefold_prove_verify::<TrinomialTower8<Fp257>>(true);
    }
    #[test]
    fn test_basefold_trionomial_tower8_fp65537_valid() {
        basefold_prove_verify::<TrinomialTower8<Fp65537>>(true);
    }
    #[test]
    fn test_basefold_odd_prime_tower16_fp257_valid() {
        basefold_prove_verify::<OddPrimeTower16<Fp257>>(true);
    }
    #[test]
    #[should_panic]
    fn test_basefold_baby_bear_invalid() {
        basefold_prove_verify::<BabyBearField>(false);
    }
    #[test]
    #[should_panic]
    fn test_basefold_fp257_invalid() {
        basefold_prove_verify::<Fp257>(false);
    }
    #[test]
    #[should_panic]
    fn test_basefold_fp65537_invalid() {
        basefold_prove_verify::<Fp65537>(false);
    }
    #[test]
    #[should_panic]
    fn test_basefold_trinomial_tower16_fp257_invalid() {
        basefold_prove_verify::<TrinomialTower16<Fp257>>(false);
    }
    #[test]
    #[should_panic]
    fn test_basefold_trinomial_tower16_fp65537_invalid() {
        basefold_prove_verify::<TrinomialTower16<Fp65537>>(false);
    }
    #[test]
    #[should_panic]
    fn test_basefold_trinomial_tower8_fp257_invalid() {
        basefold_prove_verify::<TrinomialTower8<Fp257>>(false);
    }
    #[test]
    #[should_panic]
    fn test_basefold_trinomial_tower8_fp65537_invalid() {
        basefold_prove_verify::<TrinomialTower8<Fp65537>>(false);
    }
    #[test]
    #[should_panic]
    fn test_basefold_odd_prime_tower16_fp257_invalid() {
        basefold_prove_verify::<OddPrimeTower16<Fp257>>(false);
    }
}
