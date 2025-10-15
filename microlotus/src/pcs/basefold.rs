use crate::{
    field::field::Field,
    fri::{FRIProver, FRI, verify_fri_queries},
    random_foldable_code::RandomFoldableCode,
    sumcheck::sumcheck::{FoldDirection, SumcheckProver, check_round_msg_consistency_quadratic},
    sumcheck::mlecheck::MleCheckProver,
    transcript::{ProverTranscript, VerifierTranscript},
    utils::Error,
    merkle_tree::{MerkleTree, KeccakDigest},
    pcs::pcs::PCSProver,
    profile
};

pub trait BasefoldProver<F: Field> {
    fn execute(&mut self) -> Result<Vec<F>, Error>;
    fn fold(&mut self, challenge: F, transcript: &mut ProverTranscript<F>) -> Result<(), Error>;
    fn finalize(self, transcript: &mut ProverTranscript<F>) -> Result<(Vec<F>, Vec<F>), Error>;
    fn prove_non_interactive(&mut self, transcript: &mut ProverTranscript<F>) -> Result<(), Error>;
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
pub struct Basefold<'a, F: Field, MT: MerkleTree> {
    log_n: usize,
    num_fri_queries: usize,
    eval_claim: Option<F>,
    fri: FRI<'a, F, MT>,
    sumcheck: Option<MleCheckProver<F>>,
}

impl<'a, F: Field, MT: MerkleTree> Basefold<'a, F, MT> {
    // // In some protocols, we may require that a commitment is made first, and the eval claim for 
    // // that mle is made known later on as a result/output of some other protocol.
    // pub fn commit(
    //     log_n: usize,
    //     inv_log_rate: usize,
    //     mle: &Vec<F>,
    //     encoding_scheme: &'a RandomFoldableCode<F>,
    //     transcript: &mut ProverTranscript<F>,
    //     num_fri_queries: usize,
    // ) -> Self {
    //     profile!("Basefold::new_with_unknown_eval_claim");
        
    //     // Make commitment to mle w/ expectation that the eval claim will be known later
    //     let mut fri = FRI::new(log_n, inv_log_rate, &encoding_scheme);
    //     fri.commit(&mle, transcript).unwrap();

    //     Self { log_n, num_fri_queries, eval_claim: None, fri, sumcheck: None }
    // }

    // // Method to set the eval claim and initialize sumcheck after the fact
    // pub fn set_eval_claim(&mut self, eval_claim: F, mle: Vec<F>, transparent_mle: Vec<F>) {
    //     profile!("Basefold::set_eval_claim");

    //     assert!(self.eval_claim.is_none(), "eval claim already set");
    //     assert!(self.sumcheck.is_none(), "sumcheck already initialized");
        
    //     self.eval_claim = Some(eval_claim);
    //     self.sumcheck = Some(MleCheckProver::new(mle, transparent_mle, eval_claim, FoldDirection::HighToLow));
    // }
}

impl<'a, F: Field, MT: MerkleTree>PCSProver<'a, F> for Basefold<'a, F, MT> {
    // In some protocols, we may require that a commitment is made first, and the eval claim for 
    // that mle is made known later on as a result/output of some other protocol.
    fn commit(
        mle: &Vec<F>,
        log_n: usize,
        inv_log_rate: usize,
        encoding_scheme: &'a RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
        num_fri_queries: usize,
    ) -> Self {
        profile!("Basefold::new_with_unknown_eval_claim");
        
        // Make commitment to mle w/ expectation that the eval claim will be known later
        let mut fri = FRI::new(log_n, inv_log_rate, &encoding_scheme);
        fri.commit(&mle, transcript).unwrap();

        Self { log_n, num_fri_queries, eval_claim: None, fri, sumcheck: None }
    }

    // Method to set the eval claim and initialize sumcheck after the fact
    fn set_eval_claim(&mut self, eval_claim: F, mle: Vec<F>, transparent_mle: Vec<F>) {
        profile!("Basefold::set_eval_claim");

        assert!(self.eval_claim.is_none(), "eval claim already set");
        assert!(self.sumcheck.is_none(), "sumcheck already initialized");
        
        self.eval_claim = Some(eval_claim);
        self.sumcheck = Some(MleCheckProver::new(mle, transparent_mle, eval_claim, FoldDirection::HighToLow));
    }
}

impl<'a, F: Field, MT: MerkleTree> BasefoldProver<F> for Basefold<'a, F, MT> {

    fn execute(&mut self) -> Result<Vec<F>, Error> {
        profile!("Basefold::execute");
        Ok(self.sumcheck.as_mut().unwrap().execute()?)
    }

    fn fold(&mut self, challenge: F, transcript: &mut ProverTranscript<F>) -> Result<(), Error> {
        profile!("Basefold::fold");
        self.sumcheck.as_mut().unwrap().fold(challenge)?;
        self.fri.fold(challenge, transcript)?;
        Ok(())
    }

    fn finalize(self, transcript: &mut ProverTranscript<F>) -> Result<(Vec<F>, Vec<F>), Error> {
        profile!("Basefold::finalize");
        let fri_final_oracle = self.fri.finalize(transcript)?;
        let sumcheck_final_claim = self.sumcheck.unwrap().finalize()?;
        Ok((vec![fri_final_oracle], sumcheck_final_claim))
    }

    fn prove_non_interactive(&mut self, transcript: &mut ProverTranscript<F>) -> Result<(), Error> {
        profile!("Basefold::prove_non_interactive");
        
        let mut claim = self.eval_claim.unwrap();
        for _ in 0..self.log_n {
            let round_msg = self.execute().unwrap();

            transcript.write_field_vec(&round_msg);

            let challenge = transcript.sample_field_vector(1)[0];

            let next_claim = check_round_msg_consistency_quadratic(&round_msg, claim, challenge);

            self.fold(challenge, transcript).unwrap();

            claim = next_claim;
        }

        let fri_final_oracle = self.fri.round_codewords.last().expect("codeword not found")[0];

        // write the final fri oracle and sumcheck clm
        transcript.write_field_elm(claim);
        transcript.write_field_elm(fri_final_oracle);

        // prove FRI queries
        self.fri.prove_queries(self.num_fri_queries, transcript).unwrap();

        Ok(())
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

/// NOTE: The final consistency check is NOT performed in this function.
/// It is expected that the caller performs this check after calling this
/// function.
pub fn verify_basefold_non_interactive_proof<F: Field>(
    eval_claim: F,
    log_n: usize,
    num_fri_queries: usize,
    encoding_scheme: &RandomFoldableCode<F>,
    transcript: &mut VerifierTranscript<F>,
) -> (F, F, Vec<F>) {
    // read initial fri commitment from transcript
    let initial_fri_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());

    // read round commits/msgs/challenges from transcript
    let (mut basefold_challenges, mut round_msgs, mut fri_commits) = (vec![], vec![], vec![initial_fri_commit]);
    for _ in 0..log_n {
        round_msgs.push(transcript.read_field_vec());
        basefold_challenges.push(transcript.sample_field_vector(1)[0]);
        fri_commits.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
    }

    // read final sumcheck claim and fri oracle from transcript
    let sumcheck_final_claim = transcript.read_field_elm();
    let fri_final_oracle = transcript.read_field_elm();

    verify_fri_queries(transcript, &fri_commits, &basefold_challenges, num_fri_queries, log_n, &encoding_scheme);

    // verify basefold main loop from each round msg and challenge read
    let mut claim = eval_claim;
    for (round_msg, &challenge) in round_msgs.iter().zip(basefold_challenges.iter()) {
        let next_claim = check_round_msg_consistency_quadratic(round_msg, claim, challenge);
        claim = next_claim;
    }

    assert_eq!(claim, sumcheck_final_claim, "final sumcheck claim inconsistent");

    (fri_final_oracle, sumcheck_final_claim, basefold_challenges)
}


/// Sometimes we may want to commit up front to a multlilienar, then verify the 
/// evaluation claim once it is avaialble, this function is the same as 
/// verify_basefold_non_interactive_proof except that it is passed the commitment
/// rather than reading it from the transcript.
pub fn verify_basefold_non_interactive_proof_commitments_already_read<F: Field>(
    eval_claim: F,
    log_n: usize,
    num_fri_queries: usize,
    encoding_scheme: &RandomFoldableCode<F>,
    transcript: &mut VerifierTranscript<F>,
    keccak_digest: KeccakDigest,
) -> (F, F, Vec<F>) {
    // read initial fri commitment from transcript
    let initial_fri_commit = keccak_digest;

    // read round commits/msgs/challenges from transcript
    let (mut basefold_challenges, mut round_msgs, mut fri_commits) = (vec![], vec![], vec![initial_fri_commit]);
    for _ in 0..log_n {
        round_msgs.push(transcript.read_field_vec());
        basefold_challenges.push(transcript.sample_field_vector(1)[0]);
        fri_commits.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
    }

    // read final sumcheck claim and fri oracle from transcript
    let sumcheck_final_claim = transcript.read_field_elm();
    let fri_final_oracle = transcript.read_field_elm();

    verify_fri_queries(transcript, &fri_commits, &basefold_challenges, num_fri_queries, log_n, &encoding_scheme);

    // verify basefold main loop from each round msg and challenge read
    let mut claim = eval_claim;
    for (round_msg, &challenge) in round_msgs.iter().zip(basefold_challenges.iter()) {
        let next_claim = check_round_msg_consistency_quadratic(round_msg, claim, challenge);
        claim = next_claim;
    }

    assert_eq!(claim, sumcheck_final_claim, "final sumcheck claim inconsistent");

    (fri_final_oracle, sumcheck_final_claim, basefold_challenges)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::baby_bear::BabyBearField,
        utils::{inner_product, random_mle, tensor_expand, eq_r_eval},
        merkle_tree::MerkleTreeKeccak,
    };
    use rand::{rngs::StdRng, SeedableRng};

    type F = BabyBearField;
    type MT = MerkleTreeKeccak;

    const NUM_FRI_QUERIES: usize = 4;

    // #[test]
    // fn test_basefold_non_interactive_valid_proof() {
    //     let mut rng = StdRng::seed_from_u64(0);

    //     let log_n = 4;
    //     let inv_log_rate = 2;

    //     let mle = random_mle(&mut rng, log_n);
    //     let eval_point = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
    //     let eval_point_tensor = tensor_expand(&eval_point);

    //     // compute mle evaluation at eval_point
    //     let eval_claim = inner_product(&eval_point_tensor, &mle);

    //     let encoding_scheme = RandomFoldableCode::new(log_n, inv_log_rate, &mut rng);
    //     let seed = 0;
    //     let mut transcript: ProverTranscript<F> = ProverTranscript::new(seed);

    //     let mut basefold_prover = Basefold::<'_, F, MT>::new(
    //         log_n,
    //         inv_log_rate,
    //         mle,
    //         eval_point_tensor.clone(),
    //         eval_claim,
    //         &encoding_scheme,
    //         &mut transcript,
    //         NUM_FRI_QUERIES,
    //     );
        
    //     basefold_prover
    //         .prove_non_interactive(&mut transcript)
    //         .unwrap();

    //     let mut verifier_transcript = transcript.to_verifier();

    //     let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) = verify_basefold_non_interactive_proof(
    //         eval_claim,
    //         log_n,
    //         NUM_FRI_QUERIES,
    //         &encoding_scheme,
    //         &mut verifier_transcript,
    //     );

    //     // fri folds high to low atm so we need to reverse the challenges
    //     let mut rev_basefold_challenges: Vec<F> = basefold_challenges.to_vec();
    //     rev_basefold_challenges.reverse();

    //     let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);

    //     check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);
    // }

    // #[test]
    // #[should_panic]
    // fn test_basefold_non_interactive_invalid_proof() {
    //     let mut rng = StdRng::seed_from_u64(0);

    //     let log_n = 6;
    //     let inv_log_rate = 2;

    //     let mle = random_mle(&mut rng, log_n);
    //     let eval_point = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
    //     let eval_point_tensor = tensor_expand(&eval_point);

    //     // compute mle evaluation at eval_point
    //     let eval_claim = inner_product(&eval_point_tensor, &mle) + F::ONE;

    //     let encoding_scheme = RandomFoldableCode::new(log_n, inv_log_rate, &mut rng);

    //     let seed = 0;
    //     let mut transcript: ProverTranscript<F> = ProverTranscript::new(seed);

    //     let mut basefold_prover = Basefold::<'_, F, MerkleTreeKeccak>::new(
    //         log_n,
    //         inv_log_rate,
    //         mle,
    //         eval_point_tensor.clone(),
    //         eval_claim,
    //         &encoding_scheme,
    //         &mut transcript,
    //         NUM_FRI_QUERIES,
    //     );

    //     basefold_prover
    //         .prove_non_interactive(&mut transcript)
    //         .unwrap();

    //     let mut verifier_transcript = transcript.to_verifier();

    //     let (
    //         fri_final_oracle, 
    //         sumcheck_final_claim, 
    //         basefold_challenges
    //     ) = verify_basefold_non_interactive_proof(
    //         eval_claim,
    //         log_n,
    //         NUM_FRI_QUERIES,
    //         &encoding_scheme,
    //         &mut verifier_transcript,
    //     );

    //     // fri folds high to low atm so we need to reverse the challenges
    //     let mut rev_basefold_challenges: Vec<F> = basefold_challenges.to_vec();
    //     rev_basefold_challenges.reverse();

    //     let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);

    //     check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);
    // }

    #[test]
    fn test_basefold_non_interactive_valid_proof() {
        let mut rng = StdRng::seed_from_u64(0);

        let log_n = 4;
        let inv_log_rate = 2;

        let mle = random_mle(&mut rng, log_n);
        let eval_point = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eval_point_tensor = tensor_expand(&eval_point);

        // compute mle evaluation at eval_point
        let eval_claim = inner_product(&eval_point_tensor, &mle);

        let encoding_scheme = RandomFoldableCode::new(log_n, inv_log_rate, &mut rng);
        let mut transcript: ProverTranscript<F> = ProverTranscript::new(0u64);

        let mut basefold_prover = Basefold::<'_, F, MT>::commit(
            &mle,
            log_n,
            inv_log_rate,
            &encoding_scheme,
            &mut transcript,
            NUM_FRI_QUERIES,
        );
        
        basefold_prover.set_eval_claim(eval_claim, mle, eval_point_tensor.clone());

        basefold_prover
            .prove_non_interactive(&mut transcript)
            .unwrap();

        let mut verifier_transcript = transcript.to_verifier();

        let keccak_digest = KeccakDigest(verifier_transcript.read_bytes().try_into().unwrap());

        let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) = verify_basefold_non_interactive_proof_commitments_already_read(
            eval_claim,
            log_n,
            NUM_FRI_QUERIES,
            &encoding_scheme,
            &mut verifier_transcript,
            keccak_digest,
        );

        // fri folds high to low atm so we need to reverse the challenges
        let mut rev_basefold_challenges: Vec<F> = basefold_challenges.to_vec();
        rev_basefold_challenges.reverse();

        let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);

        check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);
    }

    #[test]
    #[should_panic]
    fn test_basefold_non_interactive_invalid_proof() {
        let mut rng = StdRng::seed_from_u64(0);

        let log_n = 6;
        let inv_log_rate = 2;

        let mle = random_mle(&mut rng, log_n);
        let eval_point = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eval_point_tensor = tensor_expand(&eval_point);

        // compute mle evaluation at eval_point
        let eval_claim = inner_product(&eval_point_tensor, &mle) + F::ONE;

        let encoding_scheme = RandomFoldableCode::new(log_n, inv_log_rate, &mut rng);

        let mut transcript: ProverTranscript<F> = ProverTranscript::new(0u64);

        let mut basefold_prover = Basefold::<'_, F, MT>::commit(
            &mle,
            log_n,
            inv_log_rate,
            &encoding_scheme,
            &mut transcript,
            NUM_FRI_QUERIES,
        );
        
        basefold_prover.set_eval_claim(eval_claim, mle, eval_point_tensor.clone());
        basefold_prover
            .prove_non_interactive(&mut transcript)
            .unwrap();

        let mut verifier_transcript = transcript.to_verifier();

        // read the fri commitment from the transcript first
        let keccak_digest = KeccakDigest(verifier_transcript.read_bytes().try_into().unwrap());

        // then verify
        let (
            fri_final_oracle, 
            sumcheck_final_claim, 
            basefold_challenges
        ) = verify_basefold_non_interactive_proof_commitments_already_read(
            eval_claim,
            log_n,
            NUM_FRI_QUERIES,
            &encoding_scheme,
            &mut verifier_transcript,
            keccak_digest,
        );

        // fri folds high to low atm so we need to reverse the challenges
        let mut rev_basefold_challenges: Vec<F> = basefold_challenges.to_vec();
        rev_basefold_challenges.reverse();

        let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);

        check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);
    }
}
