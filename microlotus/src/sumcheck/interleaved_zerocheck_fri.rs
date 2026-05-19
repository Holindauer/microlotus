use crate::{
    core::{
        transcript::{ProverTranscript, VerifierTranscript},
        utils::{Error, eq_r_eval, tensor_expand},
    },
    field::{extension_field::ExtensionField, field::Field},
    iopp::{
        fri::{FRI, FRIProver, oracle_skip_by_target_increment, verify_fri_queries},
        merkle_tree::{KeccakDigest, MerkleTree},
        rfc_prebuilt_table::RandomFoldableCode,
    },
    pcs::basefold::BasefoldProver,
    profile,
    sumcheck::{
        sumcheck::{FoldDirection, SumcheckProver, check_round_msg_consistency_quadratic},
        zerocheck::ZerocheckProver,
    },
};

/// Interleaved Zerocheck/FRI Prover
/// Zerocheck composition: C(x) = (a(x) * b(x) - c(x)) * eq_r(x)
#[derive(Clone, Debug)]
pub struct InterleavedZerocheckFRIProver<F, K, MT>
where
    F: Field,
    K: ExtensionField<F>,
    MT: MerkleTree,
{
    pub fold_direction: FoldDirection,
    pub zerocheck_prover: ZerocheckProver<F, K>,
    pub fri_a: FRI<K, MT>,
    pub fri_b: FRI<K, MT>,
    pub fri_c: FRI<K, MT>,
    num_fri_queries: usize,
    log_n: usize,
}

impl<F, K, MT> InterleavedZerocheckFRIProver<F, K, MT>
where
    F: Field,
    K: ExtensionField<F>,
    MT: MerkleTree,
{
    pub fn new(
        a: Vec<K>,
        b: Vec<K>,
        c: Vec<K>,
        fold_direction: FoldDirection,
        num_fri_queries: usize,
        target_oracle_skip_arity: usize,
        inv_log_rate: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
    ) -> Self {
        profile!("InterleavedZerocheckFRIProver::new");
        assert_eq!(a.len(), b.len());
        assert_eq!(a.len(), c.len());

        let log_n = a.len().ilog2() as usize;

        // write zerocheck challenges to transcript
        let zerocheck_challenges = transcript.sample_field_vector(log_n);
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenges);

        // FRI commitment on each mle in the composition
        let mut fri_a = FRI::new(log_n, inv_log_rate, target_oracle_skip_arity);
        let mut fri_b = FRI::new(log_n, inv_log_rate, target_oracle_skip_arity);
        let mut fri_c = FRI::new(log_n, inv_log_rate, target_oracle_skip_arity);

        fri_a.commit(&a, &encoding_scheme, transcript).unwrap();
        fri_b.commit(&b, &encoding_scheme, transcript).unwrap();
        fri_c.commit(&c, &encoding_scheme, transcript).unwrap();

        let zerocheck_prover =
            ZerocheckProver::new(a, b, c, eq_zerocheck_challenge, fold_direction, K::ZERO);

        Self {
            fold_direction,
            zerocheck_prover,
            fri_a,
            fri_b,
            fri_c,
            log_n,
            num_fri_queries,
        }
    }

    pub fn sum_composition(a: &[F], b: &[F], c: &[F]) -> F {
        profile!("MleCheckProver::sum_composition");
        (0..a.len()).fold(F::ZERO, |sum, i| sum + (a[i] * b[i]) - c[i])
    }

    pub fn sum_zerocheck_composition(a: &[K], b: &[K], c: &[K], eq_zerocheck_challenge: &[K]) -> K {
        profile!("MleCheckProver::sum_composition");

        (0..a.len()).fold(K::ZERO, |sum, i| {
            sum + ((a[i] * b[i]) - c[i]) * eq_zerocheck_challenge[i]
        })
    }

    pub fn prove(
        &mut self,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        profile!("InterleavedZerocheckFRIProver::prove");

        let mut claim = K::ZERO;
        for _ in 0..self.log_n {
            let round_msg = self.execute().unwrap();

            transcript.write_field_vec(&round_msg);

            let challenge = transcript.sample_field_elm();

            let next_claim = check_round_msg_consistency_quadratic(&round_msg, claim, challenge);

            self.fold(challenge, &encoding_scheme, transcript).unwrap();

            claim = next_claim;
        }

        // get the final fri oracle for each mle in the composition
        let fri_a_final_oracle = self
            .fri_a
            .round_codewords
            .last()
            .expect("codeword not found")[0];
        let fri_b_final_oracle = self
            .fri_b
            .round_codewords
            .last()
            .expect("codeword not found")[0];
        let fri_c_final_oracle = self
            .fri_c
            .round_codewords
            .last()
            .expect("codeword not found")[0];

        // write the final fri oracle and sumcheck clm
        transcript.write_field_elm(fri_a_final_oracle);
        transcript.write_field_elm(fri_b_final_oracle);
        transcript.write_field_elm(fri_c_final_oracle);

        // prove FRI queries for each mle in the composition
        self.fri_a
            .prove_queries(self.num_fri_queries, &encoding_scheme, transcript)
            .unwrap();
        self.fri_b
            .prove_queries(self.num_fri_queries, &encoding_scheme, transcript)
            .unwrap();
        self.fri_c
            .prove_queries(self.num_fri_queries, &encoding_scheme, transcript)
            .unwrap();

        Ok(())
    }
}

impl<F, K, MT> BasefoldProver<K> for InterleavedZerocheckFRIProver<F, K, MT>
where
    F: Field,
    K: ExtensionField<F>,
    MT: MerkleTree,
{
    fn execute(&mut self) -> Result<Vec<K>, Error> {
        Ok(self.zerocheck_prover.execute()?)
    }

    fn fold(
        &mut self,
        challenge: K,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        self.zerocheck_prover.fold(challenge)?;
        self.fri_a.fold(challenge, &encoding_scheme, transcript)?;
        self.fri_b.fold(challenge, &encoding_scheme, transcript)?;
        self.fri_c.fold(challenge, &encoding_scheme, transcript)?;
        Ok(())
    }

    fn finalize(self, transcript: &mut ProverTranscript<K>) -> Result<(Vec<K>, Vec<K>), Error> {
        // finalize zerocheck sumcheck
        let zerocheck_final_claim = self.zerocheck_prover.finalize()?;

        // finalize each FRI instance
        let fri_a_final_oracle = self.fri_a.finalize(transcript)?;
        let fri_b_final_oracle = self.fri_b.finalize(transcript)?;
        let fri_c_final_oracle = self.fri_c.finalize(transcript)?;

        Ok((
            vec![fri_a_final_oracle, fri_b_final_oracle, fri_c_final_oracle],
            zerocheck_final_claim,
        ))
    }
}

/// NOTE: The final consistency check is NOT performed in this function.
/// It is expected that the caller performs this check after calling this
/// function.
pub fn verify_interleaved_zerocheck_fri_non_interactive_proof<F: Field, K: ExtensionField<F>>(
    transcript: &mut VerifierTranscript<K>,
    encoding_scheme: RandomFoldableCode<K>,
    num_fri_queries: usize,
    target_oracle_skip_arity: usize,
    log_n: usize,
) {
    let fri_oracle_skipping_arities =
        oracle_skip_by_target_increment(log_n, target_oracle_skip_arity).unwrap();

    // Verify that fri_oracle_skipping_arities sums to log_n
    let total_folds: usize = fri_oracle_skipping_arities.iter().sum();
    debug_assert_eq!(
        total_folds, log_n,
        "fri_oracle_skipping_arities must sum to log_n"
    );

    // sample zerocheck challenges from transcript
    let zerocheck_challenges = transcript.sample_field_vector(log_n);

    // read initial fri commitments from transcript
    let initial_fri_a_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());
    let initial_fri_b_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());
    let initial_fri_c_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());

    // read round commits/msgs/challenges from transcript
    // Note: FRI commitments are written only on commit rounds, not after every fold
    // We need to read them interleaved with challenges based on fri_oracle_skipping_arities
    let mut basefold_challenges = vec![];
    let mut round_msgs = vec![];
    let mut fri_a_commits = vec![initial_fri_a_commit];
    let mut fri_b_commits = vec![initial_fri_b_commit];
    let mut fri_c_commits = vec![initial_fri_c_commit];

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
                // This fold completed a commit round, read the commitments for all three FRI instances
                fri_a_commits.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
                fri_b_commits.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
                fri_c_commits.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
                commit_round_idx += 1;
                folds_in_current_round = 0;
            }
        }
    }

    // Verify we read all expected commitments
    debug_assert_eq!(
        fri_a_commits.len(),
        1 + fri_oracle_skipping_arities.len(),
        "Should have read all FRI commitments for a"
    );
    debug_assert_eq!(
        fri_b_commits.len(),
        1 + fri_oracle_skipping_arities.len(),
        "Should have read all FRI commitments for b"
    );
    debug_assert_eq!(
        fri_c_commits.len(),
        1 + fri_oracle_skipping_arities.len(),
        "Should have read all FRI commitments for c"
    );

    // read final sumcheck claim and fri oracle from transcript
    let fri_a_final_oracle = transcript.read_field_elm();
    let fri_b_final_oracle = transcript.read_field_elm();
    let fri_c_final_oracle = transcript.read_field_elm();

    verify_fri_queries(
        transcript,
        &fri_a_commits,
        &basefold_challenges,
        num_fri_queries,
        log_n,
        &fri_oracle_skipping_arities,
        &encoding_scheme,
    );
    verify_fri_queries(
        transcript,
        &fri_b_commits,
        &basefold_challenges,
        num_fri_queries,
        log_n,
        &fri_oracle_skipping_arities,
        &encoding_scheme,
    );
    verify_fri_queries(
        transcript,
        &fri_c_commits,
        &basefold_challenges,
        num_fri_queries,
        log_n,
        &fri_oracle_skipping_arities,
        &encoding_scheme,
    );

    // verify basefold main loop from each round msg and challenge read
    let mut claim = K::ZERO;
    for (round_msg, &challenge) in round_msgs.iter().zip(basefold_challenges.iter()) {
        let next_claim = check_round_msg_consistency_quadratic(round_msg, claim, challenge);
        claim = next_claim;
    }

    // ensure zerocheck claim holds
    assert_eq!(claim, K::ZERO, "zerocheck reduction is not zero");

    // verify FRI/sumcheck consistency
    let eq_at_r = eq_r_eval(&basefold_challenges, &zerocheck_challenges);
    let compose = fri_a_final_oracle * fri_b_final_oracle - fri_c_final_oracle;
    assert_eq!(compose * eq_at_r, claim);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{test_utils::random_mle, utils::tensor_expand},
        field::{fermat::Fp257, trinomial_tower::TrinomialTower16},
        iopp::{fri::DEFAULT_ORACLE_SKIP, merkle_tree::MerkleTreeKeccak},
        pcs::ring_switching::lift_unpacked_mle_coeffs,
    };
    use rand::{SeedableRng, rngs::StdRng};

    type F = Fp257;
    type K = TrinomialTower16<F>;
    type MT = MerkleTreeKeccak;

    const N_VARS: usize = 8;
    const INV_LOG_RATE: usize = 1;
    const NUM_FRI_QUERIES: usize = 10;

    fn setup_zerocheck(
        fold_direction: FoldDirection,
        encoding_scheme: &RandomFoldableCode<K>,
        valid_claim: bool,
    ) -> (
        InterleavedZerocheckFRIProver<F, K, MT>,
        Vec<K>,
        ProverTranscript<K>,
    ) {
        let mut rng = StdRng::seed_from_u64(0);

        // valid r1cs composition: (a * b) - c = 0
        let a = random_mle::<F>(&mut rng, N_VARS);
        let b = match valid_claim {
            true => vec![F::ONE; 1 << N_VARS], // composition will eval to 0 across domain
            false => random_mle::<F>(&mut rng, N_VARS), // composition wont eval to 0 across domain
        };
        let c = a.clone();

        let a_lifted = lift_unpacked_mle_coeffs(&a);
        let b_lifted = lift_unpacked_mle_coeffs(&b);
        let c_lifted = lift_unpacked_mle_coeffs(&c);

        // subfield composition is zero over all points in the domain
        let sum_composition =
            InterleavedZerocheckFRIProver::<F, K, MT>::sum_composition(&a, &b, &c);
        assert_eq!(sum_composition, F::ZERO);

        let zerocheck_challenges = (0..N_VARS).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenges);

        // evaluating the composition at a random point will also be 0 if the
        // the composition truly evaluates to the zero polynomial
        let sum_zerocheck_composition =
            InterleavedZerocheckFRIProver::<F, K, MT>::sum_zerocheck_composition(
                &a_lifted,
                &b_lifted,
                &c_lifted,
                &eq_zerocheck_challenge,
            );

        assert_eq!(sum_zerocheck_composition, K::ZERO);

        let fold_challenges = (0..N_VARS).map(|_| K::random(&mut rng)).collect::<Vec<K>>();

        let mut transcript = ProverTranscript::<K>::new();
        let prover = InterleavedZerocheckFRIProver::new(
            a_lifted,
            b_lifted,
            c_lifted,
            fold_direction,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
            INV_LOG_RATE,
            &encoding_scheme,
            &mut transcript,
        );

        (prover, fold_challenges, transcript)
    }

    fn prove_and_verify(fold_direction: FoldDirection, valid_claim: bool) {
        let mut rng = StdRng::seed_from_u64(0);
        let encoding_scheme = RandomFoldableCode::new(N_VARS, INV_LOG_RATE, &mut rng);

        let (mut prover, _, mut transcript) =
            setup_zerocheck(fold_direction, &encoding_scheme, valid_claim);

        prover.prove(&encoding_scheme, &mut transcript).unwrap();

        let mut verifier_transcript = transcript.to_verifier();

        verify_interleaved_zerocheck_fri_non_interactive_proof(
            &mut verifier_transcript,
            encoding_scheme,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
            N_VARS,
        );
    }

    #[test]
    fn test_zerocheck_high_to_low_valid() {
        prove_and_verify(FoldDirection::HighToLow, true);
    }
    #[test]
    fn test_zerocheck_low_to_high_valid() {
        prove_and_verify(FoldDirection::LowToHigh, true);
    }
    #[test]
    #[should_panic]
    fn test_zerocheck_high_to_low_invalid() {
        prove_and_verify(FoldDirection::HighToLow, false);
    }
    #[test]
    #[should_panic]
    fn test_zerocheck_low_to_high_invalid() {
        prove_and_verify(FoldDirection::LowToHigh, false);
    }
}
