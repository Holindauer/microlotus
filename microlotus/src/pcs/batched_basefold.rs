use crate::{
    core::{
        proof::{Proof, ProofEncodingField, ProofSizeComponent, proof_component_with_breakdown},
        proof_bytes::{ProofBytes, ProofReader},
        transcript::ProofTranscript,
        utils::{Error, eq_r_eval},
    },
    field::field::Field,
    iopp::{
        batched_fri::{
            BatchedFRI, BatchedFRIProof, BatchedFRIProver, verify_batched_fri_queries,
        },
        fri::{
            oracle_skip_by_target_increment, validate_fri_protocol_params, verify_final_fri_oracle,
        },
        merkle_tree::MerkleTree,
        random_foldable_codes::RandomFoldableCode,
    },
    pcs::{basefold::check_fri_sumcheck_consistency, pcs::BatchedPCSProver},
    profile,
    sumcheck::evaluation_sumcheck::{EvalSumcheckProof, EvalSumcheckProver},
    sumcheck::sumcheck::{FoldDirection, SumcheckProver, check_round_msg_quadratic},
};

/// Batched Basefold/FRI Prover Described In:
/// https://eprint.iacr.org/2024/1571.pdf
/// https://eprint.iacr.org/2023/1071.pdf
#[derive(Clone, Debug)]
pub struct BatchedBasefold<F: Field, MT: MerkleTree> {
    log_n: usize,
    inv_log_rate: usize,
    num_fri_queries: usize,
    target_oracle_skip_arity: usize,
    batched_fri: BatchedFRI<F, MT>,
    sumcheck: Option<EvalSumcheckProver<F>>,
    num_polynomials: Option<usize>,
    pending_eval_claims: Option<Vec<F>>,
    pending_mles: Option<Vec<Vec<F>>>,
    pending_eval_point: Option<Vec<F>>,
    pending_transparent_mle: Option<Vec<F>>,
}

pub fn powers_from_challenge<F: Field>(lambda: F, num_polynomials: usize) -> Vec<F> {
    crate::iopp::batched_fri::powers_from_challenge(lambda, num_polynomials)
}

pub fn lambda_powers_from_transcript<F: Field>(
    transcript: &mut ProofTranscript<F>,
    num_polynomials: usize,
) -> Vec<F> {
    let lambda = transcript.squeeze_field_elm();
    powers_from_challenge(lambda, num_polynomials)
}

pub fn aggregate_eval_claim<F: Field>(lambda_powers: &[F], eval_claims: &[F]) -> F {
    assert_eq!(lambda_powers.len(), eval_claims.len());
    eval_claims
        .iter()
        .zip(lambda_powers.iter())
        .fold(F::ZERO, |acc, (&claim, &power)| acc + power * claim)
}

impl<F: Field, MT: MerkleTree> BatchedBasefold<F, MT> {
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
            batched_fri: BatchedFRI::new(log_n, inv_log_rate, target_oracle_skip_arity),
            sumcheck: None,
            num_polynomials: None,
            pending_eval_claims: None,
            pending_mles: None,
            pending_eval_point: None,
            pending_transparent_mle: None,
        }
    }

    pub fn unaggregated_commitments(&mut self) -> Vec<MT::Digest> {
        self.batched_fri
            .unaggregated_merkle_trees
            .iter()
            .map(|tree| {
                let mut tree = tree.clone();
                tree.compute_root()
            })
            .collect()
    }

    pub fn initial_aggregate_commitment(&mut self) -> MT::Digest {
        let mut tree = self.batched_fri.fri.merkle_trees[0].clone();
        tree.compute_root()
    }

    pub fn export_unaggregated_commitments(&mut self) -> Vec<(Vec<u8>, Vec<F>, MT)> {
        self.batched_fri
            .unaggregated_merkle_trees
            .iter()
            .zip(self.batched_fri.unaggregated_codewords.iter())
            .map(|(tree, codeword)| {
                let mut tree = tree.clone();
                let root_bytes = MT::digest_to_bytes(&tree.compute_root());
                (root_bytes, codeword.clone(), tree)
            })
            .collect()
    }

    pub fn initialize_batched_opening(
        &mut self,
        eval_claims: Vec<F>,
        mles: Vec<Vec<F>>,
        transparent_mle: Vec<F>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error> {
        profile!("BatchedBasefold::initialize_batched_opening");

        assert!(self.sumcheck.is_none(), "sumcheck already initialized");
        assert_eq!(eval_claims.len(), mles.len());

        let lambda_powers = lambda_powers_from_transcript(transcript, eval_claims.len());
        let aggregate_eval_claim = aggregate_eval_claim(&lambda_powers, &eval_claims);

        let n = 1 << self.log_n;
        let mut aggregate_polynomial = vec![F::ZERO; n];
        for (coefficient, mle) in lambda_powers.iter().zip(mles.iter()) {
            for (aggregate_value, value) in aggregate_polynomial.iter_mut().zip(mle.iter()) {
                *aggregate_value += *coefficient * *value;
            }
        }

        self.batched_fri.initialize_aggregate(
            &aggregate_polynomial,
            lambda_powers,
            encoding_scheme,
            transcript,
        )?;

        self.sumcheck = Some(EvalSumcheckProver::new(
            aggregate_polynomial,
            transparent_mle,
            aggregate_eval_claim,
            FoldDirection::HighToLow,
        ));

        Ok(())
    }

    pub fn prove_interleaved(
        mut self,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<BatchedBasefoldProof<F, MT>, Error> {
        profile!("BatchedBasefold::prove_interleaved");

        let mut sumcheck = self.sumcheck.take().expect("sumcheck not initialized");

        let mut round_msgs = Vec::with_capacity(self.log_n);
        let mut running_claim = sumcheck.claim;

        for _ in 0..self.log_n {
            let round_msg = sumcheck.round_msg()?;
            transcript.absorb_field_vec(&round_msg);

            let challenge = transcript.squeeze_field_elm();

            running_claim = check_round_msg_quadratic(&round_msg, running_claim, challenge);
            sumcheck.bind_variable(challenge)?;
            self.batched_fri
                .fold(challenge, encoding_scheme, transcript)?;

            round_msgs.push(round_msg);
        }

        let eval_claims = sumcheck.eval_claims()?;
        debug_assert_eq!(
            eval_claims[0] * eval_claims[1],
            running_claim,
            "eval claims inconsistent with terminal claim"
        );

        transcript.absorb_field_elm(running_claim);
        self.batched_fri.finalize(transcript)?;
        let batched_fri =
            self.batched_fri
                .prove_queries(self.num_fri_queries, encoding_scheme, transcript)?;

        Ok(BatchedBasefoldProof {
            eval_sumcheck: EvalSumcheckProof {
                round_msgs,
                eq_eval_claim: eval_claims[0],
                mle_eval_claim: eval_claims[1],
            },
            batched_fri,
        })
    }
}

impl<F: Field, MT: MerkleTree> BatchedPCSProver<F, MT> for BatchedBasefold<F, MT> {
    type Proof = BatchedBasefoldProof<F, MT>;

    fn commit(
        &mut self,
        mles: &Vec<Vec<F>>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error> {
        profile!("BatchedBasefold::commit");
        self.batched_fri
            .commit_unaggregated(mles, encoding_scheme, transcript)?;
        self.num_polynomials = Some(mles.len());
        Ok(())
    }

    fn accept_commitments(
        &mut self,
        polynomials: &Vec<Vec<F>>,
        commitments: Vec<(Vec<u8>, Vec<F>, MT)>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error> {
        self.batched_fri.accept_commitments(
            polynomials,
            commitments,
            encoding_scheme,
            transcript,
        )?;
        self.num_polynomials = Some(polynomials.len());
        Ok(())
    }

    fn set_eval_claims(&mut self, eval_claims: Vec<F>) {
        self.pending_eval_claims = Some(eval_claims);
    }

    fn set_mles(&mut self, mles: Vec<Vec<F>>) {
        self.pending_mles = Some(mles);
    }

    fn set_eval_point(&mut self, eval_point: Vec<F>) {
        self.pending_eval_point = Some(eval_point);
    }

    fn setup_sumcheck(&mut self, eval_claims: Vec<F>, mles: Vec<Vec<F>>, transparent_mle: Vec<F>) {
        profile!("BatchedBasefold::setup_sumcheck");
        self.pending_eval_claims = Some(eval_claims);
        self.pending_mles = Some(mles);
        self.pending_transparent_mle = Some(transparent_mle);
    }

    fn prove(
        mut self,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<BatchedBasefoldProof<F, MT>, Error> {
        profile!("BatchedBasefold::prove");

        let eval_claims = self.pending_eval_claims.take().expect("eval claims not set");
        let eval_point = self
            .pending_eval_point
            .take()
            .expect("eval point not set");
        let mles = self.pending_mles.take().expect("mles not set");
        let transparent_mle = self
            .pending_transparent_mle
            .take()
            .expect("transparent mle not set");

        transcript.absorb_field_vec(&eval_claims);
        transcript.absorb_field_vec(&eval_point);

        self.initialize_batched_opening(
            eval_claims,
            mles,
            transparent_mle,
            encoding_scheme,
            transcript,
        )?;

        self.prove_interleaved(encoding_scheme, transcript)
    }
}

pub fn verify_batched_basefold_opening<F: Field, MT: MerkleTree>(
    transcript: &mut ProofTranscript<F>,
    proof: &BatchedBasefoldProof<F, MT>,
    expected_aggregate_eval_claim: F,
    unaggregated_commitments: &[MT::Digest],
    lambda_powers: &[F],
    encoding_scheme: &RandomFoldableCode<F>,
    log_n: usize,
    inv_log_rate: usize,
    oracle_skipping_arities: &[usize],
    num_fri_queries: usize,
    num_polynomials: usize,
) -> (F, Vec<F>) {
    profile!("verify_batched_basefold_opening");

    validate_fri_protocol_params(
        log_n,
        inv_log_rate,
        oracle_skipping_arities,
        num_fri_queries,
        proof.batched_fri.aggregate_merkle_proofs.len(),
    );

    assert_eq!(proof.eval_sumcheck.round_msgs.len(), log_n);
    assert_eq!(
        proof.batched_fri.unaggregated_merkle_proofs.len(),
        num_polynomials
    );
    assert_eq!(unaggregated_commitments.len(), num_polynomials);

    let aggregate_commits: Vec<MT::Digest> = proof
        .batched_fri
        .aggregate_merkle_proofs
        .iter()
        .map(|p| p.root().clone())
        .collect();

    for (i, expected) in unaggregated_commitments.iter().enumerate() {
        assert!(
            *proof.batched_fri.unaggregated_merkle_proofs[i].root() == *expected,
            "batched proof does not open expected unaggregated commitment"
        );
    }

    let mut fold_challenges = Vec::with_capacity(log_n);
    let mut commit_idx = 1usize;
    let mut next_commit_at = oracle_skipping_arities.get(0).copied().unwrap_or(0);
    let mut arity_cursor = 0usize;
    let mut round = 0usize;
    let mut running_claim = expected_aggregate_eval_claim;

    for round_msg in &proof.eval_sumcheck.round_msgs {
        transcript.absorb_field_vec(round_msg);

        let challenge = transcript.squeeze_field_elm();
        fold_challenges.push(challenge);

        running_claim = check_round_msg_quadratic(round_msg, running_claim, challenge);
        round += 1;

        if round == next_commit_at {
            assert!(
                commit_idx < aggregate_commits.len(),
                "unexpected FRI fold round"
            );
            transcript.absorb_bytes(MT::digest_to_bytes(&aggregate_commits[commit_idx]).as_slice());
            commit_idx += 1;
            arity_cursor += 1;
            if let Some(&next_a) = oracle_skipping_arities.get(arity_cursor) {
                next_commit_at += next_a;
            }
        }
    }

    assert_eq!(
        proof.eval_sumcheck.eq_eval_claim * proof.eval_sumcheck.mle_eval_claim,
        running_claim,
        "eval claims inconsistent with terminal claim"
    );

    transcript.absorb_field_elm(running_claim);

    let final_commitment = aggregate_commits
        .last()
        .expect("missing final FRI commitment");
    verify_final_fri_oracle::<F, MT>(
        proof.batched_fri.final_oracle,
        final_commitment,
        inv_log_rate,
    );

    transcript.absorb_field_elm(proof.batched_fri.final_oracle);

    assert_eq!(
        commit_idx,
        aggregate_commits.len(),
        "FRI commitment replay did not consume every supplied root"
    );
    assert_eq!(
        fold_challenges.len(),
        log_n,
        "incorrect number of fold challenges"
    );

    verify_batched_fri_queries(
        transcript,
        &proof.batched_fri.aggregate_merkle_proofs,
        &proof.batched_fri.unaggregated_merkle_proofs,
        &aggregate_commits,
        unaggregated_commitments,
        lambda_powers,
        &fold_challenges,
        num_fri_queries,
        log_n,
        inv_log_rate,
        oracle_skipping_arities,
        encoding_scheme,
        num_polynomials,
        proof.batched_fri.final_oracle,
    );

    (running_claim, fold_challenges)
}

pub fn verify_batched_basefold<F: Field, MT: MerkleTree>(
    transcript: &mut ProofTranscript<F>,
    proof: &BatchedBasefoldProof<F, MT>,
    unaggregated_commitments: &[MT::Digest],
    expected_eval_claims: &[F],
    eval_point: &[F],
    encoding_scheme: &RandomFoldableCode<F>,
    log_n: usize,
    inv_log_rate: usize,
    target_oracle_skip_arity: usize,
    num_fri_queries: usize,
) {
    profile!("verify_batched_basefold");

    let num_polynomials = expected_eval_claims.len();
    let oracle_skipping_arities =
        oracle_skip_by_target_increment(log_n, target_oracle_skip_arity).unwrap();

    for commitment in unaggregated_commitments {
        transcript.absorb_bytes(MT::digest_to_bytes(commitment).as_slice());
    }

    transcript.absorb_field_vec(expected_eval_claims);
    transcript.absorb_field_vec(eval_point);

    let lambda_powers = lambda_powers_from_transcript(transcript, num_polynomials);
    let expected_aggregate_eval_claim = aggregate_eval_claim(&lambda_powers, expected_eval_claims);

    let initial_aggregate_commitment = proof.batched_fri.aggregate_merkle_proofs[0]
        .root()
        .clone();
    transcript.absorb_bytes(
        MT::digest_to_bytes(&initial_aggregate_commitment).as_slice(),
    );

    let (running_claim, fold_challenges) = verify_batched_basefold_opening(
        transcript,
        proof,
        expected_aggregate_eval_claim,
        unaggregated_commitments,
        &lambda_powers,
        encoding_scheme,
        log_n,
        inv_log_rate,
        &oracle_skipping_arities,
        num_fri_queries,
        num_polynomials,
    );

    let mut challenges_in_variable_order = fold_challenges;
    challenges_in_variable_order.reverse();

    let eq_at_r = eq_r_eval(eval_point, &challenges_in_variable_order);
    check_fri_sumcheck_consistency(proof.batched_fri.final_oracle, running_claim, eq_at_r);
}

#[derive(Clone)]
pub struct BatchedBasefoldProof<F: Field, MT: MerkleTree> {
    pub eval_sumcheck: EvalSumcheckProof<F>,
    pub batched_fri: BatchedFRIProof<F, MT>,
}

impl<F: Field, MT: MerkleTree> ProofBytes for BatchedBasefoldProof<F, MT> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        self.eval_sumcheck.write_proof(out);
        self.batched_fri.write_proof(out);
    }
}

impl<F: Field + ProofEncodingField, MT: MerkleTree> Proof for BatchedBasefoldProof<F, MT> {
    crate::impl_proof_field_encoding!(F);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        Ok(Self {
            eval_sumcheck: EvalSumcheckProof::read_from(reader)?,
            batched_fri: BatchedFRIProof::read_from(reader)?,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        vec![
            proof_component_with_breakdown("eval_sumcheck", &self.eval_sumcheck),
            proof_component_with_breakdown("batched_fri", &self.batched_fri),
        ]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            test_utils::{random_mle, random_point},
            utils::{inner_product, tensor_expand},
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

    #[test]
    fn test_powers_from_challenge_nonzero() {
        assert_eq!(
            powers_from_challenge(Fp257(3), 4),
            vec![Fp257(1), Fp257(3), Fp257(9), Fp257(27)]
        );
    }

    #[test]
    fn test_powers_from_challenge_zero() {
        assert_eq!(
            powers_from_challenge(Fp257(0), 4),
            vec![Fp257(1), Fp257(0), Fp257(0), Fp257(0)]
        );
    }

    #[test]
    fn test_powers_from_challenge_length() {
        let powers = powers_from_challenge(Fp257(5), NUM_MLES);
        assert_eq!(powers.len(), NUM_MLES);
    }

    struct BatchedBasefoldFixture<F: Field> {
        proof: BatchedBasefoldProof<F, MT>,
        eval_claims: Vec<F>,
        eval_point: Vec<F>,
        unaggregated_commitments: Vec<<MT as MerkleTree>::Digest>,
        encoding_scheme: RandomFoldableCode<F>,
    }

    fn batched_basefold_prove<F: Field>() -> BatchedBasefoldFixture<F> {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mles: Vec<Vec<F>> = (0..NUM_MLES).map(|_| random_mle(&mut rng, LOG_N)).collect();
        let eval_point = random_point(&mut rng, LOG_N);
        let eval_point_tensor = tensor_expand(&eval_point);
        let eval_claims: Vec<F> = mles
            .iter()
            .map(|mle| inner_product(&eval_point_tensor, mle))
            .collect();

        let encoding_scheme = RandomFoldableCode::new(LOG_N, INV_LOG_RATE, &mut rng);
        let mut transcript = ProofTranscript::new();

        let mut prover = BatchedBasefold::<F, MT>::new(
            LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
        );

        prover
            .commit(&mles, &encoding_scheme, &mut transcript)
            .unwrap();
        let unaggregated_commitments = prover.unaggregated_commitments();

        prover.set_eval_point(eval_point.clone());
        prover.setup_sumcheck(eval_claims.clone(), mles, eval_point_tensor);
        let proof = prover.prove(&encoding_scheme, &mut transcript).unwrap();

        BatchedBasefoldFixture {
            proof,
            eval_claims,
            eval_point,
            unaggregated_commitments,
            encoding_scheme,
        }
    }

    fn verify_fixture<F: Field>(
        fixture: &BatchedBasefoldFixture<F>,
        expected_eval_claims: &[F],
        unaggregated_commitments: &[<MT as MerkleTree>::Digest],
        target_oracle_skip_arity: usize,
    ) {
        let mut transcript = ProofTranscript::new();
        verify_batched_basefold::<F, MT>(
            &mut transcript,
            &fixture.proof,
            unaggregated_commitments,
            expected_eval_claims,
            &fixture.eval_point,
            &fixture.encoding_scheme,
            LOG_N,
            INV_LOG_RATE,
            target_oracle_skip_arity,
            NUM_FRI_QUERIES,
        );
    }

    fn batched_basefold_prove_verify<F: Field>() {
        let fixture = batched_basefold_prove::<F>();
        verify_fixture(
            &fixture,
            &fixture.eval_claims,
            &fixture.unaggregated_commitments,
            DEFAULT_ORACLE_SKIP,
        );
    }

    #[test]
    fn test_batched_basefold_fp257_valid() {
        batched_basefold_prove_verify::<Fp257>();
    }
    #[test]
    fn test_batched_basefold_fp65537_valid() {
        batched_basefold_prove_verify::<Fp65537>();
    }
    #[test]
    fn test_batched_basefold_babybear_valid() {
        batched_basefold_prove_verify::<BabyBearField>();
    }
    #[test]
    fn test_batched_basefold_trinomial_tower16_fp257_valid() {
        batched_basefold_prove_verify::<TrinomialTower16<Fp257>>();
    }
    #[test]
    fn test_batched_basefold_trinomial_tower16_fp65537_valid() {
        batched_basefold_prove_verify::<TrinomialTower16<Fp65537>>();
    }
    #[test]
    fn test_batched_basefold_trinomial_tower8_fp257_valid() {
        batched_basefold_prove_verify::<TrinomialTower8<Fp257>>();
    }
    #[test]
    fn test_batched_basefold_trinomial_tower8_fp65537_valid() {
        batched_basefold_prove_verify::<TrinomialTower8<Fp65537>>();
    }
    #[test]
    fn test_batched_basefold_odd_prime_tower16_fp257_valid() {
        batched_basefold_prove_verify::<OddPrimeTower16<Fp257>>();
    }

    #[test]
    #[should_panic]
    fn test_batched_basefold_wrong_external_eval_claim() {
        let fixture = batched_basefold_prove::<Fp257>();
        let mut wrong_claims = fixture.eval_claims.clone();
        wrong_claims[0] += Fp257::ONE;
        verify_fixture(
            &fixture,
            &wrong_claims,
            &fixture.unaggregated_commitments,
            DEFAULT_ORACLE_SKIP,
        );
    }

    #[test]
    #[should_panic(expected = "aggregate codeword does not match batched linear combination")]
    fn test_batched_basefold_mutated_aggregate_commitment() {
        let mut fixture = batched_basefold_prove::<Fp257>();
        let first_leaf_idx = *fixture.proof.batched_fri.aggregate_merkle_proofs[0]
            .leaves
            .keys()
            .next()
            .expect("expected at least one opened leaf");
        fixture.proof.batched_fri.aggregate_merkle_proofs[0]
            .leaves
            .get_mut(&first_leaf_idx)
            .unwrap()[0] += 1;
        verify_fixture(
            &fixture,
            &fixture.eval_claims,
            &fixture.unaggregated_commitments,
            DEFAULT_ORACLE_SKIP,
        );
    }

    #[test]
    #[should_panic(expected = "batched proof does not open expected unaggregated commitment")]
    fn test_batched_basefold_wrong_external_unaggregated_commitment() {
        let fixture = batched_basefold_prove::<Fp257>();
        let mut wrong_unaggregated = fixture.unaggregated_commitments.clone();
        wrong_unaggregated[0] = MT::hash_single(b"wrong unaggregated commitment");
        verify_fixture(
            &fixture,
            &fixture.eval_claims,
            &wrong_unaggregated,
            DEFAULT_ORACLE_SKIP,
        );
    }

    #[test]
    fn test_batched_basefold_oracle_skip_arities_valid() {
        for skip in 1..=4 {
            let mut rng = StdRng::seed_from_u64(0u64);
            let mles: Vec<Vec<Fp257>> =
                (0..NUM_MLES).map(|_| random_mle(&mut rng, LOG_N)).collect();
            let eval_point = random_point(&mut rng, LOG_N);
            let eval_point_tensor = tensor_expand(&eval_point);
            let eval_claims: Vec<Fp257> = mles
                .iter()
                .map(|mle| inner_product(&eval_point_tensor, mle))
                .collect();
            let encoding_scheme = RandomFoldableCode::new(LOG_N, INV_LOG_RATE, &mut rng);
            let mut transcript = ProofTranscript::new();
            let mut prover =
                BatchedBasefold::<Fp257, MT>::new(LOG_N, INV_LOG_RATE, NUM_FRI_QUERIES, skip);
            prover
                .commit(&mles, &encoding_scheme, &mut transcript)
                .unwrap();
            let unaggregated_commitments = prover.unaggregated_commitments();
            prover.set_eval_point(eval_point.clone());
            prover.setup_sumcheck(eval_claims.clone(), mles, eval_point_tensor);
            let proof = prover.prove(&encoding_scheme, &mut transcript).unwrap();
            let fixture = BatchedBasefoldFixture {
                proof,
                eval_claims,
                eval_point,
                unaggregated_commitments,
                encoding_scheme,
            };
            verify_fixture(
                &fixture,
                &fixture.eval_claims,
                &fixture.unaggregated_commitments,
                skip,
            );
        }
    }

    #[test]
    fn test_batched_basefold_accept_commitments_without_prior_commit() {
        let mut rng = StdRng::seed_from_u64(1u64);
        let mles: Vec<Vec<Fp257>> = (0..NUM_MLES).map(|_| random_mle(&mut rng, LOG_N)).collect();
        let eval_point = random_point(&mut rng, LOG_N);
        let eval_point_tensor = tensor_expand(&eval_point);
        let eval_claims: Vec<Fp257> = mles
            .iter()
            .map(|mle| inner_product(&eval_point_tensor, mle))
            .collect();
        let encoding_scheme = RandomFoldableCode::new(LOG_N, INV_LOG_RATE, &mut rng);

        let mut commit_prover = BatchedBasefold::<Fp257, MT>::new(
            LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
        );
        commit_prover
            .commit(&mles, &encoding_scheme, &mut ProofTranscript::new())
            .unwrap();
        let unaggregated = commit_prover.export_unaggregated_commitments();

        let mut accept_prover = BatchedBasefold::<Fp257, MT>::new(
            LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
        );
        let mut transcript = ProofTranscript::new();
        accept_prover
            .accept_commitments(&mles, unaggregated, &encoding_scheme, &mut transcript)
            .unwrap();

        let unaggregated_commitments = accept_prover.unaggregated_commitments();
        accept_prover.set_eval_point(eval_point.clone());
        accept_prover.setup_sumcheck(eval_claims.clone(), mles, eval_point_tensor);
        let proof = accept_prover
            .prove(&encoding_scheme, &mut transcript)
            .unwrap();

        verify_batched_basefold::<Fp257, MT>(
            &mut ProofTranscript::new(),
            &proof,
            &unaggregated_commitments,
            &eval_claims,
            &eval_point,
            &encoding_scheme,
            LOG_N,
            INV_LOG_RATE,
            DEFAULT_ORACLE_SKIP,
            NUM_FRI_QUERIES,
        );
    }
}
