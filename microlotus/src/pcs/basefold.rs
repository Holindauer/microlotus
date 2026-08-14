use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, eq_r_eval},
    },
    field::field::Field,
    iopp::{
        fri::{
            FRIProof, FRIProveTrait, FRIProver, validate_fri_protocol_params,
            verify_final_fri_oracle, verify_fri_queries,
        },
        merkle_tree::MerkleTree,
        random_foldable_codes::RandomFoldableCode,
    },
    pcs::pcs::PCSProver,
    profile,
    sumcheck::evaluation_sumcheck::{EvalSumcheckProof, EvalSumcheckProver},
    sumcheck::sumcheck::{FoldDirection, SumcheckProver, check_round_msg_quadratic},
};

#[derive(Clone, serde::Serialize)]
#[serde(bound(serialize = "F: serde::Serialize, MT::Digest: serde::Serialize"))]
pub struct BasefoldProof<F: Field, MT: MerkleTree> {
    pub eval_sumcheck: EvalSumcheckProof<F>,
    pub fri: FRIProof<F, MT>,
}

pub trait BasefoldProver<F: Field> {
    fn execute(&mut self) -> Result<Vec<F>, Error>;

    fn fold(
        &mut self,
        challenge: F,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error>;

    fn finalize(self, transcript: &mut ProofTranscript<F>) -> Result<(Vec<F>, Vec<F>), Error>;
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
    num_fri_queries: usize,
    eval_claim: Option<F>,
    fri: FRIProver<F, MT>,
    sumcheck: Option<EvalSumcheckProver<F>>,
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
            num_fri_queries,
            eval_claim: None,
            fri: FRIProver::new(log_n, inv_log_rate, target_oracle_skip_arity),
            sumcheck: None,
        }
    }

    pub fn initial_commitment(&mut self) -> MT::Digest {
        let mut tree = self.fri.merkle_trees[0].clone();
        tree.compute_root()
    }

    pub fn export_initial_commitment(&mut self) -> (Vec<u8>, Vec<F>, MT) {
        let root_bytes = MT::digest_to_bytes(&self.initial_commitment());
        let codeword = self.fri.round_codewords[0].clone();
        let merkle_tree = self.fri.merkle_trees[0].clone();
        (root_bytes, codeword, merkle_tree)
    }

    /// Restore round-0 commitment state without touching the transcript.
    pub fn load_commitment(&mut self, commitment: (Vec<u8>, Vec<F>, MT)) -> Result<(), Error> {
        let (root_bytes, codeword, mut merkle_tree) = commitment;
        let computed_root_bytes = MT::digest_to_bytes(&merkle_tree.compute_root());
        if root_bytes != computed_root_bytes {
            return Err("Basefold: commitment root mismatch".into());
        }
        self.fri.merkle_trees.push(merkle_tree);
        self.fri.round_codewords.push(codeword);
        Ok(())
    }
}

impl<F: Field, MT: MerkleTree> crate::pcs::pcs::WitnessCommitmentPCS<MT> for Basefold<F, MT> {
    fn initial_digest(&self) -> MT::Digest {
        let mut pcs = self.clone();
        pcs.initial_commitment()
    }
}

impl<F: Field, MT: MerkleTree> PCSProver<F, MT> for Basefold<F, MT> {
    type Proof = BasefoldProof<F, MT>;

    fn commit(
        &mut self,
        mle: &Vec<F>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error> {
        profile!("Basefold::commit");
        self.fri.commit(mle, encoding_scheme, transcript)
    }

    fn accept_commitment(
        &mut self,
        commitment: (Vec<u8>, Vec<F>, MT),
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error> {
        self.fri.accept_commitment(commitment, transcript)
    }

    fn setup_sumcheck(&mut self, eval_claim: F, mle: Vec<F>, transparent_mle: Vec<F>) {
        profile!("Basefold::setup_sumcheck");

        assert!(self.eval_claim.is_none(), "eval claim already set");
        assert!(self.sumcheck.is_none(), "sumcheck already initialized");

        self.eval_claim = Some(eval_claim);
        self.sumcheck = Some(EvalSumcheckProver::new(
            mle,
            transparent_mle,
            eval_claim,
            FoldDirection::HighToLow,
        ));
    }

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
        transcript: &mut ProofTranscript<F>,
    ) -> Result<BasefoldProof<F, MT>, Error> {
        profile!("Basefold::prove");

        let mut fri = self.fri;
        let mut sumcheck = self.sumcheck.take().expect("sumcheck not initialized");

        let mut round_msgs = Vec::with_capacity(self.log_n);
        let mut running_claim = sumcheck.claim;

        for _ in 0..self.log_n {
            let round_msg = sumcheck.round_msg()?;
            transcript.absorb_field_vec(&round_msg);

            let challenge = transcript.squeeze_field_elm();

            running_claim = check_round_msg_quadratic(&round_msg, running_claim, challenge);
            sumcheck.bind_variable(challenge)?;
            fri.fold(challenge, encoding_scheme, transcript)?;

            round_msgs.push(round_msg);
        }

        let eval_claims = sumcheck.eval_claims()?;
        debug_assert_eq!(
            eval_claims[0] * eval_claims[1],
            running_claim,
            "eval claims inconsistent with terminal claim"
        );

        transcript.absorb_field_elm(running_claim);
        fri.finalize(transcript)?;
        let fri_proof = fri.prove_queries(self.num_fri_queries, encoding_scheme, transcript)?;

        Ok(BasefoldProof {
            eval_sumcheck: EvalSumcheckProof {
                round_msgs,
                eq_eval_claim: eval_claims[0],
                mle_eval_claim: eval_claims[1],
            },
            fri: fri_proof,
        })
    }
}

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

pub fn verify_basefold_opening<F: Field, MT: MerkleTree>(
    transcript: &mut ProofTranscript<F>,
    proof: &BasefoldProof<F, MT>,
    expected_initial_commitment: &MT::Digest,
    expected_eval_claim: F,
    encoding_scheme: &RandomFoldableCode<F>,
    log_n: usize,
    inv_log_rate: usize,
    oracle_skipping_arities: &[usize],
    num_fri_queries: usize,
    absorb_initial_commitment: bool,
) -> (F, Vec<F>) {
    profile!("verify_basefold_opening");

    validate_fri_protocol_params(
        log_n,
        inv_log_rate,
        oracle_skipping_arities,
        num_fri_queries,
        proof.fri.merkle_proofs.len(),
    );

    assert_eq!(proof.eval_sumcheck.round_msgs.len(), log_n);

    let commits: Vec<MT::Digest> = proof
        .fri
        .merkle_proofs
        .iter()
        .map(|p| p.root().clone())
        .collect();

    assert!(
        commits[0] == *expected_initial_commitment,
        "Basefold proof does not open the expected PCS commitment"
    );

    if absorb_initial_commitment {
        transcript.absorb_bytes(MT::digest_to_bytes(expected_initial_commitment).as_slice());
    }

    let mut fold_challenges = Vec::with_capacity(log_n);
    let mut commit_idx = 1usize;
    let mut next_commit_at = oracle_skipping_arities.get(0).copied().unwrap_or(0);
    let mut arity_cursor = 0usize;
    let mut round = 0usize;
    let mut running_claim = expected_eval_claim;

    for round_msg in &proof.eval_sumcheck.round_msgs {
        transcript.absorb_field_vec(round_msg);

        let challenge = transcript.squeeze_field_elm();
        fold_challenges.push(challenge);

        running_claim = check_round_msg_quadratic(round_msg, running_claim, challenge);
        round += 1;

        if round == next_commit_at {
            assert!(commit_idx < commits.len(), "unexpected FRI fold round");
            transcript.absorb_bytes(MT::digest_to_bytes(&commits[commit_idx]).as_slice());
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

    let final_commitment = commits.last().expect("missing final FRI commitment");
    verify_final_fri_oracle::<F, MT>(proof.fri.final_oracle, final_commitment, inv_log_rate);

    transcript.absorb_field_elm(proof.fri.final_oracle);

    assert_eq!(
        commit_idx,
        commits.len(),
        "FRI commitment replay did not consume every supplied root"
    );
    assert_eq!(
        fold_challenges.len(),
        log_n,
        "incorrect number of fold challenges"
    );

    verify_fri_queries::<F, MT>(
        transcript,
        &proof.fri.merkle_proofs,
        &commits,
        &fold_challenges,
        num_fri_queries,
        log_n,
        inv_log_rate,
        oracle_skipping_arities,
        encoding_scheme,
    );

    (running_claim, fold_challenges)
}

pub fn verify_basefold<F: Field, MT: MerkleTree>(
    transcript: &mut ProofTranscript<F>,
    proof: &BasefoldProof<F, MT>,
    expected_initial_commitment: &MT::Digest,
    expected_eval_claim: F,
    eval_point: &[F],
    encoding_scheme: &RandomFoldableCode<F>,
    log_n: usize,
    inv_log_rate: usize,
    oracle_skipping_arities: &[usize],
    num_fri_queries: usize,
    absorb_initial_commitment: bool,
) {
    profile!("verify_basefold");

    let (running_claim, fold_challenges) = verify_basefold_opening(
        transcript,
        proof,
        expected_initial_commitment,
        expected_eval_claim,
        encoding_scheme,
        log_n,
        inv_log_rate,
        oracle_skipping_arities,
        num_fri_queries,
        absorb_initial_commitment,
    );

    let mut challenges_in_variable_order = fold_challenges;
    challenges_in_variable_order.reverse();

    let eq_at_r = eq_r_eval(eval_point, &challenges_in_variable_order);
    check_fri_sumcheck_consistency(proof.fri.final_oracle, running_claim, eq_at_r);
}

/// Verify a Basefold opening against a public transparent multilinear `Q`.
///
/// After replaying the opening, `transparent_at_r` is called with the sumcheck
/// challenge point in variable order (high-to-low fold challenges reversed) and
/// must return `Q(r)`. Use this when `Q` is not a single equality polynomial —
/// e.g. `Q(x) = eq(p0, x) + eta * eq(p1, x)`.
pub fn verify_basefold_transparent<F: Field, MT: MerkleTree>(
    transcript: &mut ProofTranscript<F>,
    proof: &BasefoldProof<F, MT>,
    expected_initial_commitment: &MT::Digest,
    expected_eval_claim: F,
    transparent_at_r: impl FnOnce(&[F]) -> F,
    encoding_scheme: &RandomFoldableCode<F>,
    log_n: usize,
    inv_log_rate: usize,
    oracle_skipping_arities: &[usize],
    num_fri_queries: usize,
    absorb_initial_commitment: bool,
) {
    profile!("verify_basefold_transparent");

    let (running_claim, fold_challenges) = verify_basefold_opening(
        transcript,
        proof,
        expected_initial_commitment,
        expected_eval_claim,
        encoding_scheme,
        log_n,
        inv_log_rate,
        oracle_skipping_arities,
        num_fri_queries,
        absorb_initial_commitment,
    );

    let mut r = fold_challenges;
    r.reverse();
    let q_at_r = transparent_at_r(&r);
    check_fri_sumcheck_consistency(proof.fri.final_oracle, running_claim, q_at_r);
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
        iopp::{
            fri::{DEFAULT_ORACLE_SKIP, oracle_skip_by_target_increment},
            merkle_tree::MerkleTreeKeccak,
        },
    };
    use rand::{SeedableRng, rngs::StdRng};

    type MT = MerkleTreeKeccak;

    const NUM_FRI_QUERIES: usize = 4;
    const LOG_N: usize = 4;
    const INV_LOG_RATE: usize = 2;

    struct BasefoldFixture<F: Field> {
        proof: BasefoldProof<F, MT>,
        eval_claim: F,
        eval_point: Vec<F>,
        expected_initial_commitment: <MT as MerkleTree>::Digest,
        encoding_scheme: RandomFoldableCode<F>,
        oracle_skipping_arities: Vec<usize>,
    }

    fn basefold_prove<F: Field>(target_oracle_skip_arity: usize) -> BasefoldFixture<F> {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mle = random_mle(&mut rng, LOG_N);
        let eval_point = random_point(&mut rng, LOG_N);
        let eval_point_tensor = tensor_expand(&eval_point);
        let eval_claim = inner_product(&eval_point_tensor, &mle);

        let encoding_scheme = RandomFoldableCode::new(LOG_N, INV_LOG_RATE, &mut rng);
        let oracle_skipping_arities =
            oracle_skip_by_target_increment(LOG_N, target_oracle_skip_arity).unwrap();

        let mut transcript = ProofTranscript::new();

        let mut basefold_prover = Basefold::<F, MT>::new(
            LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            target_oracle_skip_arity,
        );

        basefold_prover
            .commit(&mle, &encoding_scheme, &mut transcript)
            .unwrap();
        let expected_initial_commitment = basefold_prover.initial_commitment();
        basefold_prover.setup_sumcheck(eval_claim, mle, eval_point_tensor);
        let proof = basefold_prover
            .prove(&encoding_scheme, &mut transcript)
            .unwrap();

        BasefoldFixture {
            proof,
            eval_claim,
            eval_point,
            expected_initial_commitment,
            encoding_scheme,
            oracle_skipping_arities,
        }
    }

    fn verify_fixture<F: Field>(fixture: &BasefoldFixture<F>, expected_eval_claim: F) {
        let mut verifier_transcript = ProofTranscript::new();
        verify_basefold::<F, MT>(
            &mut verifier_transcript,
            &fixture.proof,
            &fixture.expected_initial_commitment,
            expected_eval_claim,
            &fixture.eval_point,
            &fixture.encoding_scheme,
            LOG_N,
            INV_LOG_RATE,
            &fixture.oracle_skipping_arities,
            NUM_FRI_QUERIES,
            true,
        );
    }

    fn basefold_prove_verify<F: Field>() {
        let fixture = basefold_prove::<F>(DEFAULT_ORACLE_SKIP);
        verify_fixture(&fixture, fixture.eval_claim);
    }

    #[test]
    fn test_basefold_baby_bear_valid() {
        basefold_prove_verify::<BabyBearField>();
    }
    #[test]
    fn test_basefold_fp257_valid() {
        basefold_prove_verify::<Fp257>();
    }
    #[test]
    fn test_basefold_fp65537_valid() {
        basefold_prove_verify::<Fp65537>();
    }
    #[test]
    fn test_basefold_trionomial_tower16_fp257_valid() {
        basefold_prove_verify::<TrinomialTower16<Fp257>>();
    }
    #[test]
    fn test_basefold_trionomial_tower16_fp65537_valid() {
        basefold_prove_verify::<TrinomialTower16<Fp65537>>();
    }
    #[test]
    fn test_basefold_trionomial_tower8_fp257_valid() {
        basefold_prove_verify::<TrinomialTower8<Fp257>>();
    }
    #[test]
    fn test_basefold_trionomial_tower8_fp65537_valid() {
        basefold_prove_verify::<TrinomialTower8<Fp65537>>();
    }
    #[test]
    fn test_basefold_odd_prime_tower16_fp257_valid() {
        basefold_prove_verify::<OddPrimeTower16<Fp257>>();
    }

    #[test]
    fn test_basefold_oracle_skip_arities_valid() {
        for skip in 1..=4 {
            let fixture = basefold_prove::<BabyBearField>(skip);
            verify_fixture(&fixture, fixture.eval_claim);
        }
    }

    #[test]
    #[should_panic]
    fn test_basefold_wrong_external_eval_claim() {
        let fixture = basefold_prove::<BabyBearField>(DEFAULT_ORACLE_SKIP);
        verify_fixture(&fixture, fixture.eval_claim + BabyBearField::ONE);
    }

    #[test]
    #[should_panic(expected = "Basefold proof does not open the expected PCS commitment")]
    fn test_basefold_wrong_external_initial_commitment() {
        let fixture = basefold_prove::<BabyBearField>(DEFAULT_ORACLE_SKIP);
        let wrong_commitment = MT::hash_single(b"wrong commitment");
        let mut verifier_transcript = ProofTranscript::new();
        verify_basefold::<BabyBearField, MT>(
            &mut verifier_transcript,
            &fixture.proof,
            &wrong_commitment,
            fixture.eval_claim,
            &fixture.eval_point,
            &fixture.encoding_scheme,
            LOG_N,
            INV_LOG_RATE,
            &fixture.oracle_skipping_arities,
            NUM_FRI_QUERIES,
            true,
        );
    }

    #[test]
    #[should_panic(expected = "final FRI oracle does not match final commitment")]
    fn test_basefold_mutated_final_oracle() {
        let mut fixture = basefold_prove::<BabyBearField>(DEFAULT_ORACLE_SKIP);
        fixture.proof.fri.final_oracle += BabyBearField::ONE;
        verify_fixture(&fixture, fixture.eval_claim);
    }

    #[test]
    #[should_panic(expected = "eval claims inconsistent with terminal claim")]
    fn test_basefold_mutated_eq_eval_claim() {
        let mut fixture = basefold_prove::<BabyBearField>(DEFAULT_ORACLE_SKIP);
        fixture.proof.eval_sumcheck.eq_eval_claim += BabyBearField::ONE;
        verify_fixture(&fixture, fixture.eval_claim);
    }

    #[test]
    #[should_panic(expected = "eval claims inconsistent with terminal claim")]
    fn test_basefold_mutated_mle_eval_claim() {
        let mut fixture = basefold_prove::<BabyBearField>(DEFAULT_ORACLE_SKIP);
        fixture.proof.eval_sumcheck.mle_eval_claim += BabyBearField::ONE;
        verify_fixture(&fixture, fixture.eval_claim);
    }

    #[test]
    fn test_basefold_accept_commitment_without_prior_commit() {
        let mut rng = StdRng::seed_from_u64(1u64);
        let mle = random_mle(&mut rng, LOG_N);
        let eval_point = random_point(&mut rng, LOG_N);
        let eval_point_tensor = tensor_expand(&eval_point);
        let eval_claim = inner_product(&eval_point_tensor, &mle);

        let encoding_scheme = RandomFoldableCode::new(LOG_N, INV_LOG_RATE, &mut rng);
        let oracle_skipping_arities =
            oracle_skip_by_target_increment(LOG_N, DEFAULT_ORACLE_SKIP).unwrap();

        let mut commit_prover = Basefold::<BabyBearField, MT>::new(
            LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
        );
        let mut commit_transcript = ProofTranscript::new();
        commit_prover
            .commit(&mle, &encoding_scheme, &mut commit_transcript)
            .unwrap();

        let (root_bytes, codeword, merkle_tree) = commit_prover.export_initial_commitment();

        let mut accept_prover = Basefold::<BabyBearField, MT>::new(
            LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
        );
        let mut transcript = ProofTranscript::new();
        accept_prover
            .accept_commitment((root_bytes, codeword, merkle_tree), &mut transcript)
            .unwrap();

        let expected_initial_commitment = accept_prover.initial_commitment();
        accept_prover.setup_sumcheck(eval_claim, mle, eval_point_tensor);
        let proof = accept_prover
            .prove(&encoding_scheme, &mut transcript)
            .unwrap();

        let mut verifier_transcript = ProofTranscript::new();
        verify_basefold::<BabyBearField, MT>(
            &mut verifier_transcript,
            &proof,
            &expected_initial_commitment,
            eval_claim,
            &eval_point,
            &encoding_scheme,
            LOG_N,
            INV_LOG_RATE,
            &oracle_skipping_arities,
            NUM_FRI_QUERIES,
            true,
        );
    }

    #[test]
    fn test_basefold_combined_two_point_opening() {
        type F = BabyBearField;
        let mut rng = StdRng::seed_from_u64(11);
        let mle = random_mle::<F>(&mut rng, LOG_N);
        let p0 = random_point::<F>(&mut rng, LOG_N);
        let p1 = random_point::<F>(&mut rng, LOG_N);
        let y0 = inner_product(&mle, &tensor_expand(&p0));
        let y1 = inner_product(&mle, &tensor_expand(&p1));

        let encoding_scheme = RandomFoldableCode::new(LOG_N, INV_LOG_RATE, &mut rng);
        let oracle_skipping_arities =
            oracle_skip_by_target_increment(LOG_N, DEFAULT_ORACLE_SKIP).unwrap();

        let mut transcript = ProofTranscript::new();
        let mut prover =
            Basefold::<F, MT>::new(LOG_N, INV_LOG_RATE, NUM_FRI_QUERIES, DEFAULT_ORACLE_SKIP);
        prover
            .commit(&mle, &encoding_scheme, &mut transcript)
            .unwrap();
        let commitment = prover.initial_commitment();

        // Bind claims then sample eta (mirrors Falcon LogUp* framing).
        transcript.absorb_field_elm(y0);
        transcript.absorb_field_elm(y1);
        transcript.absorb_field_vec(&p0);
        transcript.absorb_field_vec(&p1);
        let eta = transcript.squeeze_field_elm();
        let combined = y0 + eta * y1;
        let mut q = tensor_expand(&p0);
        for (qi, &ei) in q.iter_mut().zip(tensor_expand(&p1).iter()) {
            *qi += eta * ei;
        }
        prover.setup_sumcheck(combined, mle, q);
        let proof = prover.prove(&encoding_scheme, &mut transcript).unwrap();

        let mut verifier_transcript = ProofTranscript::new();
        verifier_transcript.absorb_bytes(MT::digest_to_bytes(&commitment).as_slice());
        verifier_transcript.absorb_field_elm(y0);
        verifier_transcript.absorb_field_elm(y1);
        verifier_transcript.absorb_field_vec(&p0);
        verifier_transcript.absorb_field_vec(&p1);
        let eta_v = verifier_transcript.squeeze_field_elm();
        assert_eq!(eta_v, eta);
        verify_basefold_transparent::<F, MT>(
            &mut verifier_transcript,
            &proof,
            &commitment,
            y0 + eta_v * y1,
            |r| eq_r_eval(&p0, r) + eta_v * eq_r_eval(&p1, r),
            &encoding_scheme,
            LOG_N,
            INV_LOG_RATE,
            &oracle_skipping_arities,
            NUM_FRI_QUERIES,
            false,
        );
    }

    #[test]
    #[should_panic]
    fn test_basefold_combined_two_point_rejects_mutated_y0() {
        type F = BabyBearField;
        let mut rng = StdRng::seed_from_u64(12);
        let mle = random_mle::<F>(&mut rng, LOG_N);
        let p0 = random_point::<F>(&mut rng, LOG_N);
        let p1 = random_point::<F>(&mut rng, LOG_N);
        let y0 = inner_product(&mle, &tensor_expand(&p0));
        let y1 = inner_product(&mle, &tensor_expand(&p1));
        let encoding_scheme = RandomFoldableCode::new(LOG_N, INV_LOG_RATE, &mut rng);
        let oracle_skipping_arities =
            oracle_skip_by_target_increment(LOG_N, DEFAULT_ORACLE_SKIP).unwrap();

        let mut transcript = ProofTranscript::new();
        let mut prover =
            Basefold::<F, MT>::new(LOG_N, INV_LOG_RATE, NUM_FRI_QUERIES, DEFAULT_ORACLE_SKIP);
        prover
            .commit(&mle, &encoding_scheme, &mut transcript)
            .unwrap();
        let commitment = prover.initial_commitment();
        transcript.absorb_field_elm(y0);
        transcript.absorb_field_elm(y1);
        let eta = transcript.squeeze_field_elm();
        let mut q = tensor_expand(&p0);
        for (qi, &ei) in q.iter_mut().zip(tensor_expand(&p1).iter()) {
            *qi += eta * ei;
        }
        prover.setup_sumcheck(y0 + eta * y1, mle, q);
        let proof = prover.prove(&encoding_scheme, &mut transcript).unwrap();

        let mut verifier_transcript = ProofTranscript::new();
        verifier_transcript.absorb_bytes(MT::digest_to_bytes(&commitment).as_slice());
        verifier_transcript.absorb_field_elm(y0 + F::ONE); // mutated
        verifier_transcript.absorb_field_elm(y1);
        let eta_v = verifier_transcript.squeeze_field_elm();
        verify_basefold_transparent::<F, MT>(
            &mut verifier_transcript,
            &proof,
            &commitment,
            (y0 + F::ONE) + eta_v * y1,
            |r| eq_r_eval(&p0, r) + eta_v * eq_r_eval(&p1, r),
            &encoding_scheme,
            LOG_N,
            INV_LOG_RATE,
            &oracle_skipping_arities,
            NUM_FRI_QUERIES,
            false,
        );
    }
}
