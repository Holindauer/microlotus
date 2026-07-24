use crate::{
    core::{
        proof::{
            Proof, ProofEncodingField, ProofSizeComponent, field_slice_breakdown,
            proof_component_with_breakdown, sumcheck_round_msgs_breakdown,
        },
        proof_bytes::{ProofBytes, ProofReader, write_field, write_field_matrix, write_field_slice},
        transcript::ProofTranscript,
        utils::{Error, eq_r_eval, inner_product, tensor_expand},
    },
    field::{extension_field::ExtensionField, field::Field},
    iopp::{
        fri::oracle_skip_by_target_increment, merkle_tree::MerkleTree,
        random_foldable_codes::RandomFoldableCode,
    },
    pcs::{
        basefold::check_fri_sumcheck_consistency,
        batched_basefold::{
            BatchedBasefold, BatchedBasefoldProof, aggregate_eval_claim,
            lambda_powers_from_transcript, verify_batched_basefold_opening,
        },
        batched_microlotus::{
            BatchedMicrolotus, BatchedMicrolotusProof, verify_batched_microlotus_opening,
        },
        pcs::BatchedPCSProver,
        ring_switching::{lift_unpacked_mle_coeffs, unpack_mle},
    },
    sumcheck::{
        evaluation_sumcheck::EvalSumcheckProver,
        sumcheck::{FoldDirection, SumcheckProver, check_round_msg_quadratic},
    },
};
use std::marker::PhantomData;

/// HyperPlonk transcript schedule (prover and verifier must match exactly):
/// 1. polynomial commitments (optional, via `absorb_commitments`)
/// 2. polynomial count + evaluation points + evaluation claims
/// 3. polynomial-batching (zerocheck) challenge
/// 4. sumcheck round messages / fold challenges / terminal claims
/// 5. evals_at_a2 + shared a2 suffix
/// 6. reduced PCS opening (batched FRI; Microlotus adds s_hat_v + kappa before FRI lambda)
pub fn validate_hyperplonk_opening_dimensions<K: Field, MT: MerkleTree>(
    log_n: usize,
    eval_claims: &[K],
    eval_points: &[Vec<K>],
    unaggregated_commitments: &[MT::Digest],
) {
    let num_polynomials = eval_claims.len();
    assert!(
        num_polynomials.is_power_of_two(),
        "hyperplonk requires a power-of-two number of polynomials"
    );
    assert_eq!(
        eval_points.len(),
        num_polynomials,
        "hyperplonk eval point count mismatch"
    );
    assert_eq!(
        unaggregated_commitments.len(),
        num_polynomials,
        "hyperplonk commitment count mismatch"
    );
    for (i, point) in eval_points.iter().enumerate() {
        assert_eq!(
            point.len(),
            log_n,
            "hyperplonk eval point {i} has wrong dimension"
        );
    }
}

/// Bind every individual opening statement before sampling the HyperPlonk batching challenge.
pub fn absorb_hyperplonk_opening_statement<K: Field>(
    transcript: &mut ProofTranscript<K>,
    eval_claims: &[K],
    eval_points: &[Vec<K>],
) {
    assert_eq!(
        eval_claims.len(),
        eval_points.len(),
        "hyperplonk claim/point count mismatch"
    );
    transcript.absorb_bytes(&(eval_claims.len() as u32).to_le_bytes());
    for (claim, point) in eval_claims.iter().zip(eval_points.iter()) {
        transcript.absorb_bytes(&(point.len() as u32).to_le_bytes());
        transcript.absorb_field_vec(point);
        transcript.absorb_field_elm(*claim);
    }
}

/// Multi-open routine from Hyperplonk, described in:
/// algorithm 4: https://eprint.iacr.org/2022/1355.pdf
///
/// Enables multiple, potentially distinct mles to be opened at multiple
/// potentially distinct evaluation points. At a high leve, we represent
/// each mle eval as a constaint, and prove a zerocheck that each constraint
/// is satisfied.

/// Basefold Implementation of the multi-open routine.
pub struct HyperPlonkMultiOpenBasefold<F, K, MT, BatchedPCS>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
    BatchedPCS: BatchedPCSProver<K, MT>,
{
    s: K,
    mlecheck_prover: EvalSumcheckProver<K>,
    log_n_aggregate_mle: usize,
    _phantom: PhantomData<(BatchedPCS, F, MT)>,
}

/// Microlotus Implementation of the multi-open routine.
pub struct HyperPlonkMultiOpenMicrolotus<F, K, MT, BatchedPCS>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
    BatchedPCS: BatchedPCSProver<K, MT>,
{
    s: K,
    mlecheck_prover: EvalSumcheckProver<K>,
    log_n_aggregate_mle: usize,
    _phantom: PhantomData<(BatchedPCS, F, MT)>,
}

pub trait HyperPlonkMultiOpen<F, K, MT, BatchedPCS>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
    BatchedPCS: BatchedPCSProver<K, MT>,
{
    fn new(
        polynomials: &Vec<Vec<K>>,
        eval_points: &Vec<Vec<K>>,
        eval_claims: &Vec<K>,
        fold_direction: FoldDirection,
        transcript: &mut ProofTranscript<K>,
    ) -> Self;

    /// Proves the sumcheck for the multi-open routine.
    /// NOTE: openings must be proven after this sumcheck
    fn prove_sumcheck(
        self,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(HyperPlonkSumcheckProof<K>, Vec<K>), Error>;

    /// Verifies the sumcheck for the multi-open routine.
    /// NOTE: openings must be verified after this sumcheck
    fn verify_sumcheck(
        proof: &HyperPlonkSumcheckProof<K>,
        expected_eval_claims: &[K],
        eval_points: &[Vec<K>],
        log_n: usize,
        log_n_polys: usize,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(Vec<K>, Vec<K>, Vec<K>), Error> {
        let num_polynomials = 1 << log_n_polys;
        let n = 1 << log_n;
        let log_n_aggregate_mle = log_n + log_n_polys;

        assert_eq!(proof.round_msgs.len(), log_n_aggregate_mle);

        absorb_hyperplonk_opening_statement(transcript, expected_eval_claims, eval_points);

        let eq_eval_points: Vec<Vec<K>> = eval_points
            .iter()
            .map(|eval_point| tensor_expand(eval_point))
            .collect();

        // sample zerocheck challenges after the opening statement is fixed
        let zerocheck_challenge = transcript.squeeze_field_vector(log_n_polys);
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenge);

        // compute expected sum claim from evals
        let s = (0..num_polynomials)
            .map(|i| eq_zerocheck_challenge[i] * expected_eval_claims[i])
            .fold(K::ZERO, |acc, x| acc + x);

        // verify sumcheck
        let mut folding_challenges = Vec::with_capacity(log_n_aggregate_mle);
        let mut claim = s;

        for round_msg in &proof.round_msgs {
            transcript.absorb_field_vec(round_msg);
            let challenge = transcript.squeeze_field_elm();
            folding_challenges.push(challenge);
            claim = check_round_msg_quadratic(round_msg, claim, challenge);
        }

        // reverse because we pushed challenges in rev order
        let mut point = folding_challenges.clone();
        point.reverse();

        // reconstruct eq_constructed
        let mut eq_constructed = vec![K::ZERO; num_polynomials * n];
        for i in 0..num_polynomials {
            for b in 0..n {
                eq_constructed[b * num_polynomials + i] = eq_eval_points[i][b];
            }
        }

        // compute eq_constructed(a1 || a2)
        let eq_a1_cat_a2 = inner_product(&tensor_expand(&point), &eq_constructed);

        // check final sumcheck claim matches expected
        assert_eq!(
            proof.eq_eval_claim, eq_a1_cat_a2,
            "hyperplonk eq eval claim inconsistent"
        );
        assert_eq!(
            proof.eq_eval_claim * proof.mle_eval_claim,
            claim,
            "hyperplonk terminal sumcheck claim inconsistent"
        ); // g(a1 || a2) * eq_constructed(a1 || a2)

        transcript.absorb_field_vec(&[proof.eq_eval_claim, proof.mle_eval_claim]);

        // get a1 suffix
        let (a1, a2) = point.split_at(log_n_polys); // a1 = i prefix, a2 = b suffix
        Ok((a1.to_vec(), a2.to_vec(), eq_zerocheck_challenge))
    }

    fn prove_sumcheck_reduction_openings(
        multi_open_challenges: Vec<K>,
        polynomials: Vec<Vec<K>>,
        batched_pcs: BatchedPCS,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<BatchedPCS::Proof, Error>;
}

fn setup_hyperplonk_sumcheck<K: Field>(
    polynomials: &Vec<Vec<K>>,
    eval_points: &Vec<Vec<K>>,
    eval_claims: &Vec<K>,
    fold_direction: FoldDirection,
    transcript: &mut ProofTranscript<K>,
) -> (K, EvalSumcheckProver<K>, usize) {
    let num_polynomials = polynomials.len();
    let log_num_polynomials = num_polynomials.ilog2() as usize;
    let n = polynomials[0].len();

    // tensor expand eval points
    let eq_eval_points: Vec<Vec<K>> = eval_points
        .iter()
        .map(|eval_point| tensor_expand(eval_point))
        .collect();

    absorb_hyperplonk_opening_statement(transcript, eval_claims, eval_points);

    // sample zerocheck challenges after the opening statement is fixed
    let zerocheck_challenge = transcript.squeeze_field_vector(log_num_polynomials);
    let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenge);

    // construct aggregate mles
    let mut g_i_b = vec![K::ZERO; num_polynomials * n];
    let mut eq_constructed = vec![K::ZERO; num_polynomials * n];
    for i in 0..num_polynomials {
        for b in 0..n {
            g_i_b[b * num_polynomials + i] = polynomials[i][b] * eq_zerocheck_challenge[i];
            eq_constructed[b * num_polynomials + i] = eq_eval_points[i][b];
        }
    }

    // sum claim
    let s = (0..num_polynomials)
        .map(|i| eq_zerocheck_challenge[i] * eval_claims[i])
        .fold(K::ZERO, |acc, x| acc + x);

    debug_assert_eq!(inner_product(&g_i_b, &eq_constructed), s);

    let log_n_aggregate_mle = g_i_b.len().ilog2() as usize;
    let mlecheck_prover = EvalSumcheckProver::new(g_i_b, eq_constructed, s, fold_direction);

    (s, mlecheck_prover, log_n_aggregate_mle)
}

/// Proves the sumcheck for the multi-open routine.
/// NOTE: openings must be proven after this sumcheck
fn prove_hyperplonk_sumcheck<K: Field>(
    mut mlecheck_prover: EvalSumcheckProver<K>,
    s: K,
    log_n_aggregate_mle: usize,
    transcript: &mut ProofTranscript<K>,
) -> Result<(HyperPlonkSumcheckProof<K>, Vec<K>), Error> {
    let mut round_msgs = Vec::with_capacity(log_n_aggregate_mle);
    let mut challenges = Vec::with_capacity(log_n_aggregate_mle);
    let mut claim = s;

    // run sumcheck
    for _ in 0..log_n_aggregate_mle {
        let round_msg = mlecheck_prover.round_msg()?;
        transcript.absorb_field_vec(&round_msg);

        let challenge = transcript.squeeze_field_elm();
        claim = check_round_msg_quadratic(&round_msg, claim, challenge);
        mlecheck_prover.bind_variable(challenge)?;

        round_msgs.push(round_msg);
        challenges.push(challenge);
    }

    // write final sumcheck check to transcript
    let eval_claims = mlecheck_prover.eval_claims()?;
    transcript.absorb_field_vec(&eval_claims);

    // sumcheck eval reduction
    debug_assert_eq!(
        eval_claims[0] * eval_claims[1],
        claim,
        "hyperplonk eval claims inconsistent with terminal claim"
    );

    Ok((
        HyperPlonkSumcheckProof {
            round_msgs,
            eq_eval_claim: eval_claims[0],
            mle_eval_claim: eval_claims[1],
        },
        challenges,
    ))
}

impl<F, K, MT, BatchedPCS> HyperPlonkMultiOpen<F, K, MT, BatchedPCS>
    for HyperPlonkMultiOpenBasefold<F, K, MT, BatchedPCS>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
    BatchedPCS: BatchedPCSProver<K, MT, Proof = BatchedBasefoldProof<K, MT>>,
{
    /// Sets up the multi-open constraint mles and zerocheck. Uses batched fri
    /// (witin batched basefold) to commit and open each polynomial at its point.
    /// Assumes the transcript already contains commitments to each polynomial
    fn new(
        polynomials: &Vec<Vec<K>>,
        eval_points: &Vec<Vec<K>>,
        eval_claims: &Vec<K>,
        fold_direction: FoldDirection,
        transcript: &mut ProofTranscript<K>,
    ) -> Self {
        let (s, mlecheck_prover, log_n_aggregate_mle) = setup_hyperplonk_sumcheck(
            polynomials,
            eval_points,
            eval_claims,
            fold_direction,
            transcript,
        );

        Self {
            s,
            mlecheck_prover,
            log_n_aggregate_mle,
            _phantom: PhantomData,
        }
    }

    fn prove_sumcheck(
        self,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(HyperPlonkSumcheckProof<K>, Vec<K>), Error> {
        prove_hyperplonk_sumcheck(
            self.mlecheck_prover,
            self.s,
            self.log_n_aggregate_mle,
            transcript,
        )
    }

    /// This is a bit of a round-about way to accomplish remark 3.3 of https://eprint.iacr.org/2022/1355.pdf
    /// without a homomorphic commitment scheme using the batched fri technique from https://eprint.iacr.org/2023/1071.pdf
    /// because each of the polynomials are opened at the same point, we use a sumcheck to batch their openings
    /// then we run fri on that aggregate linear combo, relating it to the original unaggrated mles.
    ///
    /// The verifier will read the eval claims that have been written to the transcript and go on to prove them
    /// following the sumcheck final claims are checked.
    fn prove_sumcheck_reduction_openings(
        multi_open_challenges: Vec<K>,
        polynomials: Vec<Vec<K>>,
        batched_pcs: BatchedPCS,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<BatchedBasefoldProof<K, MT>, Error> {
        let n_polynomials = polynomials.len();
        let log_n_polynomials = n_polynomials.ilog2() as usize;

        // reverse because we pushed challenges in rev order
        let mut point = multi_open_challenges;
        point.reverse();

        let (_, a2) = point.split_at(log_n_polynomials);
        let eq_a2 = tensor_expand(a2);

        let evals_at_a2: Vec<K> = polynomials
            .iter()
            .map(|poly| inner_product(&eq_a2, poly))
            .collect();

        let mut batched_pcs = batched_pcs;
        batched_pcs.set_eval_point(a2.to_vec());
        batched_pcs.setup_sumcheck(evals_at_a2, polynomials, eq_a2);
        batched_pcs.prove(encoding_scheme, transcript)
    }
}

fn check_remark_3_3_consistency<K: Field>(
    a1: &[K],
    eq_zerocheck_challenge: &[K],
    evals_at_a2: &[K],
    mle_eval_claim: K,
) {
    // Here we invoke remark 3.3 of Hyperplonk regarding batch openings https://eprint.iacr.org/2022/1355.pdf
    // These are the claimed openings of the individual polynomials being opened at the a2 suffix of the multi
    // open challenges. We use them to construct the sum claim from remark 3.3 that the individual openings
    // are consistent with the overall g eval at (a1, a2)
    //
    // ! There openings openings must be proven too. Here, we just check they are consistent with the g eval at
    // (a1, a2) by checking the g' eval.
    let eq_a1 = tensor_expand(a1);

    // compute g'(a2) = \sum_{i/in 0..k} eq(<i>, a1) * eq(t, <i>) * f_i(a2)
    // this should be algebraically equivalent to g(a1 || a2) from remark 3.3
    let g_prime = (0..evals_at_a2.len()).fold(K::ZERO, |acc, i| {
        acc + eq_a1[i] * eq_zerocheck_challenge[i] * evals_at_a2[i]
    });

    // verify consistency with g(a1 || a2)
    assert_eq!(
        g_prime, mle_eval_claim,
        "hyperplonk remark 3.3 consistency failed"
    );
}

pub fn verify_hyperplonk_multi_open_basefold<F, K, MT>(
    transcript: &mut ProofTranscript<K>,
    proof: &HyperPlonkMultiOpenBasefoldProof<K, MT>,
    unaggregated_commitments: &[MT::Digest],
    expected_eval_claims: &[K],
    eval_points: &[Vec<K>],
    log_n: usize,
    inv_log_rate: usize,
    target_oracle_skip_arity: usize,
    num_fri_queries: usize,
    encoding_scheme: &RandomFoldableCode<K>,
    absorb_commitments: bool,
) where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    let log_n_polys = expected_eval_claims.len().ilog2() as usize;

    if absorb_commitments {
        for commitment in unaggregated_commitments {
            transcript.absorb_bytes(MT::digest_to_bytes(commitment).as_slice());
        }
    }

    validate_hyperplonk_opening_dimensions::<K, MT>(
        log_n,
        expected_eval_claims,
        eval_points,
        unaggregated_commitments,
    );

    // verify multi openings
    let (a1, a2, eq_zerocheck_challenge) =
        HyperPlonkMultiOpenBasefold::<F, K, MT, BatchedBasefold<K, MT>>::verify_sumcheck(
            &proof.sumcheck,
            expected_eval_claims,
            eval_points,
            log_n,
            log_n_polys,
            transcript,
        )
        .unwrap();

    assert_eq!(proof.evals_at_a2.len(), expected_eval_claims.len());
    check_remark_3_3_consistency(
        &a1,
        &eq_zerocheck_challenge,
        &proof.evals_at_a2,
        proof.sumcheck.mle_eval_claim,
    );

    transcript.absorb_field_vec(&proof.evals_at_a2);
    transcript.absorb_field_vec(&a2);

    // verify batched basefold openings
    let lambda_powers =
        lambda_powers_from_transcript(transcript, expected_eval_claims.len());
    let expected_aggregate_eval_claim =
        aggregate_eval_claim(&lambda_powers, &proof.evals_at_a2);
    let initial_aggregate_commitment = proof.batched.batched_fri.aggregate_merkle_proofs[0]
        .root()
        .clone();
    transcript.absorb_bytes(
        MT::digest_to_bytes(&initial_aggregate_commitment).as_slice(),
    );

    let oracle_skipping_arities =
        oracle_skip_by_target_increment(log_n, target_oracle_skip_arity).unwrap();

    let (running_claim, fold_challenges) = verify_batched_basefold_opening(
        transcript,
        &proof.batched,
        expected_aggregate_eval_claim,
        unaggregated_commitments,
        &lambda_powers,
        encoding_scheme,
        log_n,
        inv_log_rate,
        &oracle_skipping_arities,
        num_fri_queries,
        expected_eval_claims.len(),
    );

    // fri folds high to low atm so we need to reverse the challenges
    let mut challenges_rev = fold_challenges;
    challenges_rev.reverse();
    let eq_at_r = eq_r_eval(&a2, &challenges_rev);
    check_fri_sumcheck_consistency(
        proof.batched.batched_fri.final_oracle,
        running_claim,
        eq_at_r,
    );
}

impl<F, K, MT, BatchedPCS> HyperPlonkMultiOpen<F, K, MT, BatchedPCS>
    for HyperPlonkMultiOpenMicrolotus<F, K, MT, BatchedPCS>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
    BatchedPCS: BatchedPCSProver<K, MT, Proof = BatchedMicrolotusProof<K, MT>>,
{
    /// Sets up the multi-open constraint mles and zerocheck. Uses batched fri
    /// (witin batched basefold) to commit and open each polynomial at its point.
    /// Assumes the transcript already contains commitments to each polynomial
    fn new(
        polynomials: &Vec<Vec<K>>,
        eval_points: &Vec<Vec<K>>,
        eval_claims: &Vec<K>,
        fold_direction: FoldDirection,
        transcript: &mut ProofTranscript<K>,
    ) -> Self {
        let (s, mlecheck_prover, log_n_aggregate_mle) = setup_hyperplonk_sumcheck(
            polynomials,
            eval_points,
            eval_claims,
            fold_direction,
            transcript,
        );

        Self {
            s,
            mlecheck_prover,
            log_n_aggregate_mle,
            _phantom: PhantomData,
        }
    }

    fn prove_sumcheck(
        self,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(HyperPlonkSumcheckProof<K>, Vec<K>), Error> {
        prove_hyperplonk_sumcheck(
            self.mlecheck_prover,
            self.s,
            self.log_n_aggregate_mle,
            transcript,
        )
    }

    /// This is a bit of a round-about way to accomplish remark 3.3 of https://eprint.iacr.org/2022/1355.pdf
    /// without a homomorphic commitment scheme using the batched fri technique from https://eprint.iacr.org/2023/1071.pdf
    /// because each of the polynomials are opened at the same point, we use a sumcheck to batch their openings
    /// then we run fri on that aggregate linear combo, relating it to the original unaggrated mles.
    ///
    /// The verifier will read the eval claims that have been written to the transcript and go on to prove them
    /// following the sumcheck final claims are checked.
    fn prove_sumcheck_reduction_openings(
        multi_open_challenges: Vec<K>,
        packed_polynomials: Vec<Vec<K>>,
        mut batched_pcs: BatchedPCS,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<BatchedMicrolotusProof<K, MT>, Error> {
        let unpacked_polynomials: Vec<Vec<F>> = packed_polynomials
            .iter()
            .map(|mle| unpack_mle::<F, K>(mle))
            .collect();
        let lifted_polynomials: Vec<Vec<K>> = unpacked_polynomials
            .iter()
            .map(|poly| lift_unpacked_mle_coeffs::<F, K>(poly))
            .collect();

        let n_polynomials = lifted_polynomials.len();
        let log_n_polynomials = n_polynomials.ilog2() as usize;

        // reverse because we pushed challenges in rev order
        let mut point = multi_open_challenges;
        point.reverse();

        let (_, a2) = point.split_at(log_n_polynomials);
        let eq_a2 = tensor_expand(a2);

        // Evaluate using base field mles
        let evals_at_a2: Vec<K> = lifted_polynomials
            .iter()
            .map(|poly| inner_product(&eq_a2, poly))
            .collect();

        // setup batched microlotus proof
        batched_pcs.set_eval_claims(evals_at_a2);
        batched_pcs.set_eval_point(a2.to_vec());
        batched_pcs.set_mles(packed_polynomials);

        batched_pcs.prove(encoding_scheme, transcript)
    }
}

pub fn verify_hyperplonk_multi_open_microlotus<F, K, MT>(
    transcript: &mut ProofTranscript<K>,
    proof: &HyperPlonkMultiOpenMicrolotusProof<K, MT>,
    unaggregated_commitments: &[MT::Digest],
    expected_eval_claims: &[K],
    eval_points: &[Vec<K>],
    small_field_log_n: usize,
    inv_log_rate: usize,
    target_oracle_skip_arity: usize,
    num_fri_queries: usize,
    encoding_scheme: &RandomFoldableCode<K>,
    absorb_commitments: bool,
) where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    let log_n_polys = expected_eval_claims.len().ilog2() as usize;

    if absorb_commitments {
        for commitment in unaggregated_commitments {
            transcript.absorb_bytes(MT::digest_to_bytes(commitment).as_slice());
        }
    }

    validate_hyperplonk_opening_dimensions::<K, MT>(
        small_field_log_n,
        expected_eval_claims,
        eval_points,
        unaggregated_commitments,
    );

    // verify multi openings
    let (a1, a2, eq_zerocheck_challenge) =
        HyperPlonkMultiOpenMicrolotus::<F, K, MT, BatchedMicrolotus<F, K, MT>>::verify_sumcheck(
            &proof.sumcheck,
            expected_eval_claims,
            eval_points,
            small_field_log_n,
            log_n_polys,
            transcript,
        )
        .unwrap();

    assert_eq!(proof.evals_at_a2.len(), expected_eval_claims.len());
    check_remark_3_3_consistency(
        &a1,
        &eq_zerocheck_challenge,
        &proof.evals_at_a2,
        proof.sumcheck.mle_eval_claim,
    );

    // verify eval claims and point from the reduction proof
    verify_batched_microlotus_opening::<F, K, MT>(
        transcript,
        &proof.batched,
        &proof.evals_at_a2,
        &a2,
        unaggregated_commitments,
        encoding_scheme,
        small_field_log_n,
        inv_log_rate,
        target_oracle_skip_arity,
        num_fri_queries,
    );
}

#[derive(Clone)]
pub struct HyperPlonkSumcheckProof<F: Field> {
    pub round_msgs: Vec<Vec<F>>,
    pub eq_eval_claim: F,
    pub mle_eval_claim: F,
}

#[derive(Clone)]
pub struct HyperPlonkMultiOpenBasefoldProof<K: Field, MT: MerkleTree> {
    pub sumcheck: HyperPlonkSumcheckProof<K>,
    pub evals_at_a2: Vec<K>,
    pub batched: BatchedBasefoldProof<K, MT>,
}

#[derive(Clone)]
pub struct HyperPlonkMultiOpenMicrolotusProof<K: Field, MT: MerkleTree> {
    pub sumcheck: HyperPlonkSumcheckProof<K>,
    pub evals_at_a2: Vec<K>,
    pub batched: BatchedMicrolotusProof<K, MT>,
}

impl<K: Field> ProofBytes for HyperPlonkSumcheckProof<K> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        write_field_matrix(out, &self.round_msgs);
        write_field(out, self.eq_eval_claim);
        write_field(out, self.mle_eval_claim);
    }
}

impl<K: Field + ProofEncodingField> Proof for HyperPlonkSumcheckProof<K> {
    crate::impl_proof_field_encoding!(K);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        Ok(Self {
            round_msgs: reader.read_field_matrix()?,
            eq_eval_claim: reader.read_field()?,
            mle_eval_claim: reader.read_field()?,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        vec![
            sumcheck_round_msgs_breakdown::<K>("hyperplonk multi-open sumcheck", &self.round_msgs),
            crate::core::proof::field_elements_breakdown::<K>("terminal eval claims (eq, mle)", 2),
        ]
    }
}

impl<K: Field, MT: MerkleTree> ProofBytes for HyperPlonkMultiOpenBasefoldProof<K, MT> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        self.sumcheck.write_proof(out);
        write_field_slice(out, &self.evals_at_a2);
        self.batched.write_proof(out);
    }
}

impl<K: Field + ProofEncodingField, MT: MerkleTree> Proof for HyperPlonkMultiOpenBasefoldProof<K, MT> {
    crate::impl_proof_field_encoding!(K);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        Ok(Self {
            sumcheck: HyperPlonkSumcheckProof::read_from(reader)?,
            evals_at_a2: reader.read_field_slice()?,
            batched: BatchedBasefoldProof::read_from(reader)?,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        vec![
            proof_component_with_breakdown("sumcheck", &self.sumcheck),
            field_slice_breakdown::<K>("evals_at_a2 (tensor side)", &self.evals_at_a2),
            proof_component_with_breakdown("batched PCS reduction", &self.batched),
        ]
    }
}

impl<K: Field, MT: MerkleTree> ProofBytes for HyperPlonkMultiOpenMicrolotusProof<K, MT> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        self.sumcheck.write_proof(out);
        write_field_slice(out, &self.evals_at_a2);
        self.batched.write_proof(out);
    }
}

impl<K: Field + ProofEncodingField, MT: MerkleTree> Proof for HyperPlonkMultiOpenMicrolotusProof<K, MT> {
    crate::impl_proof_field_encoding!(K);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        Ok(Self {
            sumcheck: HyperPlonkSumcheckProof::read_from(reader)?,
            evals_at_a2: reader.read_field_slice()?,
            batched: BatchedMicrolotusProof::read_from(reader)?,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        vec![
            proof_component_with_breakdown("sumcheck", &self.sumcheck),
            field_slice_breakdown::<K>("evals_at_a2 (tensor side)", &self.evals_at_a2),
            proof_component_with_breakdown("batched PCS reduction", &self.batched),
        ]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            test_utils::random_mle,
            utils::{inner_product, tensor_expand},
        },
        field::{
            extension_field::ExtensionField, fermat::Fp257, field::Field,
            trinomial_tower::TrinomialTower16,
        },
        iopp::{fri::DEFAULT_ORACLE_SKIP, merkle_tree::MerkleTreeKeccak},
        pcs::{
            batched_basefold::BatchedBasefold,
            batched_microlotus::BatchedMicrolotus,
            pcs::BatchedPCSProver,
            ring_switching::{lift_unpacked_mle_coeffs, pack_mle},
        },
    };
    use rand::{SeedableRng, rngs::StdRng};

    const LOG_NUM_POLYNOMIALS: usize = 2;
    const NUM_POLYNOMIALS: usize = 1 << LOG_NUM_POLYNOMIALS;
    const LOG_N: usize = 8;
    const N: usize = 1 << LOG_N;
    const INV_LOG_RATE: usize = 1;
    const NUM_FRI_QUERIES: usize = 10;

    type F = Fp257;
    type K = TrinomialTower16<F>;
    type MT = MerkleTreeKeccak;

    // multi open input setup
    fn setup_inputs<F: Field>() -> (Vec<Vec<F>>, Vec<Vec<F>>, Vec<Vec<F>>, Vec<F>) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let polynomials: Vec<Vec<F>> = (0..NUM_POLYNOMIALS)
            .map(|_| random_mle::<F>(&mut rng, LOG_N))
            .collect();

        let eval_points: Vec<Vec<F>> = (0..NUM_POLYNOMIALS)
            .map(|_| (0..LOG_N).map(|_| F::random(&mut rng)).collect())
            .collect();

        let eq_eval_points: Vec<Vec<F>> = eval_points
            .iter()
            .map(|eval_point| tensor_expand(eval_point))
            .collect();

        let eval_claims: Vec<F> = eq_eval_points
            .iter()
            .enumerate()
            .map(|(i, eq_eval_point)| inner_product(eq_eval_point, &polynomials[i]))
            .collect();

        (polynomials, eval_points, eq_eval_points, eval_claims)
    }

    fn hyperplonk_evals_at_a2<K: Field>(
        multi_open_challenges: &[K],
        polynomials: &[Vec<K>],
    ) -> (Vec<K>, Vec<K>) {
        let log_n_polynomials = polynomials.len().ilog2() as usize;
        let mut point = multi_open_challenges.to_vec();
        point.reverse();
        let (_, a2) = point.split_at(log_n_polynomials);
        let eq_a2 = tensor_expand(a2);
        let evals_at_a2 = polynomials
            .iter()
            .map(|poly| inner_product(&eq_a2, poly))
            .collect();
        (evals_at_a2, a2.to_vec())
    }

    fn run_multi_open_basefold_non_interactive(valid_proof: bool) {
        let (polynomials, eval_points, _, eval_claims) = setup_inputs::<F>();

        let lifted_polynomials: Vec<Vec<K>> = polynomials
            .iter()
            .map(|poly| poly.iter().map(|&x| K::lift(x)).collect())
            .collect();
        let lifted_eval_points: Vec<Vec<K>> = eval_points
            .iter()
            .map(|pt| pt.iter().map(|&x| K::lift(x)).collect())
            .collect();
        let mut lifted_eval_claims: Vec<K> = eval_claims.iter().map(|&x| K::lift(x)).collect();

        // if the claim is invalid, corrupt an eval claim
        if !valid_proof {
            lifted_eval_claims[0] += K::ONE;
        }

        let mut rng = StdRng::seed_from_u64(0u64);

        // setup
        let mut transcript = ProofTranscript::<K>::new();
        let fold_direction = FoldDirection::HighToLow;
        let encoding_scheme = RandomFoldableCode::new(LOG_N, INV_LOG_RATE, &mut rng);

        // commit to each polynomial separely w/ batched basefold
        let mut batched_pcs = BatchedBasefold::<K, MT>::new(
            LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
        );

        // commit to each polynomial using batched fri
        batched_pcs
            .commit(&lifted_polynomials, &encoding_scheme, &mut transcript)
            .unwrap();
        let unaggregated_commitments = batched_pcs.unaggregated_commitments();

        // setup multi open prover
        let hyperplonk_multi_open =
            HyperPlonkMultiOpenBasefold::<F, K, MT, BatchedBasefold<K, MT>>::new(
                &lifted_polynomials,
                &lifted_eval_points,
                &lifted_eval_claims,
                fold_direction,
                &mut transcript,
            );

        // prove multi open sumcheck
        let (sumcheck, multi_open_challenges) = hyperplonk_multi_open
            .prove_sumcheck(&mut transcript)
            .unwrap();

        let (evals_at_a2, _) = hyperplonk_evals_at_a2(&multi_open_challenges, &lifted_polynomials);

        // prove sumcheck eval reduction
        let batched = HyperPlonkMultiOpenBasefold::prove_sumcheck_reduction_openings(
            multi_open_challenges,
            lifted_polynomials,
            batched_pcs,
            &encoding_scheme,
            &mut transcript,
        )
        .unwrap();

        let proof = HyperPlonkMultiOpenBasefoldProof {
            sumcheck,
            evals_at_a2,
            batched,
        };

        let mut verifier_transcript = ProofTranscript::<K>::new();
        verify_hyperplonk_multi_open_basefold::<F, K, MT>(
            &mut verifier_transcript,
            &proof,
            &unaggregated_commitments,
            &lifted_eval_claims,
            &lifted_eval_points,
            LOG_N,
            INV_LOG_RATE,
            DEFAULT_ORACLE_SKIP,
            NUM_FRI_QUERIES,
            &encoding_scheme,
            true,
        );
    }

    fn run_multi_open_microlotus_non_interactive(valid_proof: bool) {
        // over the base field
        let (polynomials, eval_points, _, mut eval_claims) = setup_inputs::<F>();

        // if the claim is invalid, corrupt an eval claim
        if !valid_proof {
            eval_claims[0] = eval_claims[0] + F::ONE;
        }

        let packed_polynomials: Vec<Vec<K>> = polynomials
            .iter()
            .map(|poly| pack_mle::<F, K>(poly))
            .collect();

        let lifted_polynomials: Vec<Vec<K>> = polynomials
            .iter()
            .map(|poly| lift_unpacked_mle_coeffs::<F, K>(poly))
            .collect();

        let lifted_eval_points: Vec<Vec<K>> = eval_points
            .iter()
            .map(|pt| pt.iter().map(|&x| K::lift(x)).collect())
            .collect();

        let lifted_eval_claims: Vec<K> = eval_claims.iter().map(|&x| K::lift(x)).collect();

        // setup
        let mut rng = StdRng::seed_from_u64(0u64);
        let mut transcript = ProofTranscript::<K>::new();
        let fold_direction = FoldDirection::HighToLow;
        let encoding_scheme = RandomFoldableCode::new(LOG_N, INV_LOG_RATE, &mut rng);

        // commit to each polynomial separely w/ batched basefold
        let mut batched_pcs = BatchedMicrolotus::<F, K, MT>::new(
            LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
        );

        // commit to each polynomial using batched fri
        batched_pcs
            .commit(&packed_polynomials, &encoding_scheme, &mut transcript)
            .unwrap();
        let unaggregated_commitments = batched_pcs.unaggregated_commitments();

        // setup multi open prover
        let hyperplonk_multi_open =
            HyperPlonkMultiOpenMicrolotus::<F, K, MT, BatchedMicrolotus<F, K, MT>>::new(
                &lifted_polynomials,
                &lifted_eval_points,
                &lifted_eval_claims,
                fold_direction,
                &mut transcript,
            );

        // prove multi open sumcheck
        let (sumcheck, multi_open_challenges) = hyperplonk_multi_open
            .prove_sumcheck(&mut transcript)
            .unwrap();

        let (evals_at_a2, _) = hyperplonk_evals_at_a2(&multi_open_challenges, &lifted_polynomials);

        // prove sumcheck eval reduction
        let batched = HyperPlonkMultiOpenMicrolotus::prove_sumcheck_reduction_openings(
            multi_open_challenges,
            packed_polynomials,
            batched_pcs,
            &encoding_scheme,
            &mut transcript,
        )
        .unwrap();

        let proof = HyperPlonkMultiOpenMicrolotusProof {
            sumcheck,
            evals_at_a2,
            batched,
        };

        let mut verifier_transcript = ProofTranscript::<K>::new();
        verify_hyperplonk_multi_open_microlotus::<F, K, MT>(
            &mut verifier_transcript,
            &proof,
            &unaggregated_commitments,
            &lifted_eval_claims,
            &lifted_eval_points,
            LOG_N,
            INV_LOG_RATE,
            DEFAULT_ORACLE_SKIP,
            NUM_FRI_QUERIES,
            &encoding_scheme,
            true,
        );
    }

    #[test]
    fn test_multi_open_basefold_non_interactive_valid() {
        run_multi_open_basefold_non_interactive(true);
    }

    #[test]
    #[should_panic]
    fn test_multi_open_basefold_non_interactive_invalid() {
        run_multi_open_basefold_non_interactive(false);
    }

    #[test]
    fn test_multi_open_microlotus_non_interactive_valid() {
        run_multi_open_microlotus_non_interactive(true);
    }

    #[test]
    #[should_panic]
    fn test_multi_open_microlotus_non_interactive_invalid() {
        run_multi_open_microlotus_non_interactive(false);
    }

    #[test]
    fn test_hyperplonk_multi_open_sumcheck_identity() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let (polynomials, _, eq_eval_points, eval_claims) = setup_inputs();

        let zerocheck_challenge = (0..NUM_POLYNOMIALS)
            .map(|_| K::random(&mut rng))
            .collect::<Vec<K>>();
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenge);

        let mut sum = K::ZERO;
        for i in 0..NUM_POLYNOMIALS {
            let eq_zerocheck_challenge_i = eq_zerocheck_challenge[i];

            let mut inner_sum = K::ZERO;
            for b in 0..N {
                inner_sum += polynomials[i][b] * eq_eval_points[i][b];
            }

            sum += (inner_sum - eval_claims[i]) * eq_zerocheck_challenge_i;
        }

        assert_eq!(sum, K::ZERO);
    }

    #[test]
    fn test_hyperplonk_multi_open_arithmetized_sumcheck_identity() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let (polynomials, _, eq_eval_points, eval_claims) = setup_inputs();

        let zerocheck_challenge = (0..LOG_NUM_POLYNOMIALS)
            .map(|_| K::random(&mut rng))
            .collect::<Vec<K>>();
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenge);

        let mut g_i_b = vec![vec![K::ZERO; N]; NUM_POLYNOMIALS];
        for i in 0..NUM_POLYNOMIALS {
            for b in 0..N {
                g_i_b[i][b] = polynomials[i][b] * eq_zerocheck_challenge[i];
            }
        }

        let s = (0..NUM_POLYNOMIALS)
            .map(|i| eq_zerocheck_challenge[i] * eval_claims[i])
            .fold(K::ZERO, |acc, x| acc + x);

        let mut eq_constructed = vec![K::ZERO; NUM_POLYNOMIALS * N];
        for i in 0..NUM_POLYNOMIALS {
            for b in 0..N {
                eq_constructed[b * NUM_POLYNOMIALS + i] = eq_eval_points[i][b];
            }
        }

        let mut g_i_b_flat = vec![K::ZERO; NUM_POLYNOMIALS * N];
        for i in 0..NUM_POLYNOMIALS {
            for b in 0..N {
                g_i_b_flat[b * NUM_POLYNOMIALS + i] = g_i_b[i][b];
            }
        }

        assert_eq!(inner_product(&g_i_b_flat, &eq_constructed), s);
    }
}
