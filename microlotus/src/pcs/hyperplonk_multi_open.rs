use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, eq_r_eval, inner_product, tensor_expand},
    },
    field::{extension_field::ExtensionField, field::Field},
    iopp::{
        fri::oracle_skip_by_target_increment,
        merkle_tree::MerkleTree,
        random_foldable_codes::RandomFoldableCode,
    },
    pcs::{
        batched_basefold::{
            BatchedBasefold, BatchedBasefoldProof, aggregate_eval_claim,
            lambda_powers_from_transcript, verify_batched_basefold_opening,
        },
        batched_microlotus::{
            BatchedMicrolotus, BatchedMicrolotusProof, verify_batched_microlotus_opening,
        },
        basefold::check_fri_sumcheck_consistency,
        pcs::BatchedPCSProver,
        ring_switching::{lift_unpacked_mle_coeffs, unpack_mle},
    },
    sumcheck::{
        evaluation_sumcheck::EvalSumcheckProver,
        sumcheck::{FoldDirection, SumcheckProver, check_round_msg_quadratic},
    },
};
use std::marker::PhantomData;

/// Multi-open routine from Hyperplonk, described in:
/// algorithm 4: https://eprint.iacr.org/2022/1355.pdf
///
/// Enables multiple, potentially distinct mles to be opened at multiple
/// potentially distinct evaluation points. At a high leve, we represent
/// each mle eval as a constaint, and prove a zerocheck that each constraint
/// is satisfied.

#[derive(Clone)]
pub struct HyperPlonkMultiOpenSumcheckProof<K: Field> {
    pub round_msgs: Vec<Vec<K>>,
    pub final_msg: Vec<K>,
}

#[derive(Clone)]
pub struct HyperPlonkMultiOpenBasefoldProof<K: Field, MT: MerkleTree> {
    pub sumcheck: HyperPlonkMultiOpenSumcheckProof<K>,
    pub evals_at_a2: Vec<K>,
    pub batched: BatchedBasefoldProof<K, MT>,
}

#[derive(Clone)]
pub struct HyperPlonkMultiOpenMicrolotusProof<K: Field, MT: MerkleTree> {
    pub sumcheck: HyperPlonkMultiOpenSumcheckProof<K>,
    pub evals_at_a2: Vec<K>,
    pub batched: BatchedMicrolotusProof<K, MT>,
}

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
    ) -> Result<(K, Vec<K>, HyperPlonkMultiOpenSumcheckProof<K>), Error>;

    /// Verifies the sumcheck for the multi-open routine.
    /// NOTE: openings must be verified after this sumcheck
    fn verify_sumcheck(
        eval_claims: &Vec<K>,
        eq_eval_points: &Vec<Vec<K>>,
        log_n: usize,
        log_n_polys: usize,
        sumcheck: &HyperPlonkMultiOpenSumcheckProof<K>,
        evals_at_a2: &[K],
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(Vec<K>, Vec<K>), Error> {
        let num_polynomials = 1 << log_n_polys;
        let n = 1 << log_n;
        let log_n_aggregate_mle = log_n + log_n_polys;

        // sample zerocheck challenges
        let zerocheck_challenge = transcript.squeeze_field_vector(log_n_polys);
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenge);

        // compute expected sum claim from evals
        let s = (0..num_polynomials)
            .map(|i| eq_zerocheck_challenge[i] * eval_claims[i])
            .fold(K::ZERO, |acc, x| acc + x);

        // verify sumcheck
        let mut folding_challenges = Vec::with_capacity(log_n_aggregate_mle);
        let mut claim = s;
        for i in 0..log_n_aggregate_mle {
            transcript.absorb_field_vec(&sumcheck.round_msgs[i]);
            folding_challenges.push(transcript.squeeze_field_elm());
            claim = check_round_msg_quadratic(
                &sumcheck.round_msgs[i],
                claim,
                folding_challenges[i],
            );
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
        let eq_a1_cat_a2 = tensor_expand(&point);
        let eq_constructed_a1_cat_a2 = inner_product(&eq_a1_cat_a2, &eq_constructed);

        // check final sumcheck claim matches expected
        transcript.absorb_field_vec(&sumcheck.final_msg);
        let final_claim = sumcheck.final_msg[0] * eq_constructed_a1_cat_a2; // g(a1 || a2) * eq_constructed(a1 || a2)
        assert_eq!(final_claim, claim);

        // Here we invoke remark 3.3 of Hyperplonk regarding batch openings https://eprint.iacr.org/2022/1355.pdf
        // These are the claimed openings of the individual polynomials being opened at the a2 suffix of the multi
        // open challenges. We use them to construct the sum claim from remark 3.3 that the individual openings
        // are consistent with the overall g eval at (a1, a2)
        //
        // ! There openings openings must be proven too. Here, we just check they are consistent with the g eval at
        // (a1, a2) by checking the g' eval.

        // get a1 suffix
        let (a1, a2) = point.split_at(log_n_polys); // a1 = i prefix, a2 = b suffix
        let eq_a1 = tensor_expand(a1);

        // compute g'(a2) = \sum_{i/in 0..k} eq(<i>, a1) * eq(t, <i>) * f_i(a2)
        // this should be algebraically equivalent to g(a1 || a2) from remark 3.3
        let mut g_prime = K::ZERO;
        for i in 0..(1 << log_n_polys) {
            g_prime += eq_a1[i] * eq_zerocheck_challenge[i] * evals_at_a2[i];
        }

        // verify consistency with g(a1 || a2)
        assert_eq!(g_prime, sumcheck.final_msg[0]);

        Ok((a1.to_vec(), a2.to_vec()))
    }

    fn prove_sumcheck_reduction_openings(
        multi_open_challenges: Vec<K>,
        polynomials: Vec<Vec<K>>,
        batched_pcs: BatchedPCS,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(Vec<K>, Vec<K>, BatchedPCS::Proof), Error>;

    fn verify(
        unaggregated_poly_commitments: &[MT::Digest],
        eval_claims: &Vec<K>,
        eval_points: &Vec<Vec<K>>,
        n_polys: usize,
        log_n: usize,
        inv_log_rate: usize,
        num_fri_queries: usize,
        target_oracle_skip_arity: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        sumcheck: &HyperPlonkMultiOpenSumcheckProof<K>,
        evals_at_a2: &[K],
        batched_proof: &BatchedPCS::Proof,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(), Error>;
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
        let num_polynomials = polynomials.len();
        let log_num_polynomials = num_polynomials.ilog2() as usize;
        let n = polynomials[0].len();

        // tensor expand eval points
        let eq_eval_points: Vec<Vec<K>> = eval_points
            .iter()
            .map(|eval_point| tensor_expand(eval_point))
            .collect();

        // sample zerocheck challenges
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

        // MultiOpen::new(polynomials, eval_points, eval_claims, fold_direction, transcript)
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
    ) -> Result<(K, Vec<K>, HyperPlonkMultiOpenSumcheckProof<K>), Error> {
        prove_sumcheck::<F, K, MT, BatchedPCS, Self>(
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
    ) -> Result<(Vec<K>, Vec<K>, BatchedPCS::Proof), Error> {
        let n_polynomials = polynomials.len();
        let log_n_polynomials = n_polynomials.ilog2() as usize;

        // reverse because we pushed challenges in rev order
        let mut point = multi_open_challenges.clone();
        point.reverse();

        let (_, a2) = point.split_at(log_n_polynomials);
        let eq_a2 = tensor_expand(a2);

        let evals_at_a2: Vec<K> = (0..n_polynomials)
            .map(|i| inner_product(&eq_a2, &polynomials[i]))
            .collect();

        let mut batched_pcs = batched_pcs;
        batched_pcs.set_eval_point(a2.to_vec());
        batched_pcs.setup_sumcheck(evals_at_a2.clone(), polynomials, eq_a2.clone());
        let batched = batched_pcs.prove(&encoding_scheme, transcript)?;

        Ok((a2.to_vec(), evals_at_a2, batched))
    }

    fn verify(
        unaggregated_poly_commitments: &[MT::Digest],
        eval_claims: &Vec<K>,
        eval_points: &Vec<Vec<K>>,
        n_polys: usize,
        log_n: usize,
        inv_log_rate: usize,
        num_fri_queries: usize,
        target_oracle_skip_arity: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        sumcheck: &HyperPlonkMultiOpenSumcheckProof<K>,
        evals_at_a2: &[K],
        batched_proof: &BatchedPCS::Proof,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(), Error> {
        let log_n_polys = n_polys.ilog2() as usize;

        let eq_eval_points: Vec<Vec<K>> = eval_points
            .iter()
            .map(|eval_point| tensor_expand(eval_point))
            .collect();

        // verify multi openings
        let (_, a2) =
            HyperPlonkMultiOpenBasefold::<F, K, MT, BatchedBasefold<K, MT>>::verify_sumcheck(
                &eval_claims,
                &eq_eval_points,
                log_n,
                log_n_polys,
                sumcheck,
                evals_at_a2,
                transcript,
            )
            .unwrap();

        transcript.absorb_field_vec(evals_at_a2);
        transcript.absorb_field_vec(&a2);

        let lambda_powers = lambda_powers_from_transcript(transcript, evals_at_a2.len());
        let expected_aggregate_eval_claim = aggregate_eval_claim(&lambda_powers, evals_at_a2);

        let initial_aggregate_commitment = batched_proof.batched_fri.aggregate_merkle_proofs[0]
            .root()
            .clone();
        transcript.absorb_bytes(MT::digest_to_bytes(&initial_aggregate_commitment).as_slice());

        let oracle_skipping_arities =
            oracle_skip_by_target_increment(log_n, target_oracle_skip_arity).unwrap();

        let (running_claim, fold_challenges) = verify_batched_basefold_opening(
            transcript,
            batched_proof,
            expected_aggregate_eval_claim,
            unaggregated_poly_commitments,
            &lambda_powers,
            encoding_scheme,
            log_n,
            inv_log_rate,
            &oracle_skipping_arities,
            num_fri_queries,
            evals_at_a2.len(),
        );

        let mut challenges_in_variable_order = fold_challenges;
        challenges_in_variable_order.reverse();
        let eq_at_r = eq_r_eval(&a2, &challenges_in_variable_order);
        check_fri_sumcheck_consistency(
            batched_proof.batched_fri.final_oracle,
            running_claim,
            eq_at_r,
        );
        Ok(())
    }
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
        let num_polynomials = polynomials.len();
        let log_num_polynomials = num_polynomials.ilog2() as usize;
        let n = polynomials[0].len();

        // tensor expand eval points
        let eq_eval_points: Vec<Vec<K>> = eval_points
            .iter()
            .map(|eval_point| tensor_expand(eval_point))
            .collect();

        // sample zerocheck challenges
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

        // MultiOpen::new(polynomials, eval_points, eval_claims, fold_direction, transcript)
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
    ) -> Result<(K, Vec<K>, HyperPlonkMultiOpenSumcheckProof<K>), Error> {
        prove_sumcheck::<F, K, MT, BatchedPCS, Self>(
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
    ) -> Result<(Vec<K>, Vec<K>, BatchedPCS::Proof), Error> {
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
        let mut point = multi_open_challenges.to_vec();
        point.reverse();

        let (_, a2) = point.split_at(log_n_polynomials);
        let eq_a2 = tensor_expand(a2);

        // Evaluate using base field mles
        let evals_at_a2: Vec<K> = (0..n_polynomials)
            .map(|i| inner_product(&eq_a2, &lifted_polynomials[i]))
            .collect();

        // setup batched microlotus proof
        batched_pcs.set_eval_claims(evals_at_a2.clone());
        batched_pcs.set_eval_point(a2.to_vec());
        batched_pcs.set_mles(packed_polynomials);

        let batched = batched_pcs.prove(&encoding_scheme, transcript)?;

        Ok((a2.to_vec(), evals_at_a2, batched))
    }

    fn verify(
        unaggregated_poly_commitments: &[MT::Digest],
        eval_claims: &Vec<K>,
        eval_points: &Vec<Vec<K>>,
        n_polys: usize,
        log_n: usize,
        inv_log_rate: usize,
        num_fri_queries: usize,
        target_oracle_skip_arity: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        sumcheck: &HyperPlonkMultiOpenSumcheckProof<K>,
        evals_at_a2: &[K],
        batched_proof: &BatchedPCS::Proof,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(), Error> {
        let log_n_polys = n_polys.ilog2() as usize;

        let eq_eval_points: Vec<Vec<K>> = eval_points
            .iter()
            .map(|eval_point| tensor_expand(eval_point))
            .collect();

        // verify multi openings
        let (_, a2) = HyperPlonkMultiOpenMicrolotus::<
            F,
            K,
            MT,
            BatchedMicrolotus<F, K, MT>,
        >::verify_sumcheck(
            &eval_claims,
            &eq_eval_points,
            log_n,
            log_n_polys,
            sumcheck,
            evals_at_a2,
            transcript,
        )
        .unwrap();

        verify_batched_microlotus_opening::<F, K, MT>(
            transcript,
            batched_proof,
            evals_at_a2,
            &a2,
            unaggregated_poly_commitments,
            encoding_scheme,
            log_n,
            inv_log_rate,
            target_oracle_skip_arity,
            num_fri_queries,
        );

        Ok(())
    }
}

/// Proves the sumcheck for the multi-open routine.
/// NOTE: openings must be proven after this sumcheck
fn prove_sumcheck<F, K, MT, BatchedPCS, MultiOpen>(
    mlecheck_prover: EvalSumcheckProver<K>,
    s: K,
    log_n_aggregate_mle: usize,
    transcript: &mut ProofTranscript<K>,
) -> Result<(K, Vec<K>, HyperPlonkMultiOpenSumcheckProof<K>), Error>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
    BatchedPCS: BatchedPCSProver<K, MT>,
    MultiOpen: HyperPlonkMultiOpen<F, K, MT, BatchedPCS>,
{
    let mut mlecheck_prover = mlecheck_prover;
    let mut challenges = Vec::with_capacity(log_n_aggregate_mle);
    let mut round_msgs = Vec::with_capacity(log_n_aggregate_mle);

    // run sumcheck
    let mut claim = s;
    for i in 0..log_n_aggregate_mle {
        let g = mlecheck_prover.round_msg().unwrap();
        transcript.absorb_field_vec(&g);
        round_msgs.push(g);

        challenges.push(transcript.squeeze_field_elm());
        claim = check_round_msg_quadratic(&round_msgs[i], claim, challenges[i]);

        mlecheck_prover.bind_variable(challenges[i]).unwrap();
    }

    // write final sumcheck check to transcript
    // EvalSumcheckProver returns [eq_constructed(r), g(r)]; store as [g, eq]
    // so verify can treat final_msg[0] as g(a1 || a2).
    let eval_claims = mlecheck_prover.eval_claims().unwrap();
    let final_msg = vec![eval_claims[1], eval_claims[0]];
    transcript.absorb_field_vec(&final_msg);

    // sumcheck eval reduction
    let final_claim = final_msg[0] * final_msg[1];
    debug_assert_eq!(final_claim, claim);

    Ok((
        final_claim,
        challenges,
        HyperPlonkMultiOpenSumcheckProof {
            round_msgs,
            final_msg,
        },
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            test_utils::random_mle,
            utils::{inner_product, tensor_expand},
        },
        field::extension_field::ExtensionField,
        field::{fermat::Fp257, field::Field, trinomial_tower::TrinomialTower16},
        iopp::{fri::DEFAULT_ORACLE_SKIP, merkle_tree::{MerkleTree, MerkleTreeKeccak}},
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

    fn run_multi_open_basefold_non_interactive(valid_proof: bool) {
        let (polynomials, eval_points, _, mut eval_claims) = setup_inputs();

        // if the claim is invalid, corrupt an eval claim
        if !valid_proof {
            eval_claims[0] = eval_claims[0] + K::ONE;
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
            .commit(&polynomials, &encoding_scheme, &mut transcript)
            .unwrap();
        let unaggregated_poly_commitments = batched_pcs.unaggregated_commitments();

        // setup multi open prover
        let hyperplonk_multi_open =
            HyperPlonkMultiOpenBasefold::<F, K, MT, BatchedBasefold<K, MT>>::new(
                &polynomials,
                &eval_points,
                &eval_claims,
                fold_direction,
                &mut transcript,
            );

        // prove multi open sumcheck
        let (_, multi_open_challenges, sumcheck) = hyperplonk_multi_open
            .prove_sumcheck(&mut transcript)
            .unwrap();

        // prove sumcheck eval reduction
        let (_, evals_at_a2, batched) =
            HyperPlonkMultiOpenBasefold::prove_sumcheck_reduction_openings(
                multi_open_challenges,
                polynomials,
                batched_pcs,
                &encoding_scheme,
                &mut transcript,
            )
            .unwrap();

        let mut verifier_transcript = ProofTranscript::<K>::new();
        for commitment in &unaggregated_poly_commitments {
            verifier_transcript
                .absorb_bytes(MT::digest_to_bytes(commitment).as_slice());
        }

        HyperPlonkMultiOpenBasefold::<F, K, MT, BatchedBasefold<K, MT>>::verify(
            &unaggregated_poly_commitments,
            &eval_claims,
            &eval_points,
            NUM_POLYNOMIALS,
            LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
            &encoding_scheme,
            &sumcheck,
            &evals_at_a2,
            &batched,
            &mut verifier_transcript,
        )
        .unwrap();
    }

    fn run_multi_open_microlotus_non_interactive(valid_proof: bool) {
        // over the base field
        let (polynomials, eval_points, _, mut eval_claims) = setup_inputs::<F>();

        // if the claim is invalid, corrupt an eval claim
        if !valid_proof {
            eval_claims[0] = eval_claims[0] + F::ONE;
        }

        let packed_polynomials: Vec<Vec<K>> = (0..NUM_POLYNOMIALS)
            .map(|i| pack_mle::<F, K>(&polynomials[i]))
            .collect();

        let lifted_polynomials: Vec<Vec<K>> = (0..NUM_POLYNOMIALS)
            .map(|i| lift_unpacked_mle_coeffs::<F, K>(&polynomials[i]))
            .collect();

        let lifted_eval_points: Vec<Vec<K>> = eval_points
            .iter()
            .map(|pt| pt.iter().map(|&x| K::lift(x)).collect())
            .collect();

        let lifted_eval_claims: Vec<K> = (0..NUM_POLYNOMIALS)
            .map(|i| K::lift(eval_claims[i]))
            .collect();

        // setup
        let mut transcript = ProofTranscript::<K>::new();
        let fold_direction = FoldDirection::HighToLow;

        let mut rng = StdRng::seed_from_u64(0u64);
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
        let unaggregated_poly_commitments = batched_pcs.unaggregated_commitments();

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
        let (_, multi_open_challenges, sumcheck) = hyperplonk_multi_open
            .prove_sumcheck(&mut transcript)
            .unwrap();

        // prove sumcheck eval reduction
        let (_, evals_at_a2, batched) =
            HyperPlonkMultiOpenMicrolotus::prove_sumcheck_reduction_openings(
                multi_open_challenges,
                packed_polynomials,
                batched_pcs,
                &encoding_scheme,
                &mut transcript,
            )
            .unwrap();

        let mut verifier_transcript = ProofTranscript::<K>::new();
        for commitment in &unaggregated_poly_commitments {
            verifier_transcript
                .absorb_bytes(MT::digest_to_bytes(commitment).as_slice());
        }

        HyperPlonkMultiOpenMicrolotus::<F, K, MT, BatchedMicrolotus<F, K, MT>>::verify(
            &unaggregated_poly_commitments,
            &lifted_eval_claims,
            &lifted_eval_points,
            NUM_POLYNOMIALS,
            LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
            &encoding_scheme,
            &sumcheck,
            &evals_at_a2,
            &batched,
            &mut verifier_transcript,
        )
        .unwrap();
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

        let lhs = (0..NUM_POLYNOMIALS).fold(K::ZERO, |acc_i, i| {
            acc_i
                + (0..N).fold(K::ZERO, |acc_b, b| {
                    acc_b + g_i_b[i][b] * eq_eval_points[i][b]
                })
        });

        assert_eq!(lhs - s, K::ZERO);
    }

    #[test]
    fn test_arithmetized_sumcheck_identity() {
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

        let mut eq_constructed = vec![vec![K::ZERO; N]; NUM_POLYNOMIALS];
        for i in 0..NUM_POLYNOMIALS {
            for b in 0..N {
                eq_constructed[i][b] = eq_eval_points[i][b];
            }
        }

        let s = (0..NUM_POLYNOMIALS)
            .map(|i| eq_zerocheck_challenge[i] * eval_claims[i])
            .fold(K::ZERO, |acc, x| acc + x);

        let mut sum = K::ZERO;
        for i in 0..NUM_POLYNOMIALS {
            for b in 0..N {
                sum += g_i_b[i][b] * eq_constructed[i][b];
            }
        }

        assert_eq!(sum, s);
    }
}