use crate::{
    core::{
        proof::{
            Proof, ProofEncodingField, ProofSizeComponent, field_matrix_breakdown,
            proof_component_with_breakdown,
        },
        proof_bytes::{ProofBytes, ProofReader},
        transcript::ProofTranscript,
        utils::{Error, inner_product, tensor_expand, tensor_expand_in_place},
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
        pcs::BatchedPCSProver,
        ring_switching::{ring_switch_eq_eval, ring_switch_eq_indicator, unpack_mle},
        tensor_algebra::TensorAlgebra,
    },
    profile,
};
use std::marker::PhantomData;

#[derive(Clone, Debug)]
pub struct BatchedMicrolotus<F, K, MT>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    packed_mles: Option<Vec<Vec<K>>>,
    eval_point: Option<Vec<K>>,
    eval_claims: Option<Vec<K>>,
    small_field_log_n: usize,
    inv_log_rate: usize,
    num_fri_queries: usize,
    target_oracle_skip_arity: usize,
    batched_basefold_prover: BatchedBasefold<K, MT>,
    _phantom: PhantomData<F>,
}

impl<F, K, MT> BatchedMicrolotus<F, K, MT>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    // for GF(257^16)
    const RELATIVE_DEGREE: usize = 1 << K::LOG_DEGREE;
    const KAPPA: usize = K::LOG_DEGREE;

    pub fn new(
        small_field_log_n: usize,
        inv_log_rate: usize,
        num_fri_queries: usize,
        target_oracle_skip_arity: usize,
    ) -> Self {
        let large_field_log_n = small_field_log_n - Self::KAPPA;

        Self {
            packed_mles: None,
            eval_point: None,
            eval_claims: None,
            small_field_log_n,
            inv_log_rate,
            num_fri_queries,
            target_oracle_skip_arity,
            batched_basefold_prover: BatchedBasefold::new(
                large_field_log_n,
                inv_log_rate,
                num_fri_queries,
                target_oracle_skip_arity,
            ),
            _phantom: PhantomData,
        }
    }

    pub fn unaggregated_commitments(&mut self) -> Vec<MT::Digest> {
        self.batched_basefold_prover.unaggregated_commitments()
    }

    // partially evaluate the small field mle at the upper variables
    pub fn compute_s_hat_v(subfield_mle: &[F], eval_point_upper: &[K], log_n: usize) -> Vec<K> {
        profile!("BatchedMicrolotus::compute_s_hat_v");

        assert_eq!(1 << log_n, subfield_mle.len());
        let n_upper = subfield_mle.len() / Self::RELATIVE_DEGREE;
        let eq_upper = tensor_expand(eval_point_upper);

        let mut s_hat_v = vec![K::ZERO; Self::RELATIVE_DEGREE];
        for j in 0..Self::RELATIVE_DEGREE {
            let mut acc = K::ZERO;
            for u in 0..n_upper {
                let subfield_elm = subfield_mle[u * Self::RELATIVE_DEGREE + j];
                acc += K::lift(subfield_elm) * eq_upper[u];
            }
            s_hat_v[j] = acc;
        }

        s_hat_v
    }
}

impl<F, K, MT> BatchedPCSProver<K, MT> for BatchedMicrolotus<F, K, MT>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    type Proof = BatchedMicrolotusProof<K, MT>;

    fn commit(
        &mut self,
        packed_mles: &Vec<Vec<K>>,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(), Error> {
        self.batched_basefold_prover
            .commit(packed_mles, encoding_scheme, transcript)
    }

    fn accept_commitments(
        &mut self,
        polynomials: &Vec<Vec<K>>,
        commitments: Vec<(Vec<u8>, Vec<K>, MT)>,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(), Error> {
        self.batched_basefold_prover.accept_commitments(
            polynomials,
            commitments,
            encoding_scheme,
            transcript,
        )
    }

    fn set_mles(&mut self, packed_mles: Vec<Vec<K>>) {
        self.packed_mles = Some(packed_mles);
    }

    fn set_eval_point(&mut self, eval_point: Vec<K>) {
        self.eval_point = Some(eval_point);
    }

    fn set_eval_claims(&mut self, eval_claims: Vec<K>) {
        self.eval_claims = Some(eval_claims);
    }

    fn setup_sumcheck(
        &mut self,
        _eval_claims: Vec<K>,
        _mles: Vec<Vec<K>>,
        _transparent_mle: Vec<K>,
    ) {
        unimplemented!(); // not used for rs basefold
    }

    /// prove ring switched pcs non-interactively. Assumes commitment has already been made
    /// and is stored within the transcript as the first message.
    /// consumes the pcs prover object, returns a verifier transcript
    fn prove(
        mut self,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<BatchedMicrolotusProof<K, MT>, Error> {
        profile!("BatchedMicrolotus::prove");

        let eval_claims = self.eval_claims.take().unwrap();
        let eval_point = self.eval_point.take().unwrap();
        let packed_mles = self.packed_mles.take().unwrap();

        // commit to eval claim and eval point
        transcript.absorb_field_vec(&eval_claims);
        transcript.absorb_field_vec(&eval_point);

        let eval_point_upper = &eval_point[K::LOG_DEGREE..];

        // unpack and compute s_hat_v in a single parallel iteration
        let s_hat_vs = packed_mles
            .iter()
            .map(|packed_mle| {
                let subfield_mle = unpack_mle(packed_mle);
                Self::compute_s_hat_v(&subfield_mle, eval_point_upper, self.small_field_log_n)
            })
            .collect::<Vec<Vec<K>>>();

        // write s_hat_v to transcript
        for s_hat_v in &s_hat_vs {
            transcript.absorb_field_vec(s_hat_v);
        }

        // basis decompose/recombine s_hat_v across opposite dimension
        let s_hat_us: Vec<Vec<K>> = s_hat_vs
            .iter()
            .map(|s_hat_v| {
                TensorAlgebra::<F>::from_row_representation(s_hat_v.to_vec(), Self::RELATIVE_DEGREE)
                    .decompose_transpose_recombine::<K>()
            })
            .collect();

        // verifier samples batching scalars
        let batching_scalars = transcript.squeeze_field_vector(Self::KAPPA);
        let batching_scalars_tensor = tensor_expand(&batching_scalars);

        // The verifier is able to comptue the expected sumcheck claim for the final verification of
        // the ring switched pcs soundness agument from the existing message s_hat_v and available
        // transparent multilinears.
        // let verifier_computed_sumcheck_claim = inner_product(&s_hat_u, &batching_scalars_tensor);
        let verifier_computed_sumcheck_claims = s_hat_us
            .iter()
            .map(|s_hat_u| inner_product(s_hat_u, &batching_scalars_tensor))
            .collect::<Vec<K>>();

        let rs_eq_mle = ring_switch_eq_indicator(&eval_point_upper, &batching_scalars);

        // prove batched basefold
        let mut batched_basefold_prover = self.batched_basefold_prover;
        batched_basefold_prover.initialize_batched_opening(
            verifier_computed_sumcheck_claims,
            packed_mles,
            rs_eq_mle,
            encoding_scheme,
            transcript,
        )?;
        let batched_basefold =
            batched_basefold_prover.prove_interleaved(encoding_scheme, transcript)?;

        Ok(BatchedMicrolotusProof {
            s_hat_vs,
            batched_basefold,
        })
    }
}

pub fn verify_batched_microlotus_opening<F, K, MT>(
    transcript: &mut ProofTranscript<K>,
    proof: &BatchedMicrolotusProof<K, MT>,
    expected_eval_claims: &[K],
    eval_point: &[K],
    unaggregated_commitments: &[MT::Digest],
    encoding_scheme: &RandomFoldableCode<K>,
    small_field_log_n: usize,
    inv_log_rate: usize,
    target_oracle_skip_arity: usize,
    num_fri_queries: usize,
) where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    profile!("verify_batched_microlotus_opening");

    let kappa = K::LOG_DEGREE;
    let relative_degree = 1 << K::LOG_DEGREE;
    let large_field_log_n = small_field_log_n - kappa;
    let num_polynomials = expected_eval_claims.len();
    let oracle_skipping_arities =
        oracle_skip_by_target_increment(large_field_log_n, target_oracle_skip_arity)
            .expect("invalid oracle skipping parameters");

    assert_eq!(eval_point.len(), small_field_log_n);
    assert_eq!(proof.s_hat_vs.len(), num_polynomials);

    // read eval claim and eval point from transcript
    transcript.absorb_field_vec(expected_eval_claims);
    transcript.absorb_field_vec(eval_point);

    // read s_hat_v from transcript
    for s_hat_v in &proof.s_hat_vs {
        transcript.absorb_field_vec(s_hat_v);
    }

    // The dot product of the partial eval of the small field mle at the upper variables (s_hat_v)
    // with the eq partially specialized at the lower variables should be equal to the full eval of
    // the small field mle
    let eval_point_lower = &eval_point[..kappa];
    let eval_point_lower_tensor = tensor_expand(eval_point_lower);
    for (i, expected_eval_claim) in expected_eval_claims.iter().enumerate() {
        // let eval_claim_via_s_hat_v = inner_product(&eval_point_lower_tensor, &s_hat_v);
        let eval_claim_via_s_hat_v = inner_product(&eval_point_lower_tensor, &proof.s_hat_vs[i]);
        // The verifier checks that s_hat_v is consistent with the eval claim.
        assert_eq!(
            eval_claim_via_s_hat_v, *expected_eval_claim,
            "s_hat_v inconsistent with expected evaluation claim"
        );
    }

    // retrieve batching scalars from transcript
    let batching_scalars = transcript.squeeze_field_vector(kappa);
    let batching_scalars_tensor = tensor_expand(&batching_scalars);

    // basis decompose/recombine s_hat_v across opposite dimension
    let s_hat_us: Vec<Vec<K>> = proof
        .s_hat_vs
        .iter()
        .map(|s_hat_v| {
            TensorAlgebra::<F>::from_row_representation(s_hat_v.clone(), relative_degree)
                .decompose_transpose_recombine::<K>()
        })
        .collect();
    // The verifier is able to compute the expected sumcheck claim for the final verification of
    // the ring switched pcs soundness agument from the existing message s_hat_v and available
    // transparent multilinears.
    let verifier_computed_sumcheck_claims = s_hat_us
        .iter()
        .map(|s_hat_u| inner_product(s_hat_u, &batching_scalars_tensor))
        .collect::<Vec<K>>();

    let lambda_powers = lambda_powers_from_transcript(transcript, num_polynomials);
    let expected_aggregate_eval_claim =
        aggregate_eval_claim(&lambda_powers, &verifier_computed_sumcheck_claims);

    let initial_aggregate_commitment = proof.batched_basefold.batched_fri.aggregate_merkle_proofs[0]
        .root()
        .clone();
    transcript.absorb_bytes(
        MT::digest_to_bytes(&initial_aggregate_commitment).as_slice(),
    );

    let eval_point_upper = &eval_point[kappa..];

    // verify interleaved fri sumcheck
    let (running_claim, fold_challenges) = verify_batched_basefold_opening(
        transcript,
        &proof.batched_basefold,
        expected_aggregate_eval_claim,
        unaggregated_commitments,
        &lambda_powers,
        encoding_scheme,
        large_field_log_n,
        inv_log_rate,
        &oracle_skipping_arities,
        num_fri_queries,
        num_polynomials,
    );

    let mut challenges_rev = fold_challenges;
    challenges_rev.reverse();

    // For the ring switch PCS, we need to compute the equality indicator evaluation
    // using the batching scalars and the evaluation point upper part
    let mut eq_batching_scalars = vec![K::ZERO; relative_degree];
    tensor_expand_in_place(&batching_scalars, &mut eq_batching_scalars);
    let eq_at_r = ring_switch_eq_eval(&eval_point_upper, &eq_batching_scalars, &challenges_rev);

    // verify fri sumcheck consistency
    check_fri_sumcheck_consistency(
        proof.batched_basefold.batched_fri.final_oracle,
        running_claim,
        eq_at_r,
    );
}

pub fn verify_batched_microlotus<F, K, MT>(
    transcript: &mut ProofTranscript<K>,
    proof: &BatchedMicrolotusProof<K, MT>,
    unaggregated_commitments: &[MT::Digest],
    expected_eval_claims: &[K],
    eval_point: &[K],
    encoding_scheme: &RandomFoldableCode<K>,
    small_field_log_n: usize,
    inv_log_rate: usize,
    target_oracle_skip_arity: usize,
    num_fri_queries: usize,
) where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    profile!("verify_batched_microlotus");

    for commitment in unaggregated_commitments {
        transcript.absorb_bytes(MT::digest_to_bytes(commitment).as_slice());
    }

    verify_batched_microlotus_opening::<F, K, MT>(
        transcript,
        proof,
        expected_eval_claims,
        eval_point,
        unaggregated_commitments,
        encoding_scheme,
        small_field_log_n,
        inv_log_rate,
        target_oracle_skip_arity,
        num_fri_queries,
    );
}

#[derive(Clone)]
pub struct BatchedMicrolotusProof<K: Field, MT: MerkleTree> {
    pub s_hat_vs: Vec<Vec<K>>,
    pub batched_basefold: BatchedBasefoldProof<K, MT>,
}

impl<K: Field, MT: MerkleTree> ProofBytes for BatchedMicrolotusProof<K, MT> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        crate::core::proof_bytes::write_field_matrix(out, &self.s_hat_vs);
        self.batched_basefold.write_proof(out);
    }
}

impl<K: Field + ProofEncodingField, MT: MerkleTree> Proof for BatchedMicrolotusProof<K, MT> {
    crate::impl_proof_field_encoding!(K);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        Ok(Self {
            s_hat_vs: reader.read_field_matrix()?,
            batched_basefold: BatchedBasefoldProof::read_from(reader)?,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        vec![
            field_matrix_breakdown::<K>(
                "s_hat_vs (packed witness oracles)",
                &self.s_hat_vs,
            )
            .with_note(format!(
                "{} polynomials × query values",
                self.s_hat_vs.len()
            )),
            proof_component_with_breakdown("batched basefold opening", &self.batched_basefold),
        ]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            test_utils::random_mles,
            utils::{inner_product, tensor_expand},
        },
        field::{
            extension_field::ExtensionField,
            fermat::{Fp257, Fp65537},
            odd_prime_tower::OddPrimeTower16,
            trinomial_tower::{TrinomialTower8, TrinomialTower16},
        },
        iopp::{fri::DEFAULT_ORACLE_SKIP, merkle_tree::MerkleTreeKeccak},
        pcs::ring_switching::lift_unpacked_mle_coeffs,
    };
    use rand::{SeedableRng, rngs::StdRng};

    type MT = MerkleTreeKeccak;

    const NUM_FRI_QUERIES: usize = 10;
    const UNPACKED_LOG_N: usize = 12;
    const INV_LOG_RATE: usize = 2;
    const NUM_MLES: usize = 3;

    struct BatchedMicrolotusFixture<K: Field> {
        proof: BatchedMicrolotusProof<K, MT>,
        eval_claims: Vec<K>,
        eval_point: Vec<K>,
        unaggregated_commitments: Vec<<MT as MerkleTree>::Digest>,
        encoding_scheme: RandomFoldableCode<K>,
    }

    fn batched_microlotus_prove<F: Field, K: Field + ExtensionField<F>>()
    -> BatchedMicrolotusFixture<K> {
        let mut rng = StdRng::seed_from_u64(0u64);
        let packed_log_n = UNPACKED_LOG_N - K::LOG_DEGREE;

        let encoding_scheme: RandomFoldableCode<K> =
            RandomFoldableCode::new(packed_log_n, INV_LOG_RATE, &mut rng);
        let packed_mles = random_mles(&mut rng, packed_log_n, NUM_MLES);
        let eval_point = (0..UNPACKED_LOG_N)
            .map(|_| K::random(&mut rng))
            .collect::<Vec<K>>(); // over the extension field

        let eval_point_tensor = tensor_expand(&eval_point);
        let eval_claims = packed_mles
            .iter()
            .map(|packed_mle| {
                inner_product(
                    &eval_point_tensor,
                    &lift_unpacked_mle_coeffs(&unpack_mle(packed_mle)),
                )
            })
            .collect::<Vec<K>>();

        let mut pcs = BatchedMicrolotus::<F, K, MT>::new(
            UNPACKED_LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
        );

        let mut transcript = ProofTranscript::new();
        // commit
        pcs.commit(&packed_mles, &encoding_scheme, &mut transcript)
            .unwrap();
        let unaggregated_commitments = pcs.unaggregated_commitments();

        pcs.set_eval_claims(eval_claims.clone());
        pcs.set_eval_point(eval_point.clone());
        pcs.set_mles(packed_mles);

        // generate proof
        let proof = pcs.prove(&encoding_scheme, &mut transcript).unwrap();

        BatchedMicrolotusFixture {
            proof,
            eval_claims,
            eval_point,
            unaggregated_commitments,
            encoding_scheme,
        }
    }

    fn verify_fixture<F: Field, K: Field + ExtensionField<F>>(
        fixture: &BatchedMicrolotusFixture<K>,
        expected_eval_claims: &[K],
        unaggregated_commitments: &[<MT as MerkleTree>::Digest],
    ) {
        let mut transcript = ProofTranscript::new();
        verify_batched_microlotus::<F, K, MT>(
            &mut transcript,
            &fixture.proof,
            unaggregated_commitments,
            expected_eval_claims,
            &fixture.eval_point,
            &fixture.encoding_scheme,
            UNPACKED_LOG_N,
            INV_LOG_RATE,
            DEFAULT_ORACLE_SKIP,
            NUM_FRI_QUERIES,
        );
    }

    fn batched_microlotus_prove_verify<F: Field, K: Field + ExtensionField<F>>() {
        let fixture = batched_microlotus_prove::<F, K>();
        verify_fixture::<F, K>(
            &fixture,
            &fixture.eval_claims,
            &fixture.unaggregated_commitments,
        );
    }

    #[test]
    fn test_batched_microlotus_trinomial_tower16_fp257_valid() {
        batched_microlotus_prove_verify::<Fp257, TrinomialTower16<Fp257>>();
    }
    #[test]
    fn test_batched_microlotus_trinomial_tower16_fp65537_valid() {
        batched_microlotus_prove_verify::<Fp65537, TrinomialTower16<Fp65537>>();
    }
    #[test]
    fn test_batched_microlotus_trinomial_tower8_fp257_valid() {
        batched_microlotus_prove_verify::<Fp257, TrinomialTower8<Fp257>>();
    }
    #[test]
    fn test_batched_microlotus_trinomial_tower8_fp65537_valid() {
        batched_microlotus_prove_verify::<Fp65537, TrinomialTower8<Fp65537>>();
    }
    #[test]
    fn test_batched_microlotus_odd_prime_tower16_fp257_valid() {
        batched_microlotus_prove_verify::<Fp257, OddPrimeTower16<Fp257>>();
    }

    #[test]
    #[should_panic]
    fn test_batched_microlotus_wrong_external_eval_claim() {
        let fixture = batched_microlotus_prove::<Fp257, TrinomialTower16<Fp257>>();
        let mut wrong_claims = fixture.eval_claims.clone();
        wrong_claims[0] += TrinomialTower16::<Fp257>::ONE;
        verify_fixture::<Fp257, TrinomialTower16<Fp257>>(
            &fixture,
            &wrong_claims,
            &fixture.unaggregated_commitments,
        );
    }

    #[test]
    #[should_panic(expected = "aggregate codeword does not match batched linear combination")]
    fn test_batched_microlotus_mutated_aggregate_commitment() {
        let mut fixture = batched_microlotus_prove::<Fp257, TrinomialTower16<Fp257>>();
        let first_leaf_idx = *fixture.proof.batched_basefold.batched_fri.aggregate_merkle_proofs[0]
            .leaves
            .keys()
            .next()
            .expect("expected at least one opened leaf");
        fixture.proof.batched_basefold.batched_fri.aggregate_merkle_proofs[0]
            .leaves
            .get_mut(&first_leaf_idx)
            .unwrap()[0] += 1;
        verify_fixture::<Fp257, TrinomialTower16<Fp257>>(
            &fixture,
            &fixture.eval_claims,
            &fixture.unaggregated_commitments,
        );
    }

    #[test]
    #[should_panic(expected = "s_hat_v inconsistent with expected evaluation claim")]
    fn test_batched_microlotus_mutated_s_hat_v() {
        let mut fixture = batched_microlotus_prove::<Fp257, TrinomialTower16<Fp257>>();
        fixture.proof.s_hat_vs[0][0] += TrinomialTower16::<Fp257>::ONE;
        verify_fixture::<Fp257, TrinomialTower16<Fp257>>(
            &fixture,
            &fixture.eval_claims,
            &fixture.unaggregated_commitments,
        );
    }
}
