use crate::{
    core::{
        proof::{
            Proof, ProofEncodingField, ProofSizeComponent, field_slice_breakdown,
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
        basefold::{
            Basefold, BasefoldProof, check_fri_sumcheck_consistency, verify_basefold_opening,
        },
        pcs::PCSProver,
        ring_switching::{ring_switch_eq_eval, ring_switch_eq_indicator, unpack_mle},
        tensor_algebra::TensorAlgebra,
    },
    profile,
};
use std::marker::PhantomData;

#[derive(Clone, Debug)]
pub struct Microlotus<F, K, MT>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    packed_mle: Option<Vec<K>>,
    eval_point: Option<Vec<K>>,
    eval_claim: Option<K>,
    small_field_log_n: usize,
    inv_log_rate: usize,
    num_fri_queries: usize,
    target_oracle_skip_arity: usize,
    basefold_prover: Basefold<K, MT>,
    _phantom: PhantomData<F>,
}

/// Microlotus PCS is a polynomial commitment scheme for multilinears defined over the
/// base field of an extension field to be opened at a point over the extension field. In
/// contrast with FRI-Binius PCS, which uses the additive NTT, Microlotus PCS uses random
/// foldable codes. The mechanics of Microlotus are similar to FRI-Binius, and fall into two
/// main phases. The first is ring-switching, which reduces an evaluation claim of the base
/// field MLE at an extension field point, to a packed MLE eval entirely over the extension.
impl<F, K, MT> Microlotus<F, K, MT>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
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
            packed_mle: None,
            eval_point: None,
            eval_claim: None,
            small_field_log_n,
            inv_log_rate,
            num_fri_queries,
            target_oracle_skip_arity,
            basefold_prover: Basefold::new(
                large_field_log_n,
                inv_log_rate,
                num_fri_queries,
                target_oracle_skip_arity,
            ),
            _phantom: PhantomData,
        }
    }

    pub fn initial_commitment(&mut self) -> MT::Digest {
        self.basefold_prover.initial_commitment()
    }

    pub fn export_initial_commitment(&mut self) -> (Vec<u8>, Vec<K>, MT) {
        self.basefold_prover.export_initial_commitment()
    }

    pub fn compute_s_hat_v(subfield_mle: &[F], eval_point_upper: &[K], log_n: usize) -> Vec<K> {
        profile!("Microlotus::compute_s_hat_v");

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

impl<F, K, MT> crate::pcs::pcs::WitnessCommitmentPCS<MT> for Microlotus<F, K, MT>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    fn initial_digest(&self) -> MT::Digest {
        let mut pcs = self.clone();
        pcs.initial_commitment()
    }
}

impl<F, K, MT> PCSProver<K, MT> for Microlotus<F, K, MT>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    type Proof = MicrolotusProof<K, MT>;

    fn commit(
        &mut self,
        packed_mle: &Vec<K>,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(), Error> {
        self.basefold_prover
            .commit(packed_mle, encoding_scheme, transcript)
    }

    fn accept_commitment(
        &mut self,
        commitment: (Vec<u8>, Vec<K>, MT),
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(), Error> {
        self.basefold_prover
            .accept_commitment(commitment, transcript)
    }

    fn set_mle(&mut self, packed_mle: Vec<K>) {
        self.packed_mle = Some(packed_mle);
    }

    fn set_eval_point(&mut self, eval_point: Vec<K>) {
        self.eval_point = Some(eval_point);
    }

    fn set_eval_claim(&mut self, eval_claim: K) {
        self.eval_claim = Some(eval_claim);
    }

    fn setup_sumcheck(&mut self, _eval_claim: K, _mle: Vec<K>, _transparent_mle: Vec<K>) {
        unimplemented!();
    }

    fn prove(
        mut self,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<MicrolotusProof<K, MT>, Error> {
        profile!("Microlotus::prove");

        let eval_claim = self.eval_claim.take().unwrap();
        let eval_point = self.eval_point.take().unwrap();
        let packed_mle = self.packed_mle.take().unwrap();

        transcript.absorb_field_elm(eval_claim);
        transcript.absorb_field_vec(&eval_point);

        let eval_point_upper = &eval_point[K::LOG_DEGREE..];
        let subfield_mle = unpack_mle(&packed_mle);
        let s_hat_v =
            Self::compute_s_hat_v(&subfield_mle, eval_point_upper, self.small_field_log_n);

        #[cfg(debug_assertions)]
        {
            use crate::pcs::ring_switching::lift_unpacked_mle_coeffs;
            debug_assert_eq!(
                inner_product(
                    &lift_unpacked_mle_coeffs(&subfield_mle),
                    &tensor_expand(&eval_point)
                ),
                eval_claim
            );
            debug_assert_eq!(
                inner_product(&s_hat_v, &tensor_expand(&eval_point[..K::LOG_DEGREE])),
                eval_claim
            );
        }

        transcript.absorb_field_vec(&s_hat_v);

        let batching_scalars = transcript.squeeze_field_vector(Self::KAPPA);
        let batching_scalars_tensor = tensor_expand(&batching_scalars);
        let s_hat_u =
            TensorAlgebra::<F>::from_row_representation(s_hat_v.clone(), Self::RELATIVE_DEGREE)
                .decompose_transpose_recombine::<K>();
        let verifier_computed_sumcheck_claim = inner_product(&s_hat_u, &batching_scalars_tensor);
        let rs_eq_mle = ring_switch_eq_indicator(&eval_point_upper, &batching_scalars);

        let mut basefold_prover = self.basefold_prover;
        basefold_prover.setup_sumcheck(verifier_computed_sumcheck_claim, packed_mle, rs_eq_mle);
        let basefold = basefold_prover.prove(encoding_scheme, transcript)?;

        Ok(MicrolotusProof { s_hat_v, basefold })
    }
}

pub fn verify_microlotus<F, K, MT>(
    transcript: &mut ProofTranscript<K>,
    proof: &MicrolotusProof<K, MT>,
    expected_initial_commitment: &MT::Digest,
    expected_eval_claim: K,
    eval_point: &[K],
    encoding_scheme: &RandomFoldableCode<K>,
    small_field_log_n: usize,
    inv_log_rate: usize,
    target_oracle_skip_arity: usize,
    num_fri_queries: usize,
    absorb_initial_commitment: bool,
) where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    profile!("verify_microlotus");

    let kappa = K::LOG_DEGREE;
    let relative_degree = 1 << K::LOG_DEGREE;
    let large_field_log_n = small_field_log_n - kappa;
    let oracle_skipping_arities =
        oracle_skip_by_target_increment(large_field_log_n, target_oracle_skip_arity)
            .expect("invalid oracle skipping parameters");

    assert_eq!(eval_point.len(), small_field_log_n);
    assert_eq!(proof.s_hat_v.len(), relative_degree);

    if absorb_initial_commitment {
        transcript.absorb_bytes(MT::digest_to_bytes(expected_initial_commitment).as_slice());
    }
    transcript.absorb_field_elm(expected_eval_claim);
    transcript.absorb_field_vec(eval_point);
    transcript.absorb_field_vec(&proof.s_hat_v);

    let eval_point_lower = &eval_point[..kappa];
    let eval_point_lower_tensor = tensor_expand(eval_point_lower);
    let eval_claim_via_s_hat_v = inner_product(&eval_point_lower_tensor, &proof.s_hat_v);
    assert_eq!(
        eval_claim_via_s_hat_v, expected_eval_claim,
        "s_hat_v inconsistent with expected evaluation claim"
    );

    let batching_scalars = transcript.squeeze_field_vector(kappa);
    let batching_scalars_tensor = tensor_expand(&batching_scalars);
    let s_hat_u =
        TensorAlgebra::<F>::from_row_representation(proof.s_hat_v.clone(), relative_degree)
            .decompose_transpose_recombine::<K>();
    let verifier_computed_sumcheck_claim = inner_product(&s_hat_u, &batching_scalars_tensor);

    let eval_point_upper = &eval_point[kappa..];

    let (running_claim, fold_challenges) = verify_basefold_opening(
        transcript,
        &proof.basefold,
        expected_initial_commitment,
        verifier_computed_sumcheck_claim,
        encoding_scheme,
        large_field_log_n,
        inv_log_rate,
        &oracle_skipping_arities,
        num_fri_queries,
        false,
    );

    let mut challenges_rev = fold_challenges;
    challenges_rev.reverse();

    let mut eq_batching_scalars = vec![K::ZERO; relative_degree];
    tensor_expand_in_place(&batching_scalars, &mut eq_batching_scalars);
    let eq_at_r = ring_switch_eq_eval(&eval_point_upper, &eq_batching_scalars, &challenges_rev);

    check_fri_sumcheck_consistency(proof.basefold.fri.final_oracle, running_claim, eq_at_r);
}

#[derive(Clone)]
pub struct MicrolotusProof<K: Field, MT: MerkleTree> {
    pub s_hat_v: Vec<K>,
    pub basefold: BasefoldProof<K, MT>,
}

impl<K: Field, MT: MerkleTree> ProofBytes for MicrolotusProof<K, MT> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        crate::core::proof_bytes::write_field_slice(out, &self.s_hat_v);
        self.basefold.write_proof(out);
    }
}

impl<K: Field + ProofEncodingField, MT: MerkleTree> Proof for MicrolotusProof<K, MT> {
    crate::impl_proof_field_encoding!(K);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        Ok(Self {
            s_hat_v: reader.read_field_slice()?,
            basefold: BasefoldProof::read_from(reader)?,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        vec![
            field_slice_breakdown::<K>("s_hat_v (packed witness oracle)", &self.s_hat_v)
                .with_note("Microlotus ring-switch oracle values at FRI query points"),
            proof_component_with_breakdown("basefold opening", &self.basefold),
        ]
    }
}

impl<K: Field, MT: MerkleTree> MicrolotusProof<K, MT> {
    pub fn proof_size_bytes(&self) -> usize {
        ProofBytes::proof_size_bytes(self)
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

    struct MicrolotusFixture<K: Field> {
        proof: MicrolotusProof<K, MT>,
        eval_claim: K,
        eval_point: Vec<K>,
        expected_initial_commitment: <MT as MerkleTree>::Digest,
        encoding_scheme: RandomFoldableCode<K>,
    }

    fn microlotus_prove<F: Field, K: Field + ExtensionField<F>>() -> MicrolotusFixture<K> {
        let mut rng = StdRng::seed_from_u64(0u64);
        let packed_log_n = UNPACKED_LOG_N - K::LOG_DEGREE;

        let encoding_scheme: RandomFoldableCode<K> =
            RandomFoldableCode::new(packed_log_n, INV_LOG_RATE, &mut rng);

        let packed_mle = random_mle(&mut rng, packed_log_n);
        let eval_point = (0..UNPACKED_LOG_N)
            .map(|_| K::random(&mut rng))
            .collect::<Vec<K>>();

        let eq_eval_point = tensor_expand(&eval_point);
        let lifted_small_field_mle = lift_unpacked_mle_coeffs(&unpack_mle(&packed_mle));
        let eval_claim = inner_product(&eq_eval_point, &lifted_small_field_mle);

        let mut pcs = Microlotus::<F, K, MT>::new(
            UNPACKED_LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
        );

        let mut transcript = ProofTranscript::new();
        pcs.commit(&packed_mle, &encoding_scheme, &mut transcript)
            .unwrap();
        let expected_initial_commitment = pcs.initial_commitment();

        pcs.set_eval_claim(eval_claim);
        pcs.set_eval_point(eval_point.clone());
        pcs.set_mle(packed_mle);

        let proof = pcs.prove(&encoding_scheme, &mut transcript).unwrap();

        MicrolotusFixture {
            proof,
            eval_claim,
            eval_point,
            expected_initial_commitment,
            encoding_scheme,
        }
    }

    fn verify_fixture<F: Field, K: Field + ExtensionField<F>>(
        fixture: &MicrolotusFixture<K>,
        expected_eval_claim: K,
        expected_initial_commitment: &<MT as MerkleTree>::Digest,
    ) {
        let mut transcript = ProofTranscript::new();
        verify_microlotus::<F, K, MT>(
            &mut transcript,
            &fixture.proof,
            expected_initial_commitment,
            expected_eval_claim,
            &fixture.eval_point,
            &fixture.encoding_scheme,
            UNPACKED_LOG_N,
            INV_LOG_RATE,
            DEFAULT_ORACLE_SKIP,
            NUM_FRI_QUERIES,
            true,
        );
    }

    fn microlotus_prove_verify<F: Field, K: Field + ExtensionField<F>>() {
        let fixture = microlotus_prove::<F, K>();
        verify_fixture::<F, K>(
            &fixture,
            fixture.eval_claim,
            &fixture.expected_initial_commitment,
        );
    }

    #[test]
    fn test_microlotus_trinomial_tower16_fp257_valid() {
        microlotus_prove_verify::<Fp257, TrinomialTower16<Fp257>>();
    }
    #[test]
    fn test_microlotus_trinomial_tower8_fp257_valid() {
        microlotus_prove_verify::<Fp257, TrinomialTower8<Fp257>>();
    }
    #[test]
    fn test_microlotus_trinomial_tower16_fp65537_valid() {
        microlotus_prove_verify::<Fp65537, TrinomialTower16<Fp65537>>();
    }
    #[test]
    fn test_microlotus_trinomial_tower8_fp65537_valid() {
        microlotus_prove_verify::<Fp65537, TrinomialTower8<Fp65537>>();
    }
    #[test]
    fn test_microlotus_odd_prime_tower16_fp257_valid() {
        microlotus_prove_verify::<Fp257, OddPrimeTower16<Fp257>>();
    }

    #[test]
    #[should_panic]
    fn test_microlotus_wrong_external_eval_claim() {
        let fixture = microlotus_prove::<Fp257, TrinomialTower16<Fp257>>();
        verify_fixture::<Fp257, TrinomialTower16<Fp257>>(
            &fixture,
            fixture.eval_claim + TrinomialTower16::<Fp257>::ONE,
            &fixture.expected_initial_commitment,
        );
    }

    #[test]
    #[should_panic(expected = "Basefold proof does not open the expected PCS commitment")]
    fn test_microlotus_wrong_external_initial_commitment() {
        let fixture = microlotus_prove::<Fp257, TrinomialTower16<Fp257>>();
        let wrong_commitment = MT::hash_single(b"wrong microlotus commitment");
        verify_fixture::<Fp257, TrinomialTower16<Fp257>>(
            &fixture,
            fixture.eval_claim,
            &wrong_commitment,
        );
    }

    #[test]
    #[should_panic(expected = "s_hat_v inconsistent with expected evaluation claim")]
    fn test_microlotus_mutated_s_hat_v() {
        let mut fixture = microlotus_prove::<Fp257, TrinomialTower16<Fp257>>();
        fixture.proof.s_hat_v[0] += TrinomialTower16::<Fp257>::ONE;
        verify_fixture::<Fp257, TrinomialTower16<Fp257>>(
            &fixture,
            fixture.eval_claim,
            &fixture.expected_initial_commitment,
        );
    }

    #[test]
    fn test_microlotus_accept_commitment_without_prior_commit() {
        let mut rng = StdRng::seed_from_u64(1u64);
        let packed_log_n = UNPACKED_LOG_N - TrinomialTower16::<Fp257>::LOG_DEGREE;
        let encoding_scheme: RandomFoldableCode<TrinomialTower16<Fp257>> =
            RandomFoldableCode::new(packed_log_n, INV_LOG_RATE, &mut rng);

        let packed_mle = random_mle(&mut rng, packed_log_n);
        let eval_point = (0..UNPACKED_LOG_N)
            .map(|_| TrinomialTower16::<Fp257>::random(&mut rng))
            .collect::<Vec<_>>();
        let eval_point_tensor = tensor_expand(&eval_point);
        let eval_claim = inner_product(
            &eval_point_tensor,
            &lift_unpacked_mle_coeffs(&unpack_mle(&packed_mle)),
        );

        let mut commit_pcs = Microlotus::<Fp257, TrinomialTower16<Fp257>, MT>::new(
            UNPACKED_LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
        );
        let mut commit_transcript = ProofTranscript::new();
        commit_pcs
            .commit(&packed_mle, &encoding_scheme, &mut commit_transcript)
            .unwrap();

        let (root_bytes, codeword, merkle_tree) = commit_pcs.export_initial_commitment();

        let mut accept_pcs = Microlotus::<Fp257, TrinomialTower16<Fp257>, MT>::new(
            UNPACKED_LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
        );
        let mut transcript = ProofTranscript::new();
        accept_pcs
            .accept_commitment((root_bytes, codeword, merkle_tree), &mut transcript)
            .unwrap();

        let expected_initial_commitment = accept_pcs.initial_commitment();
        accept_pcs.set_eval_claim(eval_claim);
        accept_pcs.set_eval_point(eval_point.clone());
        accept_pcs.set_mle(packed_mle);

        let proof = accept_pcs.prove(&encoding_scheme, &mut transcript).unwrap();

        verify_microlotus::<Fp257, TrinomialTower16<Fp257>, MT>(
            &mut ProofTranscript::new(),
            &proof,
            &expected_initial_commitment,
            eval_claim,
            &eval_point,
            &encoding_scheme,
            UNPACKED_LOG_N,
            INV_LOG_RATE,
            DEFAULT_ORACLE_SKIP,
            NUM_FRI_QUERIES,
            true,
        );
    }
}
