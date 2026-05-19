use crate::{
    core::{
        transcript::{ProverTranscript, VerifierTranscript},
        utils::{Error, inner_product, tensor_expand, tensor_expand_in_place},
    },
    field::{extension_field::ExtensionField, field::Field},
    iopp::{
        merkle_tree::{KeccakDigest, MerkleTree},
        rfc_prebuilt_table::RandomFoldableCode,
    },
    pcs::{
        basefold::check_fri_sumcheck_consistency,
        batched_basefold::{BatchedBasefold, verify_batched_basefold_non_interactive_proof},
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
    batched_basefold_prover: BatchedBasefold<K, MT>,
    _phantom: PhantomData<(F, K)>,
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

        let batched_basefold_prover = BatchedBasefold::<K, MT>::new(
            large_field_log_n,
            inv_log_rate,
            num_fri_queries,
            target_oracle_skip_arity,
        );

        Self {
            packed_mles: None,
            eval_point: None,
            eval_claims: None,
            small_field_log_n,
            batched_basefold_prover,
            _phantom: PhantomData,
        }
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
    fn commit(
        &mut self,
        packed_mles: &Vec<Vec<K>>,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        self.batched_basefold_prover
            .commit(packed_mles, encoding_scheme, transcript)
    }

    #[inline(always)]
    fn accept_commitments(
        &mut self,
        polynomials: &Vec<Vec<K>>,
        commitments: Vec<(Vec<u8>, Vec<K>, MT)>,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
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
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        profile!("BatchedMicrolotus::prove");

        let eval_claims = self.eval_claims.take().unwrap();
        let eval_point = self.eval_point.take().unwrap();
        let packed_mles = self.packed_mles.take().unwrap();

        // commit to eval claim and eval point
        transcript.write_field_vec(&eval_claims);
        transcript.write_field_vec(&eval_point);

        let eval_point_upper = &eval_point[K::LOG_DEGREE..];

        // unpack and compute s_hat_v in a single parallel iteration
        let s_hat_vs = {
            let eval_point_upper_ref = eval_point_upper;
            let log_n = self.small_field_log_n;

            packed_mles
                .iter()
                .map(|packed_mle| {
                    let subfield_mle = unpack_mle(packed_mle);
                    Self::compute_s_hat_v(&subfield_mle, eval_point_upper_ref, log_n)
                })
                .collect::<Vec<Vec<K>>>()
        };

        // write s_hat_v to transcript
        for s_hat_v in &s_hat_vs {
            transcript.write_field_vec(&s_hat_v);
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
        let batching_scalars = transcript.sample_field_vector(Self::KAPPA);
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
        self.batched_basefold_prover.setup_sumcheck(
            verifier_computed_sumcheck_claims,
            packed_mles,
            rs_eq_mle,
        );
        self.batched_basefold_prover
            .prove(encoding_scheme, transcript)?;

        Ok(())
    }
}

// Returns the verified eval claim if successful, otherwise returns an error
pub fn verify_batched_microlotus_non_interactive<'a, F, K, MT>(
    unaggregated_packed_mle_commitments: &Vec<KeccakDigest>,
    initial_aggregate_commitment: KeccakDigest,
    lambda_powers: Vec<K>,
    transcript: &mut VerifierTranscript<K>,
    encoding_scheme: &'a RandomFoldableCode<K>,
    inv_log_rate: usize,
    target_oracle_skip_arity: usize,
    num_fri_queries: usize,
) -> Result<(Vec<K>, Vec<K>), Error>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    profile!("verify_batched_microlotus_non_interactive");

    let kappa = K::LOG_DEGREE;
    let relative_degree = 1 << K::LOG_DEGREE;

    let num_mles = unaggregated_packed_mle_commitments.len();

    // read eval claim and eval point from transcript
    let eval_claims = transcript.read_field_vec();
    let eval_point = transcript.read_field_vec();

    // read s_hat_v from transcript
    let s_hat_vs: Vec<Vec<K>> = (0..num_mles).map(|_| transcript.read_field_vec()).collect();

    // The dot product of the partial eval of the small field mle at the upper variables (s_hat_v)
    // with the eq partially specialized at the lower variables should be equal to the full eval of
    // the small field mle
    let eval_point_lower = &eval_point[..kappa];
    let eval_point_lower_tensor = tensor_expand(eval_point_lower);

    // let eval_claim_via_s_hat_v = inner_product(&eval_point_lower_tensor, &s_hat_v);
    let eval_claims_via_s_hat_vs = s_hat_vs
        .iter()
        .map(|s_hat_v| inner_product(s_hat_v, &eval_point_lower_tensor))
        .collect::<Vec<K>>();

    // The verifier checks that s_hat_v is consistent with the eval claim.
    for (i, eval_claim) in eval_claims.iter().enumerate() {
        assert_eq!(eval_claims_via_s_hat_vs[i], *eval_claim);
    }

    // retrieve batching scalars from transcript
    let batching_scalars = transcript.sample_field_vector(kappa);
    let batching_scalars_tensor = tensor_expand(&batching_scalars);

    // basis decompose/recombine s_hat_v across opposite dimension
    let s_hat_us: Vec<Vec<K>> = s_hat_vs
        .iter()
        .map(|s_hat_v| {
            TensorAlgebra::<F>::from_row_representation(s_hat_v.to_vec(), relative_degree)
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

    let eval_point_upper = &eval_point[kappa..];

    let small_field_log_n = eval_point.len();
    let large_field_log_n = small_field_log_n - kappa;

    // verify interleaved fri sumcheck
    let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) =
        verify_batched_basefold_non_interactive_proof(
            &unaggregated_packed_mle_commitments,
            initial_aggregate_commitment,
            lambda_powers,
            verifier_computed_sumcheck_claims,
            large_field_log_n,
            inv_log_rate,
            num_mles,
            num_fri_queries,
            target_oracle_skip_arity,
            &encoding_scheme,
            transcript,
        )
        .unwrap();

    // For the ring switch PCS, we need to compute the equality indicator evaluation
    // using the batching scalars and the evaluation point upper part
    let mut basefold_challenges_rev = basefold_challenges.to_vec();
    basefold_challenges_rev.reverse();

    let mut eq_batching_scalars = vec![K::ZERO; 1 << K::LOG_DEGREE];
    tensor_expand_in_place(&batching_scalars, &mut eq_batching_scalars);
    let eq_at_r = ring_switch_eq_eval(
        &eval_point_upper,
        &eq_batching_scalars,
        &basefold_challenges_rev,
    );

    // verify fri sumcheck consistency
    check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);

    Ok((eval_claims, eval_point))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            test_utils::{check_proof_save_load_consistency, random_eval_point, random_mles},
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

    const NUM_FRI_QUERIES: usize = 10;
    const UNPACKED_LOG_N: usize = 12;
    const INV_LOG_RATE: usize = 2;
    const NUM_MLES: usize = 3;

    type MT = MerkleTreeKeccak;

    fn run_batched_microlotus_prove_verify<F: Field, K: Field + ExtensionField<F>>(
        valid_proof: bool,
    ) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let packed_log_n = UNPACKED_LOG_N - K::LOG_DEGREE;

        let encoding_scheme: RandomFoldableCode<K> =
            RandomFoldableCode::new(packed_log_n, INV_LOG_RATE, &mut rng);

        let packed_mles = random_mles(&mut rng, packed_log_n, NUM_MLES);
        let eval_point = random_eval_point(&mut rng, UNPACKED_LOG_N); // over the extension field

        let eval_point_tensor = tensor_expand(&eval_point);
        let lifted_small_field_mles = packed_mles
            .iter()
            .map(|packed_mle| lift_unpacked_mle_coeffs(&unpack_mle(packed_mle)))
            .collect::<Vec<Vec<K>>>();

        let mut eval_claims = lifted_small_field_mles
            .iter()
            .map(|lifted_small_field_mle| inner_product(&eval_point_tensor, lifted_small_field_mle))
            .collect::<Vec<K>>();

        if !valid_proof {
            eval_claims[0] = eval_claims[0] + K::ONE;
        }

        let mut pcs = BatchedMicrolotus::<F, K, MT>::new(
            UNPACKED_LOG_N,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
        );

        // commit
        let mut prover_transcript = ProverTranscript::new();
        pcs.commit(&packed_mles, &encoding_scheme, &mut prover_transcript)
            .unwrap();

        pcs.set_eval_claims(eval_claims.clone());
        pcs.set_eval_point(eval_point.clone());
        pcs.set_mles(packed_mles);

        // generate proof
        pcs.prove(&encoding_scheme, &mut prover_transcript).unwrap();

        // verify
        let mut verifier_transcript = prover_transcript.to_verifier();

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

    fn verify_helper<F: Field, K: Field + ExtensionField<F>>(
        eval_claims: &Vec<K>,
        eval_point: &Vec<K>,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut VerifierTranscript<K>,
    ) {
        let (unaggregated_poly_commitments, aggregate_commitment, lambda_powers) =
            BatchedMicrolotus::<F, K, MT>::read_aggregate_commitment(NUM_MLES, transcript).unwrap();

        let (verified_eval_claim, verified_eval_point) =
            verify_batched_microlotus_non_interactive::<F, K, MT>(
                &unaggregated_poly_commitments,
                aggregate_commitment,
                lambda_powers,
                transcript,
                &encoding_scheme,
                INV_LOG_RATE,
                DEFAULT_ORACLE_SKIP,
                NUM_FRI_QUERIES,
            )
            .unwrap();

        for (i, eval_claim) in verified_eval_claim.iter().enumerate() {
            assert_eq!(*eval_claim, eval_claims[i]);
        }
        assert_eq!(verified_eval_point, *eval_point.clone());
    }

    #[test]
    fn test_batched_microlotus_trinomial_tower16_fp257_valid() {
        run_batched_microlotus_prove_verify::<Fp257, TrinomialTower16<Fp257>>(true);
    }
    #[test]
    fn test_batched_microlotus_trinomial_tower16_fp65537_valid() {
        run_batched_microlotus_prove_verify::<Fp65537, TrinomialTower16<Fp65537>>(true);
    }
    #[test]
    fn test_batched_microlotus_trinomial_tower8_fp257_valid() {
        run_batched_microlotus_prove_verify::<Fp257, TrinomialTower8<Fp257>>(true);
    }
    #[test]
    fn test_batched_microlotus_trinomial_tower8_fp65537_valid() {
        run_batched_microlotus_prove_verify::<Fp65537, TrinomialTower8<Fp65537>>(true);
    }
    #[test]
    fn test_batched_microlotus_odd_prime_tower16_fp257_valid() {
        run_batched_microlotus_prove_verify::<Fp257, OddPrimeTower16<Fp257>>(true);
    }

    #[test]
    #[should_panic]
    fn test_batched_microlotus_trinomial_tower16_fp257_invalid() {
        run_batched_microlotus_prove_verify::<Fp257, TrinomialTower16<Fp257>>(false);
    }
    #[test]
    #[should_panic]
    fn test_batched_microlotus_trinomial_tower16_fp65537_invalid() {
        run_batched_microlotus_prove_verify::<Fp65537, TrinomialTower16<Fp65537>>(false);
    }
    #[test]
    #[should_panic]
    fn test_batched_microlotus_trinomial_tower8_fp257_invalid() {
        run_batched_microlotus_prove_verify::<Fp257, TrinomialTower8<Fp257>>(false);
    }
    #[test]
    #[should_panic]
    fn test_batched_microlotus_trinomial_tower8_fp65537_invalid() {
        run_batched_microlotus_prove_verify::<Fp65537, TrinomialTower8<Fp65537>>(false);
    }
    #[test]
    #[should_panic]
    fn test_batched_microlotus_odd_prime_tower16_fp257_invalid() {
        run_batched_microlotus_prove_verify::<Fp257, OddPrimeTower16<Fp257>>(false);
    }
}
