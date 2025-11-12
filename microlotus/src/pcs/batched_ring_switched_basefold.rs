use crate::{
    field::{extension_field::ExtensionField, field::Field},
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::{inner_product, tensor_expand, Error}},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::{MerkleTree, KeccakDigest}},
    pcs::{
        tensor_algebra::TensorAlgebra, 
        ring_switching::{ring_switch_eq_indicator, unpack_mle}, 
        pcs::BatchedPCSProver, 
        basefold::check_fri_sumcheck_consistency,
        batched_basefold::{BatchedBasefold, verify_batched_basefold_non_interactive_proof},
    },
    profile,
};
use std::marker::PhantomData;

#[derive(Clone, Debug)]
pub struct PackedRingSwitchedBasefold<'a, F, K, MT>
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
    fri_folding_arities: Option<Vec<usize>>,
    batched_basefold_prover: Option<BatchedBasefold<'a, K, MT>>,
    _phantom: PhantomData<(F, K)>,
}

impl<'a, F, K, MT> PackedRingSwitchedBasefold<'a, F, K, MT>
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
        fri_folding_arities: Option<Vec<usize>>,
    ) -> Self {
        Self {
            packed_mles: None,   
            eval_point: None,
            eval_claims: None,
            small_field_log_n,
            inv_log_rate,
            num_fri_queries,
            fri_folding_arities,
            batched_basefold_prover: None, // wait to create basefold prover util commitment is made
            _phantom: PhantomData,
        }
    }

    // partially evaluate the small field mle at the upper variables
    pub fn compute_s_hat_v(subfield_mle: &[F], eval_point_upper: &[K], log_n: usize) -> Vec<K> {
        profile!("RingSwitchedPCS::compute_s_hat_v");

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

impl<'a, F, K, MT> BatchedPCSProver<'a, K, MT> for PackedRingSwitchedBasefold<'a, F, K, MT>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    fn commit(
        &mut self, 
        packed_mles: &Vec<Vec<K>>, 
        encoding_scheme: &'a RandomFoldableCode<K>, 
        transcript: &mut ProverTranscript<K>
    ) -> Result<(), Error> {
        let large_field_log_n = self.small_field_log_n - Self::KAPPA;

        // make commitment to packed mle
        self.batched_basefold_prover = Some(BatchedBasefold::<'a, K, MT>::new(
            large_field_log_n, self.inv_log_rate, self.num_fri_queries, self.fri_folding_arities.clone()));
            
        self.batched_basefold_prover.as_mut().unwrap().commit(packed_mles, encoding_scheme, transcript)?;

        Ok(())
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

    fn setup_sumcheck(&mut self, _eval_claims: Vec<K>, _mles: Vec<Vec<K>>, _transparent_mle: Vec<K>) { 
        unimplemented!(); // not used for rs basefold
    }
    
    /// prove ring switched pcs non-interactively. Assumes commitment has already been made
    /// and is stored within the transcript as the first message.
    /// consumes the pcs prover object, returns a verifier transcript
    fn prove_non_interactive(mut self, transcript: &mut ProverTranscript<K>) -> Result<(), Error> {
        profile!("RingSwitchedPCS::prove_non_interactive");

        let eval_claims = self.eval_claims.take().unwrap();
        let eval_point = self.eval_point.take().unwrap();
        let packed_mles = self.packed_mles.take().unwrap();

        // commit to eval claim and eval point
        transcript.write_field_vec(&eval_claims);
        transcript.write_field_vec(&eval_point);

        let eval_point_upper = &eval_point[K::LOG_DEGREE..];

        // let subfield_mle = unpack_mle(&packed_mle);
        let subfield_mles: Vec<Vec<F>> = packed_mles.iter().map(
            |packed_mle| unpack_mle(packed_mle)).collect();

        // partial eval of the small field mle at the upper variables
        let s_hat_vs = subfield_mles.iter().map(|subfield_mle| 
            Self::compute_s_hat_v(subfield_mle, eval_point_upper, self.small_field_log_n)).collect::<Vec<Vec<K>>>();
            // &subfield_mles, eval_point_upper, self.small_field_log_n);
        
        // #[cfg(debug_assertions)]
        // {
        //     use crate::pcs::ring_switching::lift_unpacked_mle_coeffs;
        //     debug_assert_eq!(
        //         inner_product(&lift_unpacked_mle_coeffs(&subfield_mle), &tensor_expand(&eval_point)), 
        //         eval_claim
        //     );
        //     debug_assert_eq!(
        //         inner_product(&s_hat_v, &tensor_expand(&eval_point[..K::LOG_DEGREE])), 
        //         eval_claim
        //     );
        // }

        // write s_hat_v to transcript
        for s_hat_v in &s_hat_vs {
            transcript.write_field_vec(&s_hat_v);
        }

        // basis decompose/recombine s_hat_v across opposite dimension
        let s_hat_us: Vec<Vec<K>> = s_hat_vs.iter().map(|s_hat_v| 
            TensorAlgebra::<F>::from_row_representation(s_hat_v.to_vec(), Self::RELATIVE_DEGREE)
            .decompose_transpose_recombine::<K>()).collect();

        // verifier samples batching scalars
        let batching_scalars = transcript.sample_field_vector(Self::KAPPA);
        let batching_scalars_tensor = tensor_expand(&batching_scalars);

        // The verifier is able to comptue the expected sumcheck claim for the final verification of
        // the ring switched pcs soundness agument from the existing message s_hat_v and available
        // transparent multilinears.
        // let verifier_computed_sumcheck_claim = inner_product(&s_hat_u, &batching_scalars_tensor);
        let verifier_computed_sumcheck_claims = s_hat_us.iter().map(|s_hat_u| 
            inner_product(s_hat_u, &batching_scalars_tensor)).collect::<Vec<K>>();

        let rs_eq_mle = ring_switch_eq_indicator(&eval_point_upper, &batching_scalars);

        // // prove basefold 
        // self.basefold_prover.as_mut().unwrap().setup_sumcheck(
        //     verifier_computed_sumcheck_claim, packed_mle, rs_eq_mle);

        // self.basefold_prover.take().unwrap().prove_non_interactive(transcript)?;

        self.batched_basefold_prover.as_mut().unwrap().setup_sumcheck(
            verifier_computed_sumcheck_claims, packed_mles, rs_eq_mle);
        self.batched_basefold_prover.take().unwrap().prove_non_interactive(transcript)?;

        Ok(())
    }
}

// Returns the verified eval claim if successful, otherwise returns an error
pub fn verify_batched_ring_switched_pcs_non_interactive<'a, F, K, MT>(
    packed_mle_commitments: &Vec<KeccakDigest>,
    transcript: &mut VerifierTranscript<K>,
    encoding_scheme: &'a RandomFoldableCode<K>,
    inv_log_rate: usize,
    fri_folding_arities: Option<Vec<usize>>,
    num_fri_queries: usize,
) -> Result<(Vec<K>, Vec<K>), Error>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    profile!("verify_ring_switched_pcs_non_interactive");
  
    let kappa = K::LOG_DEGREE;
    let relative_degree = 1 << K::LOG_DEGREE; 

    let num_mles = packed_mle_commitments.len();

    let lambda = transcript.sample_field_elm();

    let lambda_powers = (0..num_mles).fold(vec![lambda], |mut acc, i| { acc.push(acc[i] * lambda); acc });

    let aggregate_commitment = BatchedBasefold::<K, MT>::read_commitment(transcript)?;

    // read eval claim and eval point from transcript
    let eval_claims = transcript.read_field_vec();
    let eval_point = transcript.read_field_vec();

    // read s_hat_v from transcript
    let s_hat_vs: Vec<Vec<K>> = (0..num_mles).map(|_| 
        transcript.read_field_vec()).collect();

    // The dot product of the partial eval of the small field mle at the upper variables (s_hat_v)
    // with the eq partially specialized at the lower variables should be equal to the full eval of
    // the small field mle
    let eval_point_lower = &eval_point[..kappa];
    let eval_point_lower_tensor = tensor_expand(eval_point_lower);

    // let eval_claim_via_s_hat_v = inner_product(&eval_point_lower_tensor, &s_hat_v);
    let eval_claims_via_s_hat_vs = s_hat_vs.iter().map(|s_hat_v| 
        inner_product(s_hat_v, &eval_point_lower_tensor)).collect::<Vec<K>>();

    // The verifier checks that s_hat_v is consistent with the eval claim.
    // assert_eq!(eval_claim_via_s_hat_v, eval_claim);
    for (i, eval_claim) in eval_claims.iter().enumerate() {
        assert_eq!(eval_claims_via_s_hat_vs[i], *eval_claim);
    }

    // retrieve batching scalars from transcript
    let batching_scalars = transcript.sample_field_vector(kappa);
    let batching_scalars_tensor = tensor_expand(&batching_scalars);

    // basis decompose/recombine s_hat_v across opposite dimension
    let s_hat_us: Vec<Vec<K>> = s_hat_vs.iter().map(|s_hat_v| 
        TensorAlgebra::<F>::from_row_representation(s_hat_v.to_vec(), relative_degree)
        .decompose_transpose_recombine::<K>()).collect();

    // The verifier is able to compute the expected sumcheck claim for the final verification of
    // the ring switched pcs soundness agument from the existing message s_hat_v and available
    // transparent multilinears.

    // let verifier_computed_sumcheck_claim = inner_product(&s_hat_u, &batching_scalars_tensor);
    let verifier_computed_sumcheck_claims = s_hat_us.iter().map(|s_hat_u| 
        inner_product(s_hat_u, &batching_scalars_tensor)).collect::<Vec<K>>();

    let eval_point_upper = &eval_point[kappa..];

    let small_field_log_n = eval_point.len();
    let large_field_log_n = small_field_log_n - kappa;

    // verify interleaved fri sumcheck
    // let (fri_final_oracle, sumcheck_final_claim, challenges) = verify_basefold_non_interactive_proof(
    //     verifier_computed_sumcheck_claim,
    //     large_field_log_n,
    //     num_fri_queries,
    //     fri_folding_arities,
    //     &encoding_scheme,
    //     transcript,
    //     packed_mle_commitment
    // );

   let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) = verify_batched_basefold_non_interactive_proof(
        &packed_mle_commitments,
        aggregate_commitment,
        lambda_powers,
        verifier_computed_sumcheck_claims,
        large_field_log_n,
        inv_log_rate,
        num_mles,
        num_fri_queries,
        fri_folding_arities,
        &encoding_scheme,
        transcript,
    ).unwrap();

    // ! there is a way more succint way to do this eq eval
    // For the ring switch PCS, we need to compute the equality indicator evaluation
    // using the batching scalars and the evaluation point upper part
    let rs_eq_mle = ring_switch_eq_indicator(&eval_point_upper, &batching_scalars);
    let mut folded = rs_eq_mle;
    for r in basefold_challenges {
        let half = folded.len() / 2;
        folded = (0..half)
            .map(|i| folded[i] + (folded[i + half] - folded[i]) * r)
            .collect::<Vec<K>>();
    }
    assert_eq!(folded.len(), 1);
    let eq_at_r = folded[0];

    // verify fri sumcheck consistency
    check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);

    Ok((eval_claims, eval_point))
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{extension_field::ExtensionField, fermat::FermatPrimeField, fermat_tower::FermatTower},
        core::utils::{inner_product, tensor_expand},
        iopp::merkle_tree::MerkleTreeKeccak,
        pcs::ring_switching::lift_unpacked_mle_coeffs,
    };

    const NUM_FRI_QUERIES: usize = 10;
    const SMALL_FIELD_LOG_N: usize = 12;
    const LARGE_FIELD_LOG_N: usize = SMALL_FIELD_LOG_N - K::LOG_DEGREE;
    const INV_LOG_RATE: usize = 2;
    const RFC_SEED: u64 = 0;
    const NUM_MLES: usize = 3;

    // large and small field types
    type F = FermatPrimeField;
    type K = FermatTower<F>;
    type MT = MerkleTreeKeccak;

    fn run_batched_rs_basefold_prove_and_verify(valid_proof: bool) {
        let mut rng = StdRng::seed_from_u64(0u64);

        // extension degree parameters
        let large_field_log_n = SMALL_FIELD_LOG_N - K::LOG_DEGREE;
        
        let encoding_scheme: RandomFoldableCode<K> =
            RandomFoldableCode::new(LARGE_FIELD_LOG_N, INV_LOG_RATE, RFC_SEED);
        
        let packed_mles = (0..NUM_MLES).map(|_| 
            (0..(1 << large_field_log_n)).map(|_| K::random(&mut rng)).collect::<Vec<K>>()
        ).collect::<Vec<Vec<K>>>();

        // eval point over the large field
        let eval_point = (0..SMALL_FIELD_LOG_N)
            .map(|_| K::random(&mut rng)).collect::<Vec<K>>();

        let eval_point_tensor = tensor_expand(&eval_point);
        let lifted_small_field_mles = packed_mles.iter().map(|packed_mle| 
            lift_unpacked_mle_coeffs(&unpack_mle(packed_mle))).collect::<Vec<Vec<K>>>();

        let mut eval_claims = lifted_small_field_mles.iter().map(|lifted_small_field_mle| 
            inner_product(&eval_point_tensor, lifted_small_field_mle)).collect::<Vec<K>>();

        if !valid_proof { eval_claims[0] = eval_claims[0] + K::ONE; }

        println!("small field log n: {:?}", SMALL_FIELD_LOG_N);
        let mut pcs = PackedRingSwitchedBasefold::<'_, F, K, MT>::new(
            SMALL_FIELD_LOG_N, INV_LOG_RATE, NUM_FRI_QUERIES, None);

        // commit 
        let mut prover_transcript = ProverTranscript::new(0u64);
        pcs.commit(&packed_mles, &encoding_scheme, &mut prover_transcript).unwrap();

        pcs.set_eval_claims(eval_claims.clone());
        pcs.set_eval_point(eval_point.clone());
        pcs.set_mles(packed_mles);

        // generate proof
        pcs.prove_non_interactive(&mut prover_transcript).unwrap();

        // verify
        let mut verifier_transcript = prover_transcript.to_verifier();

        let packed_mle_commitments = (0..NUM_MLES).map(|_|
            PackedRingSwitchedBasefold::<F, K, MT>::read_commitment(
                &mut verifier_transcript).unwrap()).collect::<Vec<KeccakDigest>>();

        let (verified_eval_claim, verified_eval_point) = 
        verify_batched_ring_switched_pcs_non_interactive::<F, K, MT>(
                &packed_mle_commitments, &mut verifier_transcript, &encoding_scheme, INV_LOG_RATE, None, NUM_FRI_QUERIES).unwrap();

        // assert_eq!(verified_eval_claim, eval_claim);
        for (i, eval_claim) in verified_eval_claim.iter().enumerate() {
            assert_eq!(*eval_claim, eval_claims[i]);
        }
        assert_eq!(verified_eval_point, eval_point);
    }
    
    #[test]
    fn test_ring_switched_pcs_non_interactive_valid_proof() {
        run_batched_rs_basefold_prove_and_verify(true);
    }

    #[test]
    #[should_panic]
    fn test_ring_switched_pcs_non_interactive_invalid_proof() {
        run_batched_rs_basefold_prove_and_verify(false);
    }
}
