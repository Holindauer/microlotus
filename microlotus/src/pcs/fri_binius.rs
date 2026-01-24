use crate::{
    field::{extension_field::ExtensionField, field::Field}, core::{transcript::{ProverTranscript, VerifierTranscript}, 
    utils::{inner_product, tensor_expand, tensor_expand_in_place, Error}}, profile,

    
    iopp::{rfc_prebuilt_table::RandomFoldableCode, merkle_tree::{MerkleTree, KeccakDigest}},
    pcs::{
        tensor_algebra::TensorAlgebra, ring_switching::{ring_switch_eq_indicator, ring_switch_eq_eval, unpack_mle}, 
        pcs::PCSProver,
        basefold::{verify_basefold_non_interactive_proof, check_fri_sumcheck_consistency, Basefold},
    },
};
use std::marker::PhantomData;

#[derive(Clone, Debug)]
pub struct FRIBinius<F, K, MT>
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
    basefold_prover: Option<Basefold<K, MT>>,
    _phantom: PhantomData<(F, K)>,
}

/// FRI-Binius is a polynomial commitment scheme for openings of a multilinear defined over the 
/// base field of an extension field to be opened at a point over the extension field. The original
/// FRI-Binius PCS uses the additive NTT instead of reed-soloman codes for FRI commitments. This 
/// is because reed-solomn codes will not work if the alphabet size of the field is smaller than 
/// the message being encoded. The DP24 use of the additive NTT is tailored for the context of 
/// binary fields / towers of binary fields. However, the target field for this implementation is 
/// Z_257, which is not a binary field and also results into the same issue were we to use reed 
/// soloman codes. As a result, we use field agnostic random foldable codes instead. 
/// 
/// The mechanics of FRI-Binius fall into two main phases. First, the prover commits to the packed
/// multilinear extension. Packing refers to a straightforward concatenation of chunks of lagrange 
/// coefficients of the mle into extension field elements. The prover then sends a partial eval of 
/// the unpacked mle at the upper variables of the eval point to the verifier. This accomplishes a
/// complete argument, but not soundness. 
/// 
/// To resolve the soundness error, FRI-Binius uses the ring-switching technique to first basis 
/// decompose the elements of the partial eval at the upper variables into a 2D matrix of subfield 
/// elements. This matrix is transposed and recombined. There is a clever algebraic manipulation 
/// from the paper that relates an eval of the packed MLE to this basis decomposition/recombination.
/// This opening is performed using basefold over the extension.
/// 
/// The notation is somewhat dense, so it is left out here. But for full details, refer to the paper
/// 
/// https://eprint.iacr.org/2024/504.pdf
impl<F, K, MT> FRIBinius<F, K, MT>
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
        Self {
            packed_mle: None,   
            eval_point: None,
            eval_claim: None,
            small_field_log_n,
            inv_log_rate,
            num_fri_queries,
            target_oracle_skip_arity,
            basefold_prover: None, // wait to create basefold prover util commitment is made
            _phantom: PhantomData,
        }
    }

    // partially evaluate the small field mle at the upper variables
    pub fn compute_s_hat_v(subfield_mle: &[F], eval_point_upper: &[K], log_n: usize) -> Vec<K> {
        profile!("FRIBinius::compute_s_hat_v");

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

impl<F, K, MT> PCSProver<K, MT> for FRIBinius<F, K, MT>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    fn commit(
        &mut self, 
        packed_mle: &Vec<K>, 
        encoding_scheme: &RandomFoldableCode<K>, 
        transcript: &mut ProverTranscript<K>
    ) -> Result<(), Error> {
        let large_field_log_n = self.small_field_log_n - Self::KAPPA;

        // make commitment to packed mle
        self.basefold_prover = Some(Basefold::<K, MT>::new(
            large_field_log_n, self.inv_log_rate, self.num_fri_queries, self.target_oracle_skip_arity));
            
        self.basefold_prover.as_mut().unwrap().commit(packed_mle, encoding_scheme, transcript)?;

        Ok(())
    }

    fn accept_commitment(&mut self, commitment: (Vec<u8>, Vec<K>, MT), transcript: &mut ProverTranscript<K>) -> Result<(), Error> {
        self.basefold_prover.as_mut().unwrap().accept_commitment(commitment, transcript)?;
        Ok(())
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
    
    /// prove ring switched pcs non-interactively. Assumes commitment has already been made
    /// and is stored within the transcript as the first message.
    /// consumes the pcs prover object, returns a verifier transcript
    fn prove(mut self, encoding_scheme: &RandomFoldableCode<K>, transcript: &mut ProverTranscript<K>) -> Result<(), Error> {
        profile!("RingSwitchedPCS::prove");

        let eval_claim = self.eval_claim.take().unwrap();
        let eval_point = self.eval_point.take().unwrap();
        let packed_mle = self.packed_mle.take().unwrap();

        // commit to eval claim and eval point
        transcript.write_field_elm(eval_claim);
        transcript.write_field_vec(&eval_point);

        let eval_point_upper = &eval_point[K::LOG_DEGREE..];

        let subfield_mle = unpack_mle(&packed_mle);

        // partial eval of the small field mle at the upper variables
        let s_hat_v = Self::compute_s_hat_v(
            &subfield_mle, eval_point_upper, self.small_field_log_n);
        
        #[cfg(debug_assertions)]
        {
            use crate::pcs::ring_switching::lift_unpacked_mle_coeffs;
            debug_assert_eq!(
                inner_product(&lift_unpacked_mle_coeffs(&subfield_mle), &tensor_expand(&eval_point)), 
                eval_claim
            );
            debug_assert_eq!(
                inner_product(&s_hat_v, &tensor_expand(&eval_point[..K::LOG_DEGREE])), 
                eval_claim
            );
        }

        // write s_hat_v to transcript
        transcript.write_field_vec(&s_hat_v);

        // basis decompose/recombine s_hat_v across opposite dimension
        let s_hat_u = TensorAlgebra::<F>::from_row_representation(s_hat_v, Self::RELATIVE_DEGREE)
            .decompose_transpose_recombine::<K>();

        // verifier samples batching scalars
        let batching_scalars = transcript.sample_field_vector(Self::KAPPA);
        let batching_scalars_tensor = tensor_expand(&batching_scalars);

        // The verifier is able to comptue the expected sumcheck claim for the final verification of
        // the ring switched pcs soundness agument from the existing message s_hat_v and available
        // transparent multilinears.
        let verifier_computed_sumcheck_claim = inner_product(&s_hat_u, &batching_scalars_tensor);

        let rs_eq_mle = ring_switch_eq_indicator(&eval_point_upper, &batching_scalars);

        // prove basefold 
        self.basefold_prover.as_mut().unwrap().setup_sumcheck(
            verifier_computed_sumcheck_claim, packed_mle, rs_eq_mle);

        self.basefold_prover.take().unwrap().prove(encoding_scheme, transcript)?;

        Ok(())
    }
}

// Returns the verified eval claim if successful, otherwise returns an error
pub fn verify_fri_binius_non_interactive<'a, F, K, MT>(
    packed_mle_commitment: KeccakDigest,
    transcript: &mut VerifierTranscript<K>,
    encoding_scheme: &'a RandomFoldableCode<K>,
    target_oracle_skip_arity: usize,
    num_fri_queries: usize,
) -> Result<(K, Vec<K>, KeccakDigest), Error>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    profile!("verify_fri_binius_non_interactive");
  
    let kappa = K::LOG_DEGREE;
    let relative_degree = 1 << K::LOG_DEGREE; 

    // read eval claim and eval point from transcript
    let eval_claim = transcript.read_field_elm();
    let eval_point = transcript.read_field_vec();

    // read s_hat_v from transcript
    let s_hat_v = transcript.read_field_vec();

    // The dot product of the partial eval of the small field mle at the upper variables (s_hat_v)
    // with the eq partially specialized at the lower variables should be equal to the full eval of
    // the small field mle
    let eval_point_lower = &eval_point[..kappa];
    let eval_point_lower_tensor = tensor_expand(eval_point_lower);

    let eval_claim_via_s_hat_v = inner_product(&eval_point_lower_tensor, &s_hat_v);

    // The verifier checks that s_hat_v is consistent with the eval claim.
    assert_eq!(eval_claim_via_s_hat_v, eval_claim);

    // retrieve batching scalars from transcript
    let batching_scalars = transcript.sample_field_vector(kappa);
    let batching_scalars_tensor = tensor_expand(&batching_scalars);

    // basis decompose/recombine s_hat_v across opposite dimension
    let s_hat_u = TensorAlgebra::<F>::from_row_representation(s_hat_v, relative_degree)
        .decompose_transpose_recombine::<K>();

    // The verifier is able to compute the expected sumcheck claim for the final verification of
    // the ring switched pcs soundness agument from the existing message s_hat_v and available
    // transparent multilinears.
    let verifier_computed_sumcheck_claim = inner_product(&s_hat_u, &batching_scalars_tensor);

    let eval_point_upper = &eval_point[kappa..];

    let small_field_log_n = eval_point.len();
    let large_field_log_n = small_field_log_n - kappa;

    // verify interleaved fri sumcheck
    let (fri_final_oracle, sumcheck_final_claim, challenges) = verify_basefold_non_interactive_proof(
        verifier_computed_sumcheck_claim,
        large_field_log_n,
        num_fri_queries,
        target_oracle_skip_arity,
        &encoding_scheme,
        transcript,
        packed_mle_commitment
    );

    let mut challenges_rev = challenges.to_vec();
    challenges_rev.reverse();

    let mut eq_batching_scalars = vec![K::ZERO; 1 << K::LOG_DEGREE];
    tensor_expand_in_place(&batching_scalars, &mut eq_batching_scalars);
    let eq_at_r = ring_switch_eq_eval(&eval_point_upper, &eq_batching_scalars, &challenges_rev);

    // verify fri sumcheck consistency
    check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);

    Ok((eval_claim, eval_point, packed_mle_commitment))
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{extension_field::ExtensionField, trinomial_tower::{TrinomialTower16, TrinomialTower8}, odd_prime_tower::OddPrimeTower16, fermat::{Fp257, Fp65537}},
        core::{utils::{inner_product, tensor_expand}, test_utils::{check_proof_save_load_consistency, random_mle, random_eval_point}},
        iopp::{merkle_tree::MerkleTreeKeccak, fri::DEFAULT_ORACLE_SKIP},
        pcs::ring_switching::lift_unpacked_mle_coeffs,
    };

    const NUM_FRI_QUERIES: usize = 10;
    const UNPACKED_LOG_N: usize = 12;
    const INV_LOG_RATE: usize = 2;

    // large and small field types
    type MT = MerkleTreeKeccak;

    fn fri_binius_prove_verify<F: Field, K: Field + ExtensionField<F>>(valid_proof: bool) {
        let mut rng = StdRng::seed_from_u64(0u64);

        // extension degree parameters
        let packed_log_n = UNPACKED_LOG_N - K::LOG_DEGREE;
        
        let encoding_scheme: RandomFoldableCode<K> = RandomFoldableCode::new(packed_log_n, INV_LOG_RATE, &mut rng);
        
        let packed_mle = random_mle(&mut rng, packed_log_n);
        let eval_point = random_eval_point(&mut rng, UNPACKED_LOG_N); // over the extension field

        let eq_eval_point = tensor_expand(&eval_point);
        let lifted_small_field_mle = lift_unpacked_mle_coeffs(&unpack_mle(&packed_mle));

        // expected eval of the small field mle at the full eval point
        let eval_claim = match valid_proof {
            true => inner_product(&eq_eval_point, &lifted_small_field_mle),
            false => inner_product(&eq_eval_point, &lifted_small_field_mle) + K::ONE,
        };

        let mut pcs = FRIBinius::<F, K, MT>::new(
            UNPACKED_LOG_N, INV_LOG_RATE, NUM_FRI_QUERIES, DEFAULT_ORACLE_SKIP);

        // commit 
        let mut prover_transcript = ProverTranscript::new();
        pcs.commit(&packed_mle, &encoding_scheme, &mut prover_transcript).unwrap();

        pcs.set_eval_claim(eval_claim);
        pcs.set_eval_point(eval_point.clone());
        pcs.set_mle(packed_mle);

        // generate proof
        pcs.prove(&encoding_scheme, &mut prover_transcript).unwrap();

        // verify
        let mut verifier_transcript = prover_transcript.to_verifier();

        // save/load the proof before verifying the in memory proof
        let mut loaded_transcript = check_proof_save_load_consistency(&verifier_transcript);

        // verify both the in memory and loaded proofs
        verify_helper(eval_claim, &eval_point, &encoding_scheme, &mut verifier_transcript);
        verify_helper(eval_claim, &eval_point, &encoding_scheme, &mut loaded_transcript);
    }

    fn verify_helper<F: Field, K: Field + ExtensionField<F>>(
        eval_claim: K, 
        eval_point: &Vec<K>, 
        encoding_scheme: &RandomFoldableCode<K>, 
        transcript: &mut VerifierTranscript<K>,
    ) {
        // read loaded commitment
        let packed_mle_commitment = FRIBinius::<F, K, MT>::read_commitment(transcript).unwrap();

        // verify loaded proof
        let (verified_eval_claim, verified_eval_point, _verified_packed_mle_commitment) = 
            verify_fri_binius_non_interactive::<F, K, MT>(
                packed_mle_commitment, transcript, &encoding_scheme, DEFAULT_ORACLE_SKIP, NUM_FRI_QUERIES).unwrap();
        
        assert_eq!(verified_eval_claim, eval_claim);
        assert_eq!(verified_eval_point, *eval_point.clone());
    }
    
    #[test] fn test_fri_binius_trinomial_tower16_fp257_valid() { fri_binius_prove_verify::<Fp257, TrinomialTower16<Fp257>>(true); }
    #[test] fn test_fri_binius_trinomial_tower8_fp257_valid() { fri_binius_prove_verify::<Fp257, TrinomialTower8<Fp257>>(true); }
    #[test] fn test_fri_binius_trinomial_tower16_fp65537_valid() { fri_binius_prove_verify::<Fp65537, TrinomialTower16<Fp65537>>(true); }
    #[test] fn test_fri_binius_trinomial_tower8_fp65537_valid() { fri_binius_prove_verify::<Fp65537, TrinomialTower8<Fp65537>>(true); }
    #[test] fn test_fri_binius_odd_prime_tower16_fp257_valid() { fri_binius_prove_verify::<Fp257, OddPrimeTower16<Fp257>>(true); }


    #[test] #[should_panic] fn test_fri_binius_trinomial_tower16_fp257_invalid() { fri_binius_prove_verify::<Fp257, TrinomialTower16<Fp257>>(false); }
    #[test] #[should_panic] fn test_fri_binius_trinomial_tower8_fp257_invalid() { fri_binius_prove_verify::<Fp257, TrinomialTower8<Fp257>>(false); }
    #[test] #[should_panic] fn test_fri_binius_trinomial_tower16_fp65537_invalid() { fri_binius_prove_verify::<Fp65537, TrinomialTower16<Fp65537>>(false); }
    #[test] #[should_panic] fn test_fri_binius_trinomial_tower8_fp65537_invalid() { fri_binius_prove_verify::<Fp65537, TrinomialTower8<Fp65537>>(false); }
    #[test] #[should_panic] fn test_fri_binius_odd_prime_tower16_fp257_invalid() { fri_binius_prove_verify::<Fp257, OddPrimeTower16<Fp257>>(false); }
}
