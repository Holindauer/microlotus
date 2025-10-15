use crate::{
    pcs::{
        basefold::{
            check_fri_sumcheck_consistency,Basefold, 
            BasefoldProver, 
            verify_basefold_non_interactive_proof_commitments_already_read
        },
        pcs::PCSProver,
    },
    field::{extension_field::ExtensionField, field::Field},
    random_foldable_code::RandomFoldableCode,
    tensor_algebra::TensorAlgebra,
    transcript::{ProverTranscript, VerifierTranscript},
    utils::{inner_product, tensor_expand, Error},
    profile,
    merkle_tree::{MerkleTreeKeccak, KeccakDigest}
};
use std::marker::PhantomData;

#[derive(Clone, Debug)]
pub struct RingSwitchedPCS<K, L>
where
    K: Field,
    L: Field + ExtensionField<K>,
{
    packed_mle: Vec<L>,
    eval_point: Vec<L>,
    eval_claim: L,
    small_field_log_n: usize,
    inv_log_rate: usize,
    num_fri_queries: usize,
    encoding_scheme: RandomFoldableCode<L>,
    _phantom: PhantomData<(K, L)>,
}

impl<K, L> RingSwitchedPCS<K, L>
where
    K: Field,
    L: Field + ExtensionField<K>,
{
    // for GF(257^16)
    const RELATIVE_DEGREE: usize = 1 << L::LOG_DEGREE;
    const KAPPA: usize = L::LOG_DEGREE;

    pub fn new(
        packed_mle: Vec<L>,
        eval_point: Vec<L>,
        eval_claim: L,
        small_field_log_n: usize,
        inv_log_rate: usize,
        num_fri_queries: usize,
        encoding_scheme: RandomFoldableCode<L>,
    ) -> Self {
        assert_eq!(packed_mle.len(), 1 << (small_field_log_n - L::LOG_DEGREE));

        Self {
            packed_mle,
            eval_point,
            eval_claim,
            small_field_log_n,
            inv_log_rate,
            num_fri_queries,
            encoding_scheme,
            _phantom: PhantomData,
        }
    }

    pub fn commit(        
        // mle: &Vec<F>,
        // log_n: usize,
        // inv_log_rate: usize,
        // encoding_scheme: &'a RandomFoldableCode<F>,
        // transcript: &mut ProverTranscript<F>
    ) {
    }

    pub fn set_eval_claim(&mut self, eval_claim: L, mle: Vec<L>, transparent_mle: Vec<L>) {
        // self.eval_claim = eval_claim;
        // self.packed_mle = mle;
        // self.transparent_mle = transparent_mle;
    }

    /// prove ring switched pcs non-interactively
    /// consumes the pcs prover object, returns a verifier transcript
    pub fn prove_non_interactive(self, transcript: &mut ProverTranscript<L>) -> Result<(), Error> {
        profile!("RingSwitchedPCS::prove_non_interactive");

        let large_field_log_n = self.small_field_log_n - Self::KAPPA;

        // Create basefold prover
        let mut basefold_prover: Basefold<'_, L, MerkleTreeKeccak> = Basefold::commit(
            &self.packed_mle,
            large_field_log_n,
            self.inv_log_rate,
            &self.encoding_scheme,
            transcript,
            self.num_fri_queries,
        );

        // commit to eval claim and eval point
        transcript.write_field_elm(self.eval_claim);
        transcript.write_field_vec(&self.eval_point);

        let eval_point_upper = &self.eval_point[Self::KAPPA..];

        let small_field_mle = large_to_small_field_mle(&self.packed_mle);

        // partial eval of the small field mle at the upper variables
        let s_hat_v =
            Self::compute_s_hat_v(&small_field_mle, eval_point_upper, self.small_field_log_n);

        // write s_hat_v to transcript
        transcript.write_field_vec(&s_hat_v);

        // basis decompose/recombine s_hat_v across opposite dimension
        let s_hat_u = TensorAlgebra::<K>::from_row_representation(s_hat_v, Self::RELATIVE_DEGREE)
            .decompose_transpose_recombine::<L>();

        // verifier samples batching scalars
        let batching_scalars = transcript.sample_field_vector(Self::KAPPA);

        let batching_scalars_tensor = tensor_expand(&batching_scalars);

        // The verifier is able to comptue the expected sumcheck claim for the final verification of
        // the ring switched pcs soundness agument from the existing message s_hat_v and available
        // transparent multilinears.
        let verifier_computed_sumcheck_claim = inner_product(&s_hat_u, &batching_scalars_tensor);

        let rs_eq_mle = ring_switch_eq_indicator(&eval_point_upper, &batching_scalars);


        basefold_prover.set_eval_claim(
            verifier_computed_sumcheck_claim, self.packed_mle, rs_eq_mle);

        basefold_prover.prove_non_interactive(transcript)?;

        Ok(())
    }

    // partially evaluate the small field mle at the upper variables
    pub fn compute_s_hat_v(small_field_mle: &[K], eval_point_upper: &[L], log_n: usize) -> Vec<L> {
        profile!("RingSwitchedPCS::compute_s_hat_v");

        assert_eq!(1 << log_n, small_field_mle.len());
        let n_upper = small_field_mle.len() / Self::RELATIVE_DEGREE;

        let eq_upper = tensor_expand(eval_point_upper);

        let mut s_hat_v = vec![L::ZERO; Self::RELATIVE_DEGREE];
        for j in 0..Self::RELATIVE_DEGREE {
            let mut acc = L::ZERO;
            for u in 0..n_upper {
                let k_elm = small_field_mle[u * Self::RELATIVE_DEGREE + j];
                acc += L::lift(k_elm) * eq_upper[u];
            }
            s_hat_v[j] = acc;
        }

        s_hat_v
    }
}

pub fn ring_switch_eq_indicator<K, L>(z_values: &[L], batching_scalars: &[L]) -> Vec<L>
where
    K: Field,
    L: Field + ExtensionField<K>,
{
    profile!("ring_switch_eq_indicator");
    
    let z_values_tensor = tensor_expand(z_values);
    let batching_scalars_tensor = tensor_expand(batching_scalars);

    let hypercube_vertices = 1 << z_values.len();
    let mut rs_eq_mle = vec![L::ZERO; hypercube_vertices];

    for hypercube_vertex in 0..hypercube_vertices {
        let basis_decomposition = L::basis_decompose(z_values_tensor[hypercube_vertex]);
        for (index, small_field_elm) in basis_decomposition.enumerate() {
            rs_eq_mle[hypercube_vertex] +=
                batching_scalars_tensor[index] * L::lift(small_field_elm);
        }
    }

    rs_eq_mle
}

/// decomposes a packed multilinear extension into the concatenation of its subfield basis decompositions
pub fn large_to_small_field_mle<K, L>(packed_mle: &[L]) -> Vec<K>
where
    K: Field,
    L: Field + ExtensionField<K>,
{
    profile!("large_to_small_field_mle");
    packed_mle
        .iter()
        .flat_map(|&elm| L::basis_decompose(elm))
        .collect()
}

/// lifts each coefficient of a small field multilinear extension to the large field
#[allow(dead_code)]
pub fn lift_small_to_large_field<K, L>(small_field_mle: &[K]) -> Vec<L>
where
    K: Field,
    L: Field + ExtensionField<K>,
{
    profile!("lift_small_to_large_field");
    small_field_mle.iter().map(|&elm| L::lift(elm)).collect()
}

pub fn verify_ring_switched_pcs_non_interactive<K, L>(
    transcript: &mut VerifierTranscript<L>,
    encoding_scheme: RandomFoldableCode<L>,
    num_fri_queries: usize,
) -> Result<(), Error>
where
    K: Field,
    L: Field + ExtensionField<K>,
{
    profile!("verify_ring_switched_pcs_non_interactive");

    let packed_mle_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());
    
    let kappa = L::LOG_DEGREE;
    let relative_degree = 1 << L::LOG_DEGREE; 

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
    let s_hat_u = TensorAlgebra::<K>::from_row_representation(s_hat_v, relative_degree)
        .decompose_transpose_recombine::<L>();

    // The verifier is able to compute the expected sumcheck claim for the final verification of
    // the ring switched pcs soundness agument from the existing message s_hat_v and available
    // transparent multilinears.
    let verifier_computed_sumcheck_claim = inner_product(&s_hat_u, &batching_scalars_tensor);

    let eval_point_upper = &eval_point[kappa..];

    let small_field_log_n = eval_point.len();
    let large_field_log_n = small_field_log_n - kappa;

    // verify interleaved fri sumcheck
    let (fri_final_oracle, sumcheck_final_claim, challenges) = verify_basefold_non_interactive_proof_commitments_already_read(
        verifier_computed_sumcheck_claim,
        large_field_log_n,
        num_fri_queries,
        &encoding_scheme,
        transcript,
        packed_mle_commit,
    );

    // ! there is a way more succint way to do this eq eval
    // For the ring switch PCS, we need to compute the equality indicator evaluation
    // using the batching scalars and the evaluation point upper part
    let rs_eq_mle = ring_switch_eq_indicator(&eval_point_upper, &batching_scalars);
    let mut folded = rs_eq_mle;
    for r in challenges {
        let half = folded.len() / 2;
        folded = (0..half)
            .map(|i| folded[i] + (folded[i + half] - folded[i]) * r)
            .collect::<Vec<L>>();
    }
    assert_eq!(folded.len(), 1);
    let eq_at_r = folded[0];

    // verify fri sumcheck consistency
    check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{extension_field::ExtensionField, fermat::FermatPrimeField, fermat_tower::FermatTower},
        utils::{inner_product, tensor_expand},
    };

    const NUM_FRI_QUERIES: usize = 10;

    // large and small field types
    type K = FermatPrimeField;
    type L = FermatTower<K>;

    fn setup_ring_switched_pcs(valid_claim: bool) -> RingSwitchedPCS<K, L> {
        let mut rng = StdRng::seed_from_u64(0);

        // extension degree parameters
        let small_field_log_n = 12;
        let kappa = L::LOG_DEGREE;
        let large_field_log_n = small_field_log_n - kappa;
        let inv_log_rate = 2;

        // packed mle
        let packed_mle = (0..(1 << large_field_log_n))
            .map(|_| L::random(&mut rng))
            .collect::<Vec<L>>();

        // eval point over the large field
        let eval_point = (0..small_field_log_n)
            .map(|_| L::random(&mut rng))
            .collect::<Vec<L>>();

        let eval_point_tensor = tensor_expand(&eval_point);
        let lifted_small_field_mle =
            lift_small_to_large_field(&large_to_small_field_mle(&packed_mle));

        // expected eval of the small field mle at the full eval point
        let eval_claim = if valid_claim {
            inner_product(&eval_point_tensor, &lifted_small_field_mle)
        } else {
            inner_product(&eval_point_tensor, &lifted_small_field_mle) + L::ONE
        };

        // Create encoding scheme for FRI
        let encoding_scheme: RandomFoldableCode<L> =
            RandomFoldableCode::new(large_field_log_n, inv_log_rate, &mut rng);

        let num_fri_queries = 20;

        RingSwitchedPCS::new(
            packed_mle.clone(),
            eval_point.clone(),
            eval_claim,
            small_field_log_n,
            inv_log_rate,
            num_fri_queries,
            encoding_scheme,
        )
    }
    
    #[test]
    fn test_ring_switched_pcs_non_interactive_valid_proof() {
        let valid_claim = true;
        let pcs = setup_ring_switched_pcs(valid_claim);
        let encoding_scheme = pcs.encoding_scheme.clone();

        let mut prover_transcript = ProverTranscript::new(0u64);
        pcs.prove_non_interactive(&mut prover_transcript).unwrap();

        let mut verifier_transcript = prover_transcript.to_verifier();
        verify_ring_switched_pcs_non_interactive(
            &mut verifier_transcript, encoding_scheme, NUM_FRI_QUERIES).unwrap();
    }

    #[test]
    #[should_panic]
    fn test_ring_switched_pcs_non_interactive_invalid_proof() {
        let valid_claim = false;
        let pcs = setup_ring_switched_pcs(valid_claim);
        let encoding_scheme = pcs.encoding_scheme.clone();

        let mut prover_transcript = ProverTranscript::new(0u64);
        pcs.prove_non_interactive(&mut prover_transcript).unwrap();

        let mut verifier_transcript = prover_transcript.to_verifier();
        verify_ring_switched_pcs_non_interactive(
            &mut verifier_transcript, encoding_scheme, NUM_FRI_QUERIES).unwrap();
    }
}
