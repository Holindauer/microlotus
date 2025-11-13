use crate::{
    field::{Field, extension_field::ExtensionField},
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::Error},
    iopp::{merkle_tree::{MerkleTree, KeccakDigest}, random_foldable_code::RandomFoldableCode},
    pcs::{
        ring_switched_basefold::{RingSwitchedBasefold, verify_ring_switched_pcs_non_interactive}, 
        pcs::{PCSProver, BatchedPCSProver},
        ring_switching::{unlift_mle_coeffs, pack_mle},
        batched_ring_switched_basefold::verify_batched_ring_switched_pcs_non_interactive
    },
    snark::speedy_spartan::SpeedySpartanProver,
    profile,
};
use std::marker::PhantomData;

#[allow(non_snake_case)]
pub struct SpeedySpartanRingSwitchedBasefold<'a, F, K, MT, PCS, BatchedPCS>
where   
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
    BatchedPCS: BatchedPCSProver<'a, K, MT>,
{
    pub rs_basefold_witness: RingSwitchedBasefold<'a, F, K, MT>,
    _phantom: PhantomData<(PCS, BatchedPCS, F)>,
}

#[allow(non_snake_case)]
impl<'a, F, K, MT, PCS, BatchedPCS> SpeedySpartanProver<'a, F, K, MT, PCS, BatchedPCS> for SpeedySpartanRingSwitchedBasefold<'a, F, K, MT, PCS, BatchedPCS> 
where 
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
    BatchedPCS: BatchedPCSProver<'a, K, MT>,
{
    /// Makes a FRI commitment to the witness. Commitments to the circuit 
    /// polynomials are handled during the preprocessing phase.
    #[allow(non_snake_case)]
    fn commit(
        packed_witness: Vec<K>,
        inv_log_rate: usize,
        random_foldable_code: &'a RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
        num_fri_queries: usize,
        fri_folding_arities: Option<Vec<usize>>,
    ) -> Self {
        profile!("SpeedySpartanRingSwitchedBasefold::commit");

        let packed_log_n = packed_witness.len().ilog2() as usize;
        let unpacked_log_n = packed_log_n + K::LOG_DEGREE;

        // commit to witness
        let mut rs_basefold_witness = RingSwitchedBasefold::<'_, F, K, MT>::new(
            unpacked_log_n, inv_log_rate, num_fri_queries, fri_folding_arities);    

        rs_basefold_witness.commit(&packed_witness, &random_foldable_code, transcript).unwrap();

        Self { rs_basefold_witness, _phantom: PhantomData }
    }

    fn prove_opening(
        eval_claim: K,
        lifted_unpacked_mle: Vec<K>, 
        eval_point: &Vec<K>,
        pcs_prover: PCS,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        profile!("SpeedySpartanRingSwitchedBasefold::prove_opening");
        
        let mut pcs_prover = pcs_prover;

        let unpacked_mle = unlift_mle_coeffs(&lifted_unpacked_mle);
        let packed_mle = pack_mle(&unpacked_mle);

        // set eval claim internally in pcs prover
        pcs_prover.set_eval_claim(eval_claim);
        pcs_prover.set_mle(packed_mle);
        pcs_prover.set_eval_point(eval_point.clone());

        // write claim to transcript
        transcript.write_field_elm(eval_claim);

        // prove eval claim
        pcs_prover.prove_non_interactive(transcript)?;

        Ok(())
    }

    fn prove_batched_openings( 
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>, 
        eval_point: &Vec<K>,
        pcs_prover: BatchedPCS,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        let mut pcs_prover = pcs_prover;

        let unpacked_mles: Vec<Vec<F>> = mles.iter().map(|mle| unlift_mle_coeffs(mle)).collect();
        let packed_mles = unpacked_mles.iter().map(|unpacked_mle| pack_mle(unpacked_mle)).collect::<Vec<Vec<K>>>();

        // set eval claim internally in pcs prover
        pcs_prover.set_eval_claims(eval_claims.clone());
        pcs_prover.set_mles(packed_mles);
        pcs_prover.set_eval_point(eval_point.clone());

        // write claim to transcript
        transcript.write_field_vec(&eval_claims);

        // prove eval claim
        pcs_prover.prove_non_interactive(transcript)?;
        
        Ok(())
    }

    fn verify_batched_opening(
        eval_point: &Vec<K>,
        log_n: usize,
        num_polynomials: usize,
        num_fri_queries: usize,
        inv_log_rate: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut VerifierTranscript<K>,
        unaggregated_poly_commitments: &Vec<KeccakDigest>,
        initial_aggregate_commitment: KeccakDigest,
        lambda_powers: Vec<K>,
    ) -> Result<Vec<K>, Error> {

        let eval_claims = transcript.read_field_vec();

        let (verified_eval_claim, verified_eval_point) = 
            verify_batched_ring_switched_pcs_non_interactive::<F, K, MT>(
                &unaggregated_poly_commitments, initial_aggregate_commitment, lambda_powers,
                transcript, &encoding_scheme, inv_log_rate, None, num_fri_queries).unwrap();

        // sanity checks
        assert_eq!(verified_eval_point.len(), log_n);
        for i in 0..num_polynomials { assert_eq!(verified_eval_claim[i], eval_claims[i]); }
        assert_eq!(verified_eval_point, *eval_point);

        Ok(eval_claims)
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_opening(
        eval_point: &Vec<K>,
        log_n: usize,
        num_fri_queries: usize,
        fri_folding_arities: Option<Vec<usize>>,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut VerifierTranscript<K>,
        commitment: KeccakDigest,
    ) -> Result<K, Error> {
        profile!("SpeedySpartanRingSwitchedBasefold::verify_opening");

        let eval_claim = transcript.read_field_elm();

        let (verified_eval_claim, verified_eval_point, _verified_packed_mle_commit) = 
            verify_ring_switched_pcs_non_interactive::<F, K, MT>(
                commitment, transcript, encoding_scheme, fri_folding_arities, num_fri_queries)?;

        // sanity checks
        assert_eq!(verified_eval_point.len(), log_n);
        assert_eq!(verified_eval_claim, eval_claim);
        assert_eq!(verified_eval_point, *eval_point);
        assert_eq!(_verified_packed_mle_commit, commitment);

        Ok(eval_claim)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower},
        iopp::merkle_tree::MerkleTreeKeccak,
        pcs::{ring_switching::{lift_unpacked_mle_coeffs, pack_mle}, batched_ring_switched_basefold::BatchedRingSwitchedBasefold},
        snark::{preprocessor::{preprocess_circuit_ring_switched_basefold, PreprocessedCircuit}},
        compiler::{circuit::{Circuit, example_circuit_log_k_valid, example_circuit_log_k_invalid}}, 
    };

    type F = FermatPrimeField;
    type K = FermatTower<F>;
    type MT = MerkleTreeKeccak;

    const NUM_FRI_QUERIES: usize = 10;
    const INV_LOG_RATE: usize = 2;
    const RFC_SEED: u64 = 0;

    // TODO move a generic version of this to test utils
    fn run_snark_proof_and_verify(circuit: Circuit<F, K>, d: usize) {

        // Calculate the packed dimensions for address poly
        let addr_flattened_len = circuit.A.len() * circuit.A[0].len(); 
        let addr_packed_len = addr_flattened_len / (1 << K::LOG_DEGREE); 
        let addr_packed_log_n = addr_packed_len.ilog2() as usize; 
        
        let encoding_scheme = RandomFoldableCode::new(addr_packed_log_n, INV_LOG_RATE, RFC_SEED);

        let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, RingSwitchedBasefold<F, K, MT>, BatchedRingSwitchedBasefold<F, K, MT>> = 
            preprocess_circuit_ring_switched_basefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>(
                circuit.clone(), INV_LOG_RATE, NUM_FRI_QUERIES, None, d, &encoding_scheme
            ).unwrap();

        let witness_lifted = lift_unpacked_mle_coeffs(&circuit.z);
        let witness_packed = pack_mle(&circuit.z);

        let prover = 
            SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>, BatchedRingSwitchedBasefold<F, K, MT>>::commit(
                witness_packed,
                INV_LOG_RATE, 
                &encoding_scheme,
                &mut preprocessed_circuit.transcript,
                NUM_FRI_QUERIES,
                None
            );

        let mut verifier_transcript = 
            SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>, BatchedRingSwitchedBasefold<F, K, MT>>::prove_non_interactive(
                preprocessed_circuit.clone(),
                &witness_lifted,
                prover.rs_basefold_witness,
            ).unwrap();

        SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>, BatchedRingSwitchedBasefold<F, K, MT>>::verify_non_interactive(
            preprocessed_circuit,
            &mut verifier_transcript, 
            NUM_FRI_QUERIES, 
            None,
            None,
            &encoding_scheme,
        ).unwrap();
    }

    #[test]
    fn test_speedy_spartan_ring_switched_basefold_d_eq_1_valid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_valid::<F, K>(8), 1);
    }

    #[test]
    fn test_speedy_spartan_ring_switched_basefold_d_eq_2_valid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_valid::<F, K>(8), 2);
    }

    #[test]
    fn test_speedy_spartan_ring_switched_basefold_d_eq_4_valid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_valid::<F, K>(8), 4);
    }

    #[test] #[should_panic]
    fn test_speedy_spartan_ring_switched_basefold_d_eq_1_invalid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_invalid::<F, K>(8), 1);
    }

    #[test] #[should_panic]
    fn test_speedy_spartan_ring_switched_basefold_d_eq_2_invalid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_invalid::<F, K>(8), 2);
    }

    #[test] #[should_panic]
    fn test_speedy_spartan_ring_switched_basefold_d_eq_4_invalid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_invalid::<F, K>(8), 4);
    }
}