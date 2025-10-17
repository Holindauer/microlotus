use crate::{
    field::{Field, extension_field::ExtensionField},
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::{Error, eq_r_eval}},
    iopp::{merkle_tree::{MerkleTree, KeccakDigest}, random_foldable_code::RandomFoldableCode},
    pcs::{ring_switched_basefold::{RingSwitchedBasefold, verify_ring_switched_pcs_non_interactive}, pcs::PCSProver},
    snark::speedy_spartan::SpeedySpartanProver,
    profile,
    pcs::ring_switching::{lift_unpacked_mle_coeffs, unpack_mle},
};
use std::marker::PhantomData;

#[allow(non_snake_case)]
pub struct SpeedySpartanRingSwitchedBasefold<'a, F, K, MT, PCS>
where   
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    pub rs_basefold_witness: RingSwitchedBasefold<'a, F, K, MT>,
    _phantom: PhantomData<(PCS, F)>,
}

#[allow(non_snake_case)]
impl<'a, F, K, MT, PCS> SpeedySpartanProver<'a, F, K, MT, PCS> for SpeedySpartanRingSwitchedBasefold<'a, F, K, MT, PCS> 
where 
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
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
    ) -> Self {
        profile!("SpeedySpartanRingSwitchedBasefold::commit");

        // commit to witness
        let mut rs_basefold_witness = RingSwitchedBasefold::<'_, F, K, MT>::new(
            packed_witness.len().ilog2() as usize, inv_log_rate, num_fri_queries);

        rs_basefold_witness.commit(&packed_witness, &random_foldable_code, transcript).unwrap();

        Self { rs_basefold_witness, _phantom: PhantomData }
    }

    fn prove_opening(
        eval_claim: K,
        packed_mle: Vec<K>, 
        eq_eval_point: Vec<K>,
        pcs_prover: PCS,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        profile!("SpeedySpartanRingSwitchedBasefold::prove_opening");
        
        let mut pcs_prover = pcs_prover;

        // set eval claim internally in pcs prover
        pcs_prover.set_eval_claim(eval_claim);
        pcs_prover.set_mle(packed_mle);
        pcs_prover.set_eval_point(eq_eval_point);

        // write claim to transcript
        transcript.write_field_elm(eval_claim);

        // prove eval claim
        pcs_prover.prove_non_interactive(transcript)?;

        Ok(())
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_opening(
        eval_point: &Vec<K>,
        log_n: usize,
        num_fri_queries: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut VerifierTranscript<K>,
        commitment: KeccakDigest,
    ) -> Result<K, Error> {
        profile!("SpeedySpartanRingSwitchedBasefold::verify_opening");

        let eval_claim = transcript.read_field_elm();

        let (verified_eval_claim, verified_eval_point, _verified_packed_mle_commit) = 
            verify_ring_switched_pcs_non_interactive::<F, K, MT>(
                transcript, encoding_scheme, num_fri_queries)?;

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
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{extension_field::ExtensionField, fermat::FermatPrimeField, fermat_tower::FermatTower},
        core::utils::{inner_product, tensor_expand},
        iopp::merkle_tree::MerkleTreeKeccak,
        pcs::ring_switching::lift_unpacked_mle_coeffs,
        snark::{circuit::{example_circuit_valid, example_circuit_invalid, Circuit}, preprocessor::{preprocess_circuit_ring_switched_basefold, PreprocessedCircuit}},
    };

    type F = FermatPrimeField;
    type K = FermatTower<F>;
    type MT = MerkleTreeKeccak;

    const NUM_FRI_QUERIES: usize = 10;
    const SMALL_FIELD_LOG_N: usize = 12;
    const LARGE_FIELD_LOG_N: usize = SMALL_FIELD_LOG_N - K::LOG_DEGREE;
    const INV_LOG_RATE: usize = 2;

    // TODO make generic for pcs
    fn run_snark_proof_and_verify(circuit: Circuit<K>) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let fri_log_size = (circuit.A.len().ilog2() as usize) * 2; // Do we need 2 rfc instances here for both w and addr_M ?

        // TODO, the current rfc encode function assumes the input is always the max log size, this is why two rfc instances 
        // are used here. But this can be fixed by reinterpretting the recursion level dynamically within the encoding function 
        // so that we can just use one rfc instance.
        let encoding_scheme_address = RandomFoldableCode::new(fri_log_size, INV_LOG_RATE, &mut rng);
        let encoding_scheme_witness = RandomFoldableCode::new(fri_log_size / 2, INV_LOG_RATE, &mut rng);

        let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, RingSwitchedBasefold<F, K, MT>> = 
            preprocess_circuit_ring_switched_basefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>(
                circuit.clone(), 
                INV_LOG_RATE, 
                NUM_FRI_QUERIES, 
                &encoding_scheme_address
            ).unwrap();

        let prover = 
            SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::commit(
                circuit.z.clone(),
                INV_LOG_RATE, 
                &encoding_scheme_witness,
                &mut preprocessed_circuit.transcript,
                NUM_FRI_QUERIES
            );

        let mut verifier_transcript = 
            SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::prove_non_interactive(
                preprocessed_circuit.clone(),
                &circuit.z,
                prover.rs_basefold_witness,
            ).unwrap();

        SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::verify_non_interactive(
            preprocessed_circuit,
            &mut verifier_transcript, 
            NUM_FRI_QUERIES, 
            &encoding_scheme_witness,
            &encoding_scheme_address,
        ).unwrap();
    }

    #[test]
    fn test_speedy_spartan_ring_switched_basefold_valid_proof() {
        run_snark_proof_and_verify(example_circuit_valid::<K>());
    }

    #[test]
    #[should_panic]
    fn test_speedy_spartan_ring_switched_basefold_invalid_proof() {
        run_snark_proof_and_verify(example_circuit_invalid::<K>());
    }
}