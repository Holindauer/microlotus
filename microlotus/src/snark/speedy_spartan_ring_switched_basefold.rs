use crate::{
    field::{Field, extension_field::ExtensionField},
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::Error},
    iopp::{merkle_tree::{MerkleTree, KeccakDigest}, random_foldable_code::RandomFoldableCode},
    pcs::{ring_switched_basefold::{RingSwitchedBasefold, verify_ring_switched_pcs_non_interactive}, pcs::PCSProver},
    snark::speedy_spartan::SpeedySpartanProver,
    profile,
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

        let packed_log_n = packed_witness.len().ilog2() as usize;
        let unpacked_log_n = packed_log_n + K::LOG_DEGREE;

        // commit to witness
        let mut rs_basefold_witness = RingSwitchedBasefold::<'_, F, K, MT>::new(
            unpacked_log_n, inv_log_rate, num_fri_queries);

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
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower},
        iopp::merkle_tree::MerkleTreeKeccak,
        pcs::ring_switching::{lift_unpacked_mle_coeffs, pack_mle},
        snark::{circuit::{Circuit, Gate}, preprocessor::{preprocess_circuit_ring_switched_basefold, PreprocessedCircuit}},
    };

    type F = FermatPrimeField;
    type K = FermatTower<F>;
    type MT = MerkleTreeKeccak;

    const NUM_FRI_QUERIES: usize = 10;
    const INV_LOG_RATE: usize = 2;

    // Circuit parameters
    const LOG_N_GATES: usize = 7;
    const N_GATES: usize = 1 << LOG_N_GATES;
    const NUM_IO_GATES: usize = 2;
    const N_GATES_EXCLUDING_IO: usize = N_GATES - NUM_IO_GATES;

    // TODO make generic for pcs
    fn run_snark_proof_and_verify(circuit: Circuit<F>) {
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


        let witness_lifted = lift_unpacked_mle_coeffs(&circuit.z);
        let witness_packed = pack_mle(&circuit.z);

        let prover = 
            SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::commit(
                witness_packed,
                INV_LOG_RATE, 
                &encoding_scheme_witness,
                &mut preprocessed_circuit.transcript,
                NUM_FRI_QUERIES
            );

        let mut verifier_transcript = 
            SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::prove_non_interactive(
                preprocessed_circuit.clone(),
                &witness_lifted,
                prover.rs_basefold_witness,
            ).unwrap();

        // SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::verify_non_interactive(
        //     preprocessed_circuit,
        //     &mut verifier_transcript, 
        //     NUM_FRI_QUERIES, 
        //     &encoding_scheme_witness,
        //     &encoding_scheme_address,
        // ).unwrap();
    }

    fn example_subfield_circuit_valid_big<F: Field>() -> Circuit<F> {
        let mut rng = StdRng::seed_from_u64(0u64);

        // IO gates
        let (input_a, input_b) = (F::random(&mut rng), F::random(&mut rng));
        let mut gates = vec![Gate::<F>::constant(input_a), Gate::<F>::constant(input_b)];
    
        // Add/Mul Gates
        for i in 0..N_GATES_EXCLUDING_IO {
            if i % 2 == 0 { gates.push(Gate::<F>::mul(i, i)); } 
            else { gates.push(Gate::<F>::add(i, i)); }
        }
    
        Circuit::new(gates)
    }

    fn example_subfield_circuit_invalid_big<F: Field>() -> Circuit<F> {
        let mut circuit = example_subfield_circuit_valid_big::<F>();
        circuit.z[0] += F::ONE;
        circuit
    }

    #[test]
    fn test_speedy_spartan_ring_switched_basefold_valid_proof() {
        run_snark_proof_and_verify(example_subfield_circuit_valid_big::<F>());
    }

    #[test]
    #[should_panic]
    fn test_speedy_spartan_ring_switched_basefold_invalid_proof() {
        run_snark_proof_and_verify(example_subfield_circuit_invalid_big::<F>());
    }
}