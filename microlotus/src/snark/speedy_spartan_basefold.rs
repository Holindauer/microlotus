use crate::{
    field::{Field, extension_field::ExtensionField},
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::{Error, eq_r_eval, tensor_expand}},
    iopp::{merkle_tree::{MerkleTree, KeccakDigest}, random_foldable_code::RandomFoldableCode},
    pcs::{basefold::{check_fri_sumcheck_consistency, Basefold, verify_basefold_non_interactive_proof}, pcs::PCSProver},
    snark::speedy_spartan::SpeedySpartanProver,
    profile,
};
use std::marker::PhantomData;

#[allow(non_snake_case)]
pub struct SpeedySpartanBasefold<'a, F, K, MT, PCS>
where   
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    pub basefold_witness: Basefold<'a, K, MT>,
    _phantom: PhantomData<(PCS, F)>,
}

#[allow(non_snake_case)]
impl<'a, F, K, MT, PCS> SpeedySpartanProver<'a, F, K, MT, PCS> for SpeedySpartanBasefold<'a, F, K, MT, PCS> 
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
        witness: Vec<K>,
        inv_log_rate: usize,
        random_foldable_code: &'a RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
        num_fri_queries: usize,
    ) -> Self {
        profile!("SpeedySpartanBasefold::commit");

        // commit to witness - single commitment only
        let mut basefold_witness = Basefold::<'_, K, MT>::new(
            witness.len().ilog2() as usize, inv_log_rate, num_fri_queries);

        basefold_witness.commit(&witness, &random_foldable_code, transcript).unwrap();

        Self { basefold_witness, _phantom: PhantomData }
    }

    fn prove_opening(
        eval_claim: K,
        mle: Vec<K>, 
        eval_point: &Vec<K>,
        pcs_prover: PCS,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        profile!("SpeedySpartanBasefold::prove_opening");
        
        let mut pcs_prover = pcs_prover;

        // set eval claim internally in pcs prover, write claim to transcript
        let eq_eval_point = tensor_expand(eval_point);
        pcs_prover.setup_sumcheck(eval_claim, mle, eq_eval_point);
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
        profile!("SpeedySpartanBasefold::verify_opening");

        let eval_claim = transcript.read_field_elm();
    
        let (final_fri_oracle_witness, final_sumcheck_claim_witness, basefold_challenges_witness) = 
            verify_basefold_non_interactive_proof(
                eval_claim, log_n, num_fri_queries, encoding_scheme, transcript, commitment);
    
        // fri folds high to low atm so we need to reverse the challenges
        let mut rev_basefold_challenges: Vec<K> = basefold_challenges_witness.to_vec();
        rev_basefold_challenges.reverse();
        let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);
    
        check_fri_sumcheck_consistency(final_fri_oracle_witness, final_sumcheck_claim_witness, eq_at_r);

        Ok(eval_claim)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower},
        snark::{
            plonkish_circuit::{example_plonkish_circuit_valid, example_plonkish_circuit_invalid, PlonkishCircuit}, 
            preprocessor::{preprocess_plonkish_circuit_basefold, PreprocessedPlonkishCircuit, preprocess_arithmetic_circuit_basefold, PreprocessedArithmeticCircuit}, 
            arithmetic_circuit::{ArithmeticCircuit, example_arithmetic_circuit_valid, example_arithmetic_circuit_invalid}
        },
        iopp::merkle_tree::MerkleTreeKeccak,
    };

    // type F = FermatTower<FermatPrimeField>;
    type F = FermatPrimeField;
    type K = FermatTower<F>;
    type MT = MerkleTreeKeccak;

    const INV_LOG_RATE: usize = 1;
    const NUM_FRI_QUERIES: usize = 10;

    fn run_snark_proof_and_verify_plonkish(circuit: PlonkishCircuit<K>) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let fri_log_size = (circuit.A.len().ilog2() as usize) * 2; // Do we need 2 rfc instances here for both w and addr_M ?

        // TODO, the current rfc encode function assumes the input is always the max log size, this is why two rfc instances 
        // are used here. But this can be fixed by reinterpretting the recursion level dynamically within the encoding function 
        // so that we can just use one rfc instance.
        let encoding_scheme_address = RandomFoldableCode::new(fri_log_size, INV_LOG_RATE, &mut rng);
        let encoding_scheme_witness = RandomFoldableCode::new(fri_log_size / 2, INV_LOG_RATE, &mut rng);

        let mut preprocessed_circuit: PreprocessedPlonkishCircuit<F, K, MT, Basefold<K, MT>> = 
            preprocess_plonkish_circuit_basefold::<F, K, MT, Basefold<K, MT>>(
                circuit.clone(), 
                INV_LOG_RATE, 
                NUM_FRI_QUERIES, 
                &encoding_scheme_address
            ).unwrap();

        let prover = 
            SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::commit(
                circuit.z.clone(),
                INV_LOG_RATE, 
                &encoding_scheme_witness,
                &mut preprocessed_circuit.transcript,
                NUM_FRI_QUERIES
            );

        let mut verifier_transcript = 
            SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::prove_non_interactive(
                preprocessed_circuit.clone(),
                &circuit.z,
                prover.basefold_witness,
            ).unwrap();

        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::verify_non_interactive(
            preprocessed_circuit,
            &mut verifier_transcript, 
            NUM_FRI_QUERIES, 
            &encoding_scheme_witness,
            &encoding_scheme_address,
        ).unwrap();
    }


    fn run_snark_proof_and_verify_arithmetic(circuit: ArithmeticCircuit<K>) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let fri_log_size = (circuit.A.len().ilog2() as usize) * 2; // Do we need 2 rfc instances here for both w and addr_M ?

        // TODO, the current rfc encode function assumes the input is always the max log size, this is why two rfc instances 
        // are used here. But this can be fixed by reinterpretting the recursion level dynamically within the encoding function 
        // so that we can just use one rfc instance.
        let encoding_scheme_address = RandomFoldableCode::new(fri_log_size, INV_LOG_RATE, &mut rng);
        let encoding_scheme_witness = RandomFoldableCode::new(fri_log_size / 2, INV_LOG_RATE, &mut rng);

        let mut preprocessed_circuit: PreprocessedArithmeticCircuit<F, K, MT, Basefold<K, MT>> = 
            preprocess_arithmetic_circuit_basefold::<F, K, MT, Basefold<K, MT>>(
                circuit.clone(), 
                INV_LOG_RATE, 
                NUM_FRI_QUERIES, 
                &encoding_scheme_address
            ).unwrap();

        let prover = 
            SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::commit(
                circuit.z.clone(),
                INV_LOG_RATE, 
                &encoding_scheme_witness,
                &mut preprocessed_circuit.transcript,
                NUM_FRI_QUERIES
            );

        let mut verifier_transcript = 
            SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::prove_non_interactive_arithmetic(
                preprocessed_circuit.clone(),
                &circuit.z,
                prover.basefold_witness,
            ).unwrap();

        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::verify_non_interactive_arithmetic(
            preprocessed_circuit,
            &mut verifier_transcript, 
            NUM_FRI_QUERIES, 
            &encoding_scheme_witness,
            &encoding_scheme_address,
        ).unwrap();
    }

    #[test]
    fn test_speedy_spartan_plonkish_basefold_valid_proof() {
        run_snark_proof_and_verify_plonkish(example_plonkish_circuit_valid::<K>());
    }

    #[test]
    #[should_panic]
    fn test_speedy_spartan_plonkish_basefold_invalid_proof() {
        run_snark_proof_and_verify_plonkish(example_plonkish_circuit_invalid::<K>());
    }

    #[test]
    fn test_speedy_spartan_arithmetic_basefold_valid_proof() {
        run_snark_proof_and_verify_arithmetic(example_arithmetic_circuit_valid::<K>());
    }

    #[test]
    #[should_panic]
    fn test_speedy_spartan_arithmetic_basefold_invalid_proof() {
        run_snark_proof_and_verify_arithmetic(example_arithmetic_circuit_invalid::<K>());
    }
}