use crate::{
    field::{Field, extension_field::ExtensionField},
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::{Error, eq_r_eval, tensor_expand}},
    iopp::{merkle_tree::{MerkleTree, KeccakDigest}, random_foldable_code::RandomFoldableCode},
    pcs::{
        basefold::{check_fri_sumcheck_consistency, Basefold, verify_basefold_non_interactive_proof}, 
        batched_basefold::{verify_batched_basefold_non_interactive_proof, BatchedBasefold},
        pcs::{PCSProver, BatchedPCSProver},
        hyperplonk_multi_open::{HyperPlonkMultiOpenBasefold, HyperPlonkMultiOpen}
    },
    snark::speedy_spartan::SpeedySpartanProver,
    sumcheck::sumcheck::FoldDirection,
    profile,
};
use std::marker::PhantomData;

#[allow(non_snake_case)]
#[derive(Clone)]
pub struct SpeedySpartanBasefold<F, K, MT, PCS, BatchedPCS>
where   
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<K, MT>,
    BatchedPCS: BatchedPCSProver<K, MT>,
{
    pub basefold_witness: Basefold<K, MT>,
    _phantom: PhantomData<(PCS, BatchedPCS, F)>,
}

#[allow(non_snake_case)]
impl<F, K, MT, PCS, BatchedPCS> SpeedySpartanProver<F, K, MT, PCS, BatchedPCS> for SpeedySpartanBasefold<F, K, MT, PCS, BatchedPCS> 
where 
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<K, MT>,
    BatchedPCS: BatchedPCSProver<K, MT>,
{
    /// Makes a FRI commitment to the witness. Commitments to the circuit 
    /// polynomials are handled during the preprocessing phase.
    #[allow(non_snake_case)]
    fn commit(
        witness: Vec<K>,
        inv_log_rate: usize,
        random_foldable_code: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
        num_fri_queries: usize,
        target_oracle_skip_arity: usize,
    ) -> Self {
        profile!("SpeedySpartanBasefold::commit");

        // commit to witness - single commitment only
        let mut basefold_witness = Basefold::<K, MT>::new(
            witness.len().ilog2() as usize, inv_log_rate, num_fri_queries, target_oracle_skip_arity);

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
        pcs_prover.prove(transcript)?;

        Ok(())
    }

    fn prove_multi_opening( 
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>, 
        eval_points: Vec<Vec<K>>,
        batched_pcs_prover: BatchedPCS,
        mut transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {

        // let mut pcs_prover = pcs_prover;

        // // set eval claim internally in pcs prover, write claim to transcript
        // let eq_eval_point = tensor_expand(eval_point);
        // pcs_prover.setup_sumcheck(eval_claims.clone(), mles, eq_eval_point);
        // transcript.write_field_vec(&eval_claims);

        // pcs_prover.prove(transcript)?;

        let n_polynomials = mles.len();
        let log_n = mles[0].len().ilog2() as usize;

        let fold_direction = FoldDirection::HighToLow;

        // setup multi open prover
        let hyperplonk_multi_open = HyperPlonkMultiOpenBasefold::<F, K, MT, BatchedBasefold<K, MT>>::new(
            &mles, &eval_points, &eval_claims, fold_direction, &mut transcript,
        );

        // prove multi open sumcheck
        let (_, multi_open_challenges) = hyperplonk_multi_open.prove_sumcheck(&mut transcript).unwrap();


        // prove sumcheck eval reduction
        HyperPlonkMultiOpenBasefold::prove_sumcheck_reduction_openings(
            multi_open_challenges, mles, batched_pcs_prover, transcript,
        ).unwrap();

        Ok(())
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_opening(
        eval_point: &Vec<K>,
        log_n: usize,
        num_fri_queries: usize,
        target_oracle_skip_arity: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut VerifierTranscript<K>,
        commitment: KeccakDigest,
    ) -> Result<K, Error> {
        profile!("SpeedySpartanBasefold::verify_opening");

        let eval_claim = transcript.read_field_elm();
    
        let (final_fri_oracle_witness, final_sumcheck_claim_witness, basefold_challenges_witness) = 
            verify_basefold_non_interactive_proof(
                eval_claim, log_n, num_fri_queries, target_oracle_skip_arity, encoding_scheme, transcript, commitment);
    
        // fri folds high to low atm so we need to reverse the challenges
        let mut rev_basefold_challenges: Vec<K> = basefold_challenges_witness.to_vec();
        rev_basefold_challenges.reverse();
        let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);
    
        check_fri_sumcheck_consistency(final_fri_oracle_witness, final_sumcheck_claim_witness, eq_at_r);

        Ok(eval_claim)
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_multi_opening(
        eval_point: &Vec<K>,
        log_n: usize,
        num_polynomials: usize,
        num_fri_queries: usize,
        inv_log_rate: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut VerifierTranscript<K>,
        unaggregated_poly_commitments: &Vec<KeccakDigest>,
        initial_aggregate_commitment: KeccakDigest,
        target_oracle_skip_arity: usize,
        lambda_powers: Vec<K>,
    ) -> Result<Vec<K>, Error> {
        profile!("SpeedySpartanBasefold::verify_opening");

        let eval_claims = transcript.read_field_vec();

        let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) = verify_batched_basefold_non_interactive_proof(
            &unaggregated_poly_commitments,
            initial_aggregate_commitment,
            lambda_powers,
            eval_claims.clone(),
            log_n,
            inv_log_rate,
            num_polynomials,
            num_fri_queries,
            target_oracle_skip_arity,
            &encoding_scheme,
            transcript,
        ).unwrap();
    
        // fri folds high to low atm so we need to reverse the challenges
        let mut rev_basefold_challenges: Vec<K> = basefold_challenges.to_vec();
        rev_basefold_challenges.reverse();
        let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);
    
        check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);

        Ok(eval_claims)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower},
        snark::{preprocessor::{preprocess_circuit_basefold, PreprocessedCircuit}},
        compiler::circuit::{Circuit, example_circuit_log_k_valid, example_circuit_log_k_invalid},
        iopp::{merkle_tree::MerkleTreeKeccak, fri::DEFAULT_ORACLE_SKIP},
        pcs::{ring_switching::lift_unpacked_mle_coeffs, batched_basefold::BatchedBasefold},
    };

    type F = FermatPrimeField;
    type K = FermatTower<F>;
    type MT = MerkleTreeKeccak;

    const INV_LOG_RATE: usize = 1;
    const NUM_FRI_QUERIES: usize = 10;
    const RFC_SEED: u64 = 0;

    fn run_snark_proof_and_verify(circuit: Circuit<F, K>, d: usize) {
        let encoding_scheme = RandomFoldableCode::new(INV_LOG_RATE, RFC_SEED);

        let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>> = 
            preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(
                circuit.clone(), INV_LOG_RATE, NUM_FRI_QUERIES, DEFAULT_ORACLE_SKIP, d, &encoding_scheme
            ).unwrap();

        let lifted_witness = lift_unpacked_mle_coeffs(&circuit.z);

        let prover = 
            SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::commit(
                lifted_witness.clone(),
                INV_LOG_RATE, 
                &encoding_scheme,
                &mut preprocessed_circuit.transcript,
                NUM_FRI_QUERIES,
                DEFAULT_ORACLE_SKIP
            );

        let mut verifier_transcript = 
            SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
                preprocessed_circuit.clone(), &lifted_witness, prover.basefold_witness,
            ).unwrap();

        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::verify(
            preprocessed_circuit,
            &mut verifier_transcript, 
            NUM_FRI_QUERIES, 
            DEFAULT_ORACLE_SKIP,
            &encoding_scheme,
        ).unwrap();
    }

    #[test]
    fn test_speedy_spartan_d_eq_1_basefold_valid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_valid::<F, K>(4), 1);
    }

    #[test]
    fn test_speedy_spartan_d_eq_2_basefold_valid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_valid::<F, K>(4), 2);
    }

    #[test]
    fn test_speedy_spartan_d_eq_4_basefold_valid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_valid::<F, K>(4), 4);
    }

    #[test] #[should_panic]
    fn test_speedy_spartan_d_eq_2_basefold_invalid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_invalid::<F, K>(4), 2);
    }

    #[test] #[should_panic]
    fn test_speedy_spartan_d_eq_1_basefold_invalid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_invalid::<F, K>(4), 1);
    }

    #[test] #[should_panic]
    fn test_speedy_spartan_d_eq_4_basefold_invalid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_invalid::<F, K>(4), 4);
    }
}