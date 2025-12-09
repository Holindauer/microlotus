use crate::{
    field::{Field, extension_field::ExtensionField},
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::Error},
    iopp::{merkle_tree::{MerkleTree, KeccakDigest}, random_foldable_code::RandomFoldableCode},
    pcs::{
        fri_binius::{FRIBinius, verify_fri_binius_non_interactive}, 
        pcs::{PCSProver, BatchedPCSProver}, ring_switching::{unlift_mle_coeffs, pack_mle}, 
        batched_fri_binius::{BatchedFRIBinius, verify_batched_fri_binius_non_interactive},
        hyperplonk_multi_open::{HyperPlonkMultiOpenFRIBinius, HyperPlonkMultiOpen}
    },
    snark::speedy_spartan::SpeedySpartanProver,
    sumcheck::sumcheck::FoldDirection,
    profile,
};
use std::marker::PhantomData;

#[allow(non_snake_case)]
#[derive(Clone)]
pub struct SpeedySpartanFRIBinius<F, K, MT, PCS, BatchedPCS>
where   
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<K, MT>,
    BatchedPCS: BatchedPCSProver<K, MT>,
{
    pub fri_binius_witness: FRIBinius<F, K, MT>,
    _phantom: PhantomData<(PCS, BatchedPCS, F)>,
}

#[allow(non_snake_case)]
impl<F, K, MT, PCS, BatchedPCS> SpeedySpartanProver<F, K, MT, PCS, BatchedPCS> for SpeedySpartanFRIBinius<F, K, MT, PCS, BatchedPCS> 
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
        packed_witness: Vec<K>,
        inv_log_rate: usize,
        random_foldable_code: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
        num_fri_queries: usize,
        target_oracle_skip_arity: usize,
    ) -> Self {
        profile!("SpeedySpartanFRIBinius::commit");

        let packed_log_n = packed_witness.len().ilog2() as usize;
        let unpacked_log_n = packed_log_n + K::LOG_DEGREE;

        // commit to witness
        let mut fri_binius_witness = FRIBinius::<F, K, MT>::new(
            unpacked_log_n, inv_log_rate, num_fri_queries, target_oracle_skip_arity);    

        fri_binius_witness.commit(&packed_witness, &random_foldable_code, transcript).unwrap();

        Self { fri_binius_witness, _phantom: PhantomData }
    }

    fn prove_opening(
        eval_claim: K,
        lifted_unpacked_mle: Vec<K>, 
        eval_point: &Vec<K>,
        pcs_prover: PCS,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        profile!("SpeedySpartanFRIBinius::prove_opening");
        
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
        pcs_prover.prove(transcript)?;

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
        profile!("SpeedySpartanFRIBinius::verify_opening");

        let eval_claim = transcript.read_field_elm();

        let (verified_eval_claim, verified_eval_point, _verified_packed_mle_commit) = 
            verify_fri_binius_non_interactive::<F, K, MT>(
                commitment, transcript, encoding_scheme, target_oracle_skip_arity, num_fri_queries)?;

        // sanity checks
        assert_eq!(verified_eval_point.len(), log_n);
        assert_eq!(verified_eval_claim, eval_claim);
        assert_eq!(verified_eval_point, *eval_point);
        assert_eq!(_verified_packed_mle_commit, commitment);

        Ok(eval_claim)
    }

    fn prove_batched_opening( 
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
        pcs_prover.prove(transcript)?;
        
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
        target_oracle_skip_arity: usize,
        lambda_powers: Vec<K>,
    ) -> Result<Vec<K>, Error> {

        let eval_claims = transcript.read_field_vec();

        let (verified_eval_claim, verified_eval_point) = 
            verify_batched_fri_binius_non_interactive::<F, K, MT>(
                &unaggregated_poly_commitments, initial_aggregate_commitment, lambda_powers,
                transcript, &encoding_scheme, inv_log_rate, target_oracle_skip_arity, num_fri_queries
            ).unwrap();

        // sanity checks
        assert_eq!(verified_eval_point.len(), log_n);
        for i in 0..num_polynomials { assert_eq!(verified_eval_claim[i], eval_claims[i]); }
        assert_eq!(verified_eval_point, *eval_point);

        Ok(eval_claims)
    }

    fn prove_multi_opening( 
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>, 
        eval_points: Vec<Vec<K>>,
        batched_pcs_prover: BatchedPCS,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        
        transcript.write_field_vec(&eval_claims);

        // setup multi open prover
        let hyperplonk_multi_open = HyperPlonkMultiOpenFRIBinius::<F, K, MT, BatchedFRIBinius<F, K, MT>>::new(
            &mles, &eval_points, &eval_claims, FoldDirection::HighToLow, transcript,
        );

        // prove multi open sumcheck
        let (_, multi_open_challenges) = hyperplonk_multi_open.prove_sumcheck(transcript).unwrap();

        // convert lifted unpacked mles to packed mles for FRI Binius
        // prove_sumcheck_reduction_openings expects packed polynomials
        let unpacked_mles: Vec<Vec<F>> = mles.iter().map(|mle| unlift_mle_coeffs(mle)).collect();
        let packed_mles: Vec<Vec<K>> = unpacked_mles.iter().map(|unpacked_mle| pack_mle(unpacked_mle)).collect();

        // prove sumcheck eval reduction
        HyperPlonkMultiOpenFRIBinius::prove_sumcheck_reduction_openings(
            multi_open_challenges, packed_mles, batched_pcs_prover, transcript,
        ).unwrap();

        
        Ok(())
    }

    fn verify_multi_opening(
        eval_points: &Vec<Vec<K>>,
        log_n: usize,
        num_polynomials: usize,
        num_fri_queries: usize,
        inv_log_rate: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut VerifierTranscript<K>,
        unaggregated_poly_commitments: Vec<KeccakDigest>,
        initial_aggregate_commitment: KeccakDigest,
        target_oracle_skip_arity: usize,
        lambda_powers: Vec<K>,
    ) -> Result<Vec<K>, Error> {
        profile!("SpeedySpartanFRIBinius::verify_multi_opening");

        let eval_claims = transcript.read_field_vec();

        HyperPlonkMultiOpenFRIBinius::<F, K, MT, BatchedFRIBinius<F, K, MT>>::verify(
            unaggregated_poly_commitments,
            initial_aggregate_commitment,
            lambda_powers,
            &eval_claims,
            &eval_points, 
            num_polynomials, 
            log_n, 
            inv_log_rate, 
            num_fri_queries, 
            target_oracle_skip_arity,
            &encoding_scheme, 
            transcript,
        ).unwrap();

        Ok(eval_claims)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower},
        iopp::merkle_tree::MerkleTreeKeccak,
        pcs::{ring_switching::{lift_unpacked_mle_coeffs, pack_mle}, batched_fri_binius::BatchedFRIBinius},
        snark::{preprocessor::{preprocess_circuit_fri_binius, PreprocessedCircuit}, speedy_spartan::PCSBatchingStrategy},
        compiler::{circuit::{Circuit, example_circuit_log_k_valid, example_circuit_log_k_invalid}}, 
    };

    type F = FermatPrimeField;
    type K = FermatTower<F>;
    type MT = MerkleTreeKeccak;

    const NUM_FRI_QUERIES: usize = 10;
    const INV_LOG_RATE: usize = 2;
    const RFC_SEED: u64 = 0;

    // TODO move a generic version of this to test utils
    fn run_snark_proof_and_verify(circuit: Circuit<F, K>, d: usize, pcs_batching_strategy: PCSBatchingStrategy) {

        let encoding_scheme = RandomFoldableCode::new(INV_LOG_RATE, RFC_SEED);

        let target_oracle_skip_arity = 1;

        let witness_lifted = lift_unpacked_mle_coeffs(&circuit.z);
        let witness_packed = pack_mle(&circuit.z);

        let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>> = 
            preprocess_circuit_fri_binius::<F, K, MT, FRIBinius<F, K, MT>>(
                circuit, INV_LOG_RATE, NUM_FRI_QUERIES, target_oracle_skip_arity, d, pcs_batching_strategy, &encoding_scheme
            ).unwrap();

        let prover = 
            SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::commit(
                witness_packed,
                INV_LOG_RATE, 
                &encoding_scheme,
                &mut preprocessed_circuit.transcript,
                NUM_FRI_QUERIES,
                target_oracle_skip_arity
            );

        let mut verifier_transcript = 
            SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::prove(
                preprocessed_circuit.clone(),
                &witness_lifted,
                prover.fri_binius_witness,
            ).unwrap();

        SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::verify(
            preprocessed_circuit,
            &mut verifier_transcript, 
            NUM_FRI_QUERIES, 
            target_oracle_skip_arity,
            &encoding_scheme,
        ).unwrap();
    }

    #[test]
    fn test_speedy_spartan_fri_binius_d1_valid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_valid::<F, K>(8), 1, PCSBatchingStrategy::MultiOpen);
    }

    #[test]
    fn test_speedy_spartan_fri_binius_d2_valid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_valid::<F, K>(8), 2, PCSBatchingStrategy::MultiOpen);
    }

    #[test]
    fn test_speedy_spartan_fri_binius_d4_valid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_valid::<F, K>(8), 4, PCSBatchingStrategy::MultiOpen);
    }

    #[test] #[should_panic]
    fn test_speedy_spartan_fri_binius_d1_invalid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_invalid::<F, K>(8), 1, PCSBatchingStrategy::MultiOpen);
    }

    #[test] #[should_panic]
    fn test_speedy_spartan_fri_binius_d2_invalid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_invalid::<F, K>(8), 2, PCSBatchingStrategy::MultiOpen);
    }

    #[test] #[should_panic]
    fn test_speedy_spartan_fri_binius_d4_invalid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_invalid::<F, K>(8), 4, PCSBatchingStrategy::MultiOpen);
    }

    #[test]
    fn test_speedy_spartan_fri_binius_d1_batch_open_valid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_valid::<F, K>(8), 1, PCSBatchingStrategy::BatchedOpen);
    }

    #[test]
    fn test_speedy_spartan_fri_binius_d2_batch_open_valid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_valid::<F, K>(8), 2, PCSBatchingStrategy::BatchedOpen);
    }

    #[test]
    fn test_speedy_spartan_fri_binius_d4_batch_open_valid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_valid::<F, K>(8), 4, PCSBatchingStrategy::BatchedOpen);
    }

    #[test] #[should_panic]
    fn test_speedy_spartan_fri_binius_d1_batch_open_invalid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_invalid::<F, K>(8), 1, PCSBatchingStrategy::BatchedOpen);
    }

    #[test] #[should_panic]
    fn test_speedy_spartan_fri_binius_d2_batch_open_invalid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_invalid::<F, K>(8), 2, PCSBatchingStrategy::BatchedOpen);
    }

    #[test] #[should_panic]
    fn test_speedy_spartan_fri_binius_d4_batch_open_invalid_proof() {
        run_snark_proof_and_verify(example_circuit_log_k_invalid::<F, K>(8), 4, PCSBatchingStrategy::BatchedOpen);
    }
}