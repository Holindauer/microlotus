use crate::{
    core::{
        transcript::{ProverTranscript, VerifierTranscript},
        utils::{Error, eq_r_eval, tensor_expand},
    },
    field::{Field, extension_field::ExtensionField},
    iopp::merkle_tree::{KeccakDigest, MerkleTree},
    pcs::{
        basefold::{
            Basefold, check_fri_sumcheck_consistency, verify_basefold_non_interactive_proof,
        },
        batched_basefold::{BatchedBasefold, verify_batched_basefold_non_interactive_proof},
        hyperplonk_multi_open::{HyperPlonkMultiOpen, HyperPlonkMultiOpenBasefold},
        pcs::{BatchedPCSProver, PCSProver},
    },
    profile,
    speedyspartan::{SpeedySpartanParams, SpeedySpartanProver},
    sumcheck::sumcheck::FoldDirection,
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
impl<F, K, MT, PCS, BatchedPCS> SpeedySpartanProver<F, K, MT, PCS, BatchedPCS>
    for SpeedySpartanBasefold<F, K, MT, PCS, BatchedPCS>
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
        transcript: &mut ProverTranscript<K>,
        params: &SpeedySpartanParams<K>,
    ) -> Self {
        profile!("SpeedySpartanBasefold::commit");

        // commit to witness - single commitment only
        let mut basefold_witness = Basefold::<K, MT>::new(
            witness.len().ilog2() as usize,
            params.inv_log_rate,
            params.num_fri_queries,
            params.target_oracle_skip_arity,
        );

        basefold_witness
            .commit(&witness, &params.encoding_scheme, transcript)
            .unwrap();

        Self {
            basefold_witness,
            _phantom: PhantomData,
        }
    }

    fn prove_opening(
        eval_claim: K,
        mle: Vec<K>,
        eval_point: &Vec<K>,
        pcs_prover: PCS,
        params: &SpeedySpartanParams<K>,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        profile!("SpeedySpartanBasefold::prove_opening");

        let mut pcs_prover = pcs_prover;

        // set eval claim internally in pcs prover, write claim to transcript
        let eq_eval_point = tensor_expand(eval_point);
        pcs_prover.setup_sumcheck(eval_claim, mle, eq_eval_point);
        transcript.write_field_elm(eval_claim);

        // prove eval claim
        pcs_prover.prove(&params.encoding_scheme, transcript)?;

        Ok(())
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_opening(
        eval_point: &Vec<K>,
        log_n: usize,
        transcript: &mut VerifierTranscript<K>,
        commitment: KeccakDigest,
        params: &SpeedySpartanParams<K>,
    ) -> Result<K, Error> {
        profile!("SpeedySpartanBasefold::verify_opening");

        let eval_claim = transcript.read_field_elm();

        let (final_fri_oracle_witness, final_sumcheck_claim_witness, basefold_challenges_witness) =
            verify_basefold_non_interactive_proof(
                eval_claim,
                log_n,
                params.num_fri_queries,
                params.target_oracle_skip_arity,
                &params.encoding_scheme,
                transcript,
                commitment,
            );

        // fri folds high to low atm so we need to reverse the challenges
        let mut rev_basefold_challenges: Vec<K> = basefold_challenges_witness.to_vec();
        rev_basefold_challenges.reverse();
        let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);

        check_fri_sumcheck_consistency(
            final_fri_oracle_witness,
            final_sumcheck_claim_witness,
            eq_at_r,
        );

        Ok(eval_claim)
    }

    fn prove_batched_opening(
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>,
        eval_point: &Vec<K>,
        pcs_prover: BatchedPCS,
        params: &SpeedySpartanParams<K>,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        let mut pcs_prover = pcs_prover;

        // set eval claim internally in pcs prover, write claim to transcript
        let eq_eval_point = tensor_expand(eval_point);
        pcs_prover.setup_sumcheck(eval_claims.clone(), mles, eq_eval_point);
        transcript.write_field_vec(&eval_claims);

        pcs_prover.prove(&params.encoding_scheme, transcript)?;

        Ok(())
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_batched_opening(
        eval_point: &Vec<K>,
        log_n: usize,
        num_polynomials: usize,
        transcript: &mut VerifierTranscript<K>,
        unaggregated_poly_commitments: &Vec<KeccakDigest>,
        initial_aggregate_commitment: KeccakDigest,
        lambda_powers: Vec<K>,
        params: &SpeedySpartanParams<K>,
    ) -> Result<Vec<K>, Error> {
        profile!("SpeedySpartanBasefold::verify_opening");

        let eval_claims = transcript.read_field_vec();

        let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) =
            verify_batched_basefold_non_interactive_proof(
                &unaggregated_poly_commitments,
                initial_aggregate_commitment,
                lambda_powers,
                eval_claims.clone(),
                log_n,
                params.inv_log_rate,
                num_polynomials,
                params.num_fri_queries,
                params.target_oracle_skip_arity,
                &params.encoding_scheme,
                transcript,
            )
            .unwrap();

        // fri folds high to low atm so we need to reverse the challenges
        let mut rev_basefold_challenges: Vec<K> = basefold_challenges.to_vec();
        rev_basefold_challenges.reverse();
        let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);

        check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);

        Ok(eval_claims)
    }

    fn prove_multi_opening(
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>,
        eval_points: Vec<Vec<K>>,
        batched_pcs_prover: BatchedPCS,
        params: &SpeedySpartanParams<K>,
        mut transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        profile!("SpeedySpartanBasefold::prove_multi_opening");

        transcript.write_field_vec(&eval_claims);

        // setup multi open prover
        let hyperplonk_multi_open =
            HyperPlonkMultiOpenBasefold::<F, K, MT, BatchedBasefold<K, MT>>::new(
                &mles,
                &eval_points,
                &eval_claims,
                FoldDirection::HighToLow,
                &mut transcript,
            );

        // prove multi open sumcheck
        let (_, multi_open_challenges) = hyperplonk_multi_open
            .prove_sumcheck(&mut transcript)
            .unwrap();

        // prove sumcheck eval reduction
        HyperPlonkMultiOpenBasefold::prove_sumcheck_reduction_openings(
            multi_open_challenges,
            mles,
            batched_pcs_prover,
            &params.encoding_scheme,
            transcript,
        )
        .unwrap();

        Ok(())
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_multi_opening(
        eval_points: &Vec<Vec<K>>,
        log_n: usize,
        n_mles: usize,
        transcript: &mut VerifierTranscript<K>,
        unaggregated_poly_commitments: Vec<KeccakDigest>,
        aggregate_commitment: KeccakDigest,
        lambda_powers: Vec<K>,
        params: &SpeedySpartanParams<K>,
    ) -> Result<Vec<K>, Error> {
        profile!("SpeedySpartanBasefold::verify_opening");

        let eval_claims = transcript.read_field_vec();

        HyperPlonkMultiOpenBasefold::<F, K, MT, BatchedBasefold<K, MT>>::verify(
            unaggregated_poly_commitments,
            aggregate_commitment,
            lambda_powers,
            &eval_claims,
            &eval_points,
            n_mles,
            log_n,
            params.inv_log_rate,
            params.num_fri_queries,
            params.target_oracle_skip_arity,
            &params.encoding_scheme,
            transcript,
        )
        .unwrap();

        Ok(eval_claims)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::test_utils::check_proof_save_load_consistency,
        field::{
            fermat::{Fp257, Fp65537},
            odd_prime_tower::OddPrimeTower16,
            trinomial_tower::{TrinomialTower8, TrinomialTower16},
        },
        iopp::{
            fri::DEFAULT_ORACLE_SKIP, merkle_tree::MerkleTreeKeccak,
            random_foldable_codes::RandomFoldableCode,
        },
        pcs::{batched_basefold::BatchedBasefold, ring_switching::lift_unpacked_mle_coeffs},
        speedyspartan::compiler::circuit::{
            example_circuit_log_k_invalid, example_circuit_log_k_valid,
        },
        speedyspartan::{
            PCSBatchingStrategy,
            preprocessor::{PreprocessedCircuit, preprocess_circuit_basefold},
        },
    };
    use rand::{SeedableRng, rngs::StdRng};

    type MT = MerkleTreeKeccak;

    const INV_LOG_RATE: usize = 1;
    const NUM_FRI_QUERIES: usize = 10;
    const LOG_N_GATES: usize = 4;
    const VALID: bool = true;
    const INVALID: bool = false;
    const MULTI_OPEN: PCSBatchingStrategy = PCSBatchingStrategy::MultiOpen;
    const BATCH_OPEN: PCSBatchingStrategy = PCSBatchingStrategy::BatchedOpen;

    fn run_snark<F: Field, K: Field + ExtensionField<F>>(
        log_n_gates: usize,
        valid: bool,
        d: usize,
        pcs_batching_strategy: PCSBatchingStrategy,
    ) {
        let circuit = match valid {
            true => example_circuit_log_k_valid::<F, K>(log_n_gates),
            false => example_circuit_log_k_invalid::<F, K>(log_n_gates),
        };

        let mut rng = StdRng::seed_from_u64(0u64);

        let params = SpeedySpartanParams::<K> {
            inv_log_rate: INV_LOG_RATE,
            num_fri_queries: NUM_FRI_QUERIES,
            target_oracle_skip_arity: DEFAULT_ORACLE_SKIP,
            pcs_batching_strategy: pcs_batching_strategy,
            encoding_scheme: RandomFoldableCode::new(
                ((log_n_gates * log_n_gates) / d) + 2,
                INV_LOG_RATE,
                &mut rng,
            ),
            d: d,
        };

        let lifted_witness = lift_unpacked_mle_coeffs(&circuit.z);

        // preprocess
        let mut preprocessed_circuit: PreprocessedCircuit<
            F,
            K,
            MT,
            Basefold<K, MT>,
            BatchedBasefold<K, MT>,
        > = preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(circuit, params.clone())
            .unwrap();

        // commit
        let prover =
            SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::commit(
                lifted_witness.clone(),
                &mut preprocessed_circuit.transcript,
                &params,
            );

        // prove
        let mut verifier_transcript =
            SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
                preprocessed_circuit.clone(),
                &lifted_witness,
                prover.basefold_witness,
            )
            .unwrap();

        // save/load the proof before verifying the in memory proof
        let mut loaded_transcript = check_proof_save_load_consistency(&verifier_transcript);

        // verify the in memory proof
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::verify(
            &preprocessed_circuit,
            &mut verifier_transcript,
            &params,
        )
        .unwrap();

        // verify loaded proof
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::verify(
            &preprocessed_circuit,
            &mut loaded_transcript,
            &params,
        )
        .unwrap();
    }

    /// trinomial tower16, fp257, multi open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_basefold_multi_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 1, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_basefold_multi_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 2, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_basefold_multi_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 4, MULTI_OPEN);
    }

    /// odd primetower16, fp257, multi open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_basefold_multi_open_odd_prime_tower16_fp257_valid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, VALID, 1, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_basefold_multi_open_odd_prime_tower16_fp257_valid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, VALID, 2, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_basefold_multi_open_odd_prime_tower16_fp257_valid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, VALID, 4, MULTI_OPEN);
    }

    /// tower16, fp65537, multi open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_basefold_multi_open_trinomial_tower16_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, VALID, 1, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_basefold_multi_open_trinomial_tower16_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, VALID, 2, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_basefold_multi_open_trinomial_tower16_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, VALID, 4, MULTI_OPEN);
    }

    /// tower8, fp257, multi open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_basefold_multi_open_trinomial_tower8_fp257_valid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, VALID, 1, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_basefold_multi_open_trinomial_tower8_fp257_valid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, VALID, 2, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_basefold_multi_open_trinomial_tower8_fp257_valid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, VALID, 4, MULTI_OPEN);
    }

    /// tower8, fp65537, multi open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_basefold_multi_open_trinomial_tower8_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, VALID, 1, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_basefold_multi_open_trinomial_tower8_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, VALID, 2, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_basefold_multi_open_trinomial_tower8_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, VALID, 4, MULTI_OPEN);
    }

    /// tower16, fp257, multi open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_basefold_multi_open_trinomial_tower16_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, INVALID, 1, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_basefold_multi_open_trinomial_tower16_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, INVALID, 2, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_basefold_multi_open_trinomial_tower16_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, INVALID, 4, MULTI_OPEN);
    }

    /// odd prime tower16, fp257, multi open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_basefold_multi_open_odd_prime_tower16_fp257_invalid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, INVALID, 1, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_basefold_multi_open_odd_prime_tower16_fp257_invalid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, INVALID, 2, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_basefold_multi_open_odd_prime_tower16_fp257_invalid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, INVALID, 4, MULTI_OPEN);
    }

    /// tower8, fp257, multi open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_basefold_multi_open_trinomial_tower8_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, INVALID, 1, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_basefold_multi_open_trinomial_tower8_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, INVALID, 2, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_basefold_multi_open_trinomial_tower8_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, INVALID, 4, MULTI_OPEN);
    }

    /// tower8, fp65537, multi open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_basefold_multi_open_trinomial_tower8_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, INVALID, 1, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_basefold_multi_open_trinomial_tower8_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, INVALID, 2, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_basefold_multi_open_trinomial_tower8_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, INVALID, 4, MULTI_OPEN);
    }

    /// trinomial tower16, fp257, batch open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_basefold_batch_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 1, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_basefold_batch_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 2, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_basefold_batch_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 4, BATCH_OPEN);
    }

    /// odd prime tower16, fp257, batch open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_basefold_batch_open_odd_prime_tower16_fp257_valid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, VALID, 1, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_basefold_batch_open_odd_prime_tower16_fp257_valid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, VALID, 2, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_basefold_batch_open_odd_prime_tower16_fp257_valid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, VALID, 4, BATCH_OPEN);
    }

    /// tower16, fp65537, batch open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_basefold_batch_open_trinomial_tower16_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, VALID, 1, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_basefold_batch_open_trinomial_tower16_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, VALID, 2, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_basefold_batch_open_trinomial_tower16_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, VALID, 4, BATCH_OPEN);
    }

    /// tower8, fp257, batch open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_basefold_batch_open_trinomial_tower8_fp257_valid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, VALID, 1, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_basefold_batch_open_trinomial_tower8_fp257_valid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, VALID, 2, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_basefold_batch_open_trinomial_tower8_fp257_valid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, VALID, 4, BATCH_OPEN);
    }

    /// tower8, fp257, batch open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_basefold_batch_open_trinomial_tower8_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, VALID, 1, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_basefold_batch_open_trinomial_tower8_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, VALID, 2, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_basefold_batch_open_trinomial_tower8_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, VALID, 4, BATCH_OPEN);
    }

    /// trinomial tower16, fp257, batch open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_basefold_batch_open_trinomial_tower16_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, INVALID, 1, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_basefold_batch_open_trinomial_tower16_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, INVALID, 2, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_basefold_batch_open_trinomial_tower16_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, INVALID, 4, BATCH_OPEN);
    }

    /// odd prime tower16, fp257, batch open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_basefold_batch_open_odd_prime_tower16_fp257_invalid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, INVALID, 1, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_basefold_batch_open_odd_prime_tower16_fp257_invalid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, INVALID, 2, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_basefold_batch_open_odd_prime_tower16_fp257_invalid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, INVALID, 4, BATCH_OPEN);
    }

    /// tower16, fp65537, batch open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_basefold_batch_open_trinomial_tower16_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, INVALID, 1, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_basefold_batch_open_trinomial_tower16_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, INVALID, 2, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_basefold_batch_open_trinomial_tower16_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, INVALID, 4, BATCH_OPEN);
    }

    /// tower8, fp257, batch open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_basefold_batch_open_trinomial_tower8_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, INVALID, 1, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_basefold_batch_open_trinomial_tower8_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, INVALID, 2, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_basefold_batch_open_trinomial_tower8_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, INVALID, 4, BATCH_OPEN);
    }

    /// tower8, fp65537, batch open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_basefold_batch_open_trinomial_tower8_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, INVALID, 1, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_basefold_batch_open_trinomial_tower8_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, INVALID, 2, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_basefold_batch_open_trinomial_tower8_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, INVALID, 4, BATCH_OPEN);
    }
}
