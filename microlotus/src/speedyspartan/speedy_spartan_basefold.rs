use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, eq_r_eval, tensor_expand},
    },
    field::{Field, extension_field::ExtensionField},
    iopp::{fri::oracle_skip_by_target_increment, merkle_tree::MerkleTree},
    pcs::{
        basefold::{Basefold, BasefoldProof, check_fri_sumcheck_consistency, verify_basefold},
        batched_basefold::{
            BatchedBasefold, BatchedBasefoldProof, aggregate_eval_claim,
            lambda_powers_from_transcript, verify_batched_basefold_opening,
        },
        hyperplonk_multi_open::{
            HyperPlonkMultiOpen, HyperPlonkMultiOpenBasefold, HyperPlonkMultiOpenBasefoldProof,
        },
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
    pub witness_commitment: MT::Digest,
    _phantom: PhantomData<(PCS, BatchedPCS, F)>,
}

#[allow(non_snake_case)]
impl<F, K, MT, PCS, BatchedPCS> SpeedySpartanProver<F, K, MT, PCS, BatchedPCS>
    for SpeedySpartanBasefold<F, K, MT, PCS, BatchedPCS>
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<K, MT, Proof = BasefoldProof<K, MT>>,
    BatchedPCS: BatchedPCSProver<K, MT, Proof = BatchedBasefoldProof<K, MT>>,
{
    type WitnessOpeningProof = BasefoldProof<K, MT>;
    type BatchedOpeningProof = BatchedBasefoldProof<K, MT>;
    type MultiOpeningProof = HyperPlonkMultiOpenBasefoldProof<K, MT>;

    /// Makes a FRI commitment to the witness. Commitments to the circuit
    /// polynomials are handled during the preprocessing phase.
    #[allow(non_snake_case)]
    fn commit(witness: Vec<K>, params: &SpeedySpartanParams<K>) -> Self {
        profile!("SpeedySpartanBasefold::commit");

        // commit to witness - single commitment only
        let mut basefold_witness = Basefold::<K, MT>::new(
            witness.len().ilog2() as usize,
            params.inv_log_rate,
            params.num_fri_queries,
            params.target_oracle_skip_arity,
        );

        let mut commit_transcript = ProofTranscript::<K>::new();
        basefold_witness
            .commit(&witness, &params.encoding_scheme, &mut commit_transcript)
            .unwrap();
        let witness_commitment = basefold_witness.initial_commitment();

        Self {
            basefold_witness,
            witness_commitment,
            _phantom: PhantomData,
        }
    }

    fn witness_commitment(&self) -> MT::Digest {
        self.witness_commitment.clone()
    }

    fn prove_opening(
        eval_claim: K,
        mle: Vec<K>,
        eval_point: &Vec<K>,
        pcs_prover: PCS,
        params: &SpeedySpartanParams<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<BasefoldProof<K, MT>, Error> {
        profile!("SpeedySpartanBasefold::prove_opening");

        let mut pcs_prover = pcs_prover;

        // set eval claim internally in pcs prover, write claim to transcript
        let eq_eval_point = tensor_expand(eval_point);
        pcs_prover.setup_sumcheck(eval_claim, mle, eq_eval_point);
        transcript.absorb_field_elm(eval_claim);

        // prove eval claim
        pcs_prover.prove(&params.encoding_scheme, transcript)
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_opening(
        transcript: &mut ProofTranscript<K>,
        proof: &BasefoldProof<K, MT>,
        witness_commitment: &MT::Digest,
        eval_point: &Vec<K>,
        eval_claim: K,
        log_n: usize,
        params: &SpeedySpartanParams<K>,
    ) -> Result<(), Error> {
        profile!("SpeedySpartanBasefold::verify_opening");

        transcript.absorb_field_elm(eval_claim);

        let oracle_skipping_arities = oracle_skip_by_target_increment(
            log_n,
            params.target_oracle_skip_arity,
        )
        .expect("invalid oracle skipping parameters");

        verify_basefold::<K, MT>(
            transcript,
            proof,
            witness_commitment,
            eval_claim,
            eval_point,
            &params.encoding_scheme,
            log_n,
            params.inv_log_rate,
            &oracle_skipping_arities,
            params.num_fri_queries,
            false,
        );

        Ok(())
    }

    fn prove_batched_opening(
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>,
        eval_point: &Vec<K>,
        pcs_prover: BatchedPCS,
        params: &SpeedySpartanParams<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<BatchedBasefoldProof<K, MT>, Error> {
        let mut pcs_prover = pcs_prover;
        let eq_eval_point = tensor_expand(eval_point);
        pcs_prover.set_eval_point(eval_point.clone());
        // set eval claim internally in pcs prover, write claim to transcript
        pcs_prover.setup_sumcheck(eval_claims, mles, eq_eval_point);
        pcs_prover.prove(&params.encoding_scheme, transcript)
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_batched_opening(
        transcript: &mut ProofTranscript<K>,
        proof: &BatchedBasefoldProof<K, MT>,
        unaggregated_poly_commitments: &[MT::Digest],
        eval_point: &Vec<K>,
        eval_claims: &[K],
        log_n: usize,
        params: &SpeedySpartanParams<K>,
    ) -> Result<(), Error> {
        profile!("SpeedySpartanBasefold::verify_opening");

        transcript.absorb_field_vec(eval_claims);
        transcript.absorb_field_vec(eval_point);

        let lambda_powers = lambda_powers_from_transcript(transcript, eval_claims.len());
        let expected_aggregate_eval_claim = aggregate_eval_claim(&lambda_powers, eval_claims);

        let initial_aggregate_commitment =
            proof.batched_fri.aggregate_merkle_proofs[0].root().clone();
        transcript.absorb_bytes(MT::digest_to_bytes(&initial_aggregate_commitment).as_slice());

        let oracle_skipping_arities = oracle_skip_by_target_increment(
            log_n,
            params.target_oracle_skip_arity,
        )
        .unwrap();

        let (running_claim, fold_challenges) = verify_batched_basefold_opening(
            transcript,
            proof,
            expected_aggregate_eval_claim,
            unaggregated_poly_commitments,
            &lambda_powers,
            &params.encoding_scheme,
            log_n,
            params.inv_log_rate,
            &oracle_skipping_arities,
            params.num_fri_queries,
            eval_claims.len(),
        );

        // fri folds high to low atm so we need to reverse the challenges
        let mut challenges_in_variable_order = fold_challenges;
        challenges_in_variable_order.reverse();
        let eq_at_r = eq_r_eval(eval_point, &challenges_in_variable_order);
        check_fri_sumcheck_consistency(
            proof.batched_fri.final_oracle,
            running_claim,
            eq_at_r,
        );

        Ok(())
    }

    fn prove_multi_opening(
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>,
        eval_points: Vec<Vec<K>>,
        batched_pcs_prover: BatchedPCS,
        params: &SpeedySpartanParams<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<HyperPlonkMultiOpenBasefoldProof<K, MT>, Error> {
        profile!("SpeedySpartanBasefold::prove_multi_opening");

        // setup multi open prover
        let hyperplonk_multi_open =
            HyperPlonkMultiOpenBasefold::<F, K, MT, BatchedBasefold<K, MT>>::new(
                &mles,
                &eval_points,
                &eval_claims,
                FoldDirection::HighToLow,
                transcript,
            );

        // prove multi open sumcheck
        let (_, multi_open_challenges, sumcheck) =
            hyperplonk_multi_open.prove_sumcheck(transcript)?;

        // prove sumcheck eval reduction
        let (_, evals_at_a2, batched) =
            HyperPlonkMultiOpenBasefold::prove_sumcheck_reduction_openings(
                multi_open_challenges,
                mles,
                batched_pcs_prover,
                &params.encoding_scheme,
                transcript,
            )?;

        Ok(HyperPlonkMultiOpenBasefoldProof {
            sumcheck,
            evals_at_a2,
            batched,
        })
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_multi_opening(
        transcript: &mut ProofTranscript<K>,
        proof: &HyperPlonkMultiOpenBasefoldProof<K, MT>,
        unaggregated_poly_commitments: &[MT::Digest],
        eval_points: &[Vec<K>],
        eval_claims: &[K],
        log_n: usize,
        params: &SpeedySpartanParams<K>,
    ) -> Result<(), Error> {
        profile!("SpeedySpartanBasefold::verify_opening");

        let eval_claims = eval_claims.to_vec();
        let eval_points = eval_points.to_vec();
        HyperPlonkMultiOpenBasefold::<F, K, MT, BatchedBasefold<K, MT>>::verify(
            unaggregated_poly_commitments,
            &eval_claims,
            &eval_points,
            eval_points.len(),
            log_n,
            params.inv_log_rate,
            params.num_fri_queries,
            params.target_oracle_skip_arity,
            &params.encoding_scheme,
            &proof.sumcheck,
            &proof.evals_at_a2,
            &proof.batched,
            transcript,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::transcript::ProofTranscript,
        field::{
            fermat::{Fp257, Fp65537},
            odd_prime_tower::OddPrimeTower16,
            trinomial_tower::{TrinomialTower8, TrinomialTower16},
        },
        iopp::{fri::DEFAULT_ORACLE_SKIP, merkle_tree::MerkleTreeKeccak},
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
            encoding_scheme: crate::iopp::random_foldable_codes::RandomFoldableCode::new(
                ((log_n_gates * log_n_gates) / d) + 2,
                INV_LOG_RATE,
                &mut rng,
            ),
            d: d,
        };

        let lifted_witness = lift_unpacked_mle_coeffs(&circuit.z);

        // preprocess
        let preprocessed_circuit: PreprocessedCircuit<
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
                &params,
            );

        let witness_commitment = prover.witness_commitment();

        // prove
        let proof =
            SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
                preprocessed_circuit.clone(),
                &lifted_witness,
                prover.basefold_witness,
                witness_commitment.clone(),
            )
            .unwrap();

        // verify the in memory proof
        let mut transcript = ProofTranscript::<K>::new();
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::verify(
            &preprocessed_circuit,
            &proof,
            witness_commitment,
            &params,
            &mut transcript,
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
