use crate::{
    core::{transcript::ProofTranscript, utils::Error},
    field::{Field, extension_field::ExtensionField},
    iopp::merkle_tree::MerkleTree,
    pcs::{
        batched_microlotus::{
            BatchedMicrolotus, BatchedMicrolotusProof, verify_batched_microlotus_opening,
        },
        hyperplonk_multi_open::{
            HyperPlonkMultiOpen, HyperPlonkMultiOpenMicrolotus, HyperPlonkMultiOpenMicrolotusProof,
        },
        microlotus::{Microlotus, MicrolotusProof, verify_microlotus},
        pcs::{BatchedPCSProver, PCSProver},
        ring_switching::{pack_mle, unlift_mle_coeffs},
    },
    profile,
    speedyspartan::{SpeedySpartanParams, SpeedySpartanProver},
    sumcheck::sumcheck::FoldDirection,
};
use std::marker::PhantomData;

#[derive(Clone)]
pub struct SpeedySpartanMicrolotus<F, K, MT, PCS, BatchedPCS>
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<K, MT>,
    BatchedPCS: BatchedPCSProver<K, MT>,
{
    pub microlotus_witness: Microlotus<F, K, MT>,
    pub witness_commitment: MT::Digest,
    _phantom: PhantomData<(PCS, BatchedPCS, F)>,
}

#[allow(non_snake_case)]
impl<F, K, MT, PCS, BatchedPCS> SpeedySpartanProver<F, K, MT, PCS, BatchedPCS>
    for SpeedySpartanMicrolotus<F, K, MT, PCS, BatchedPCS>
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<K, MT, Proof = MicrolotusProof<K, MT>>,
    BatchedPCS: BatchedPCSProver<K, MT, Proof = BatchedMicrolotusProof<K, MT>>,
{
    type WitnessOpeningProof = MicrolotusProof<K, MT>;
    type BatchedOpeningProof = BatchedMicrolotusProof<K, MT>;
    type MultiOpeningProof = HyperPlonkMultiOpenMicrolotusProof<K, MT>;

    /// Makes a FRI commitment to the witness. Commitments to the circuit
    /// polynomials are handled during the preprocessing phase.
    #[allow(non_snake_case)]
    fn commit(packed_witness: Vec<K>, params: &SpeedySpartanParams<K>) -> Self {
        profile!("SpeedySpartanMicrolotus::commit");

        let packed_log_n = packed_witness.len().ilog2() as usize;
        let unpacked_log_n = packed_log_n + K::LOG_DEGREE;

        // commit to witness
        let mut microlotus_witness = Microlotus::<F, K, MT>::new(
            unpacked_log_n,
            params.inv_log_rate,
            params.num_fri_queries,
            params.target_oracle_skip_arity,
        );

        let mut commit_transcript = ProofTranscript::<K>::new();
        microlotus_witness
            .commit(
                &packed_witness,
                &params.encoding_scheme,
                &mut commit_transcript,
            )
            .unwrap();
        let witness_commitment = microlotus_witness.initial_commitment();

        Self {
            microlotus_witness,
            witness_commitment,
            _phantom: PhantomData,
        }
    }

    fn witness_commitment(&self) -> MT::Digest {
        self.witness_commitment.clone()
    }

    fn prove_opening(
        eval_claim: K,
        lifted_unpacked_mle: Vec<K>,
        eval_point: &Vec<K>,
        pcs_prover: PCS,
        params: &SpeedySpartanParams<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<MicrolotusProof<K, MT>, Error> {
        profile!("SpeedySpartanMicrolotus::prove_opening");

        let mut pcs_prover = pcs_prover;

        let unpacked_mle = unlift_mle_coeffs(&lifted_unpacked_mle);
        let packed_mle = pack_mle(&unpacked_mle);

        // set eval claim internally in pcs prover
        pcs_prover.set_eval_claim(eval_claim);
        pcs_prover.set_mle(packed_mle);
        pcs_prover.set_eval_point(eval_point.clone());

        // prove eval claim (Microlotus::prove absorbs the claim and eval point)
        pcs_prover.prove(&params.encoding_scheme, transcript)
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_opening(
        transcript: &mut ProofTranscript<K>,
        proof: &MicrolotusProof<K, MT>,
        witness_commitment: &MT::Digest,
        eval_point: &Vec<K>,
        eval_claim: K,
        log_n: usize,
        params: &SpeedySpartanParams<K>,
    ) -> Result<(), Error> {
        profile!("SpeedySpartanMicrolotus::verify_opening");

        verify_microlotus::<F, K, MT>(
            transcript,
            proof,
            witness_commitment,
            eval_claim,
            eval_point,
            &params.encoding_scheme,
            log_n,
            params.inv_log_rate,
            params.target_oracle_skip_arity,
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
    ) -> Result<BatchedMicrolotusProof<K, MT>, Error> {
        let mut pcs_prover = pcs_prover;

        let unpacked_mles: Vec<Vec<F>> = mles.iter().map(|mle| unlift_mle_coeffs(mle)).collect();
        let packed_mles = unpacked_mles
            .iter()
            .map(|unpacked_mle| pack_mle(unpacked_mle))
            .collect::<Vec<Vec<K>>>();

        // set eval claim internally in pcs prover
        pcs_prover.set_eval_claims(eval_claims);
        pcs_prover.set_mles(packed_mles);
        pcs_prover.set_eval_point(eval_point.clone());

        // prove eval claim (BatchedMicrolotus::prove absorbs claims and eval point)
        pcs_prover.prove(&params.encoding_scheme, transcript)
    }

    fn verify_batched_opening(
        transcript: &mut ProofTranscript<K>,
        proof: &BatchedMicrolotusProof<K, MT>,
        unaggregated_poly_commitments: &[MT::Digest],
        eval_point: &Vec<K>,
        eval_claims: &[K],
        log_n: usize,
        params: &SpeedySpartanParams<K>,
    ) -> Result<(), Error> {
        verify_batched_microlotus_opening::<F, K, MT>(
            transcript,
            proof,
            eval_claims,
            eval_point,
            unaggregated_poly_commitments,
            &params.encoding_scheme,
            log_n,
            params.inv_log_rate,
            params.target_oracle_skip_arity,
            params.num_fri_queries,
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
    ) -> Result<HyperPlonkMultiOpenMicrolotusProof<K, MT>, Error> {
        // setup multi open prover
        let hyperplonk_multi_open =
            HyperPlonkMultiOpenMicrolotus::<F, K, MT, BatchedMicrolotus<F, K, MT>>::new(
                &mles,
                &eval_points,
                &eval_claims,
                FoldDirection::HighToLow,
                transcript,
            );

        // prove multi open sumcheck
        let (_, multi_open_challenges, sumcheck) =
            hyperplonk_multi_open.prove_sumcheck(transcript)?;

        // convert lifted unpacked mles to packed mles for Microlotus
        // prove_sumcheck_reduction_openings expects packed polynomials
        let unpacked_mles: Vec<Vec<F>> = mles.iter().map(|mle| unlift_mle_coeffs(mle)).collect();
        let packed_mles: Vec<Vec<K>> = unpacked_mles
            .iter()
            .map(|unpacked_mle| pack_mle(unpacked_mle))
            .collect();

        // prove sumcheck eval reduction
        let (_, evals_at_a2, batched) =
            HyperPlonkMultiOpenMicrolotus::prove_sumcheck_reduction_openings(
                multi_open_challenges,
                packed_mles,
                batched_pcs_prover,
                &params.encoding_scheme,
                transcript,
            )?;

        Ok(HyperPlonkMultiOpenMicrolotusProof {
            sumcheck,
            evals_at_a2,
            batched,
        })
    }

    fn verify_multi_opening(
        transcript: &mut ProofTranscript<K>,
        proof: &HyperPlonkMultiOpenMicrolotusProof<K, MT>,
        unaggregated_poly_commitments: &[MT::Digest],
        eval_points: &[Vec<K>],
        eval_claims: &[K],
        log_n: usize,
        params: &SpeedySpartanParams<K>,
    ) -> Result<(), Error> {
        profile!("SpeedySpartanMicrolotus::verify_multi_opening");

        let eval_claims = eval_claims.to_vec();
        let eval_points = eval_points.to_vec();
        HyperPlonkMultiOpenMicrolotus::<F, K, MT, BatchedMicrolotus<F, K, MT>>::verify(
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
            extension_field::ExtensionField,
            fermat::{Fp257, Fp65537},
            odd_prime_tower::OddPrimeTower16,
            trinomial_tower::{TrinomialTower8, TrinomialTower16},
        },
        iopp::{fri::DEFAULT_ORACLE_SKIP, merkle_tree::MerkleTreeKeccak},
        pcs::{
            microlotus::Microlotus,
            ring_switching::{lift_unpacked_mle_coeffs, pack_mle},
        },
        speedyspartan::compiler::circuit::{
            example_circuit_log_k_invalid, example_circuit_log_k_valid,
        },
        speedyspartan::{
            PCSBatchingStrategy, SpeedySpartanParams,
            preprocessor::{PreprocessedCircuit, preprocess_circuit_microlotus},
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

        let witness_lifted = lift_unpacked_mle_coeffs(&circuit.z);
        let witness_packed = pack_mle(&circuit.z);

        let params = SpeedySpartanParams::<K> {
            inv_log_rate: INV_LOG_RATE,
            num_fri_queries: NUM_FRI_QUERIES,
            target_oracle_skip_arity: DEFAULT_ORACLE_SKIP,
            pcs_batching_strategy: pcs_batching_strategy,
            encoding_scheme: crate::iopp::random_foldable_codes::RandomFoldableCode::new(
                (log_n_gates * log_n_gates) / d,
                INV_LOG_RATE,
                &mut rng,
            ),
            d: d,
        };

        // preprocess
        let preprocessed_circuit: PreprocessedCircuit<
            F,
            K,
            MT,
            Microlotus<F, K, MT>,
            BatchedMicrolotus<F, K, MT>,
        > = preprocess_circuit_microlotus::<F, K, MT, Microlotus<F, K, MT>>(
            circuit,
            params.clone(),
        )
        .unwrap();

        // commit
        let prover = SpeedySpartanMicrolotus::<
            F,
            K,
            MT,
            Microlotus<F, K, MT>,
            BatchedMicrolotus<F, K, MT>,
        >::commit(witness_packed, &params);

        let witness_commitment = prover.witness_commitment();

        // prove
        let proof = SpeedySpartanMicrolotus::<
            F,
            K,
            MT,
            Microlotus<F, K, MT>,
            BatchedMicrolotus<F, K, MT>,
        >::prove(
            preprocessed_circuit.clone(),
            &witness_lifted,
            prover.microlotus_witness,
            witness_commitment.clone(),
        )
        .unwrap();

        // verify the in memory proof
        let mut transcript = ProofTranscript::<K>::new();
        SpeedySpartanMicrolotus::<F, K, MT, Microlotus<F, K, MT>, BatchedMicrolotus<F, K, MT>>::verify(
            &preprocessed_circuit,
            &proof,
            witness_commitment,
            &params,
            &mut transcript,
        )
        .unwrap();
    }

    /// tower16, fp257, multi open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_microlotus_multi_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 1, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_microlotus_multi_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 2, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_microlotus_multi_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 4, MULTI_OPEN);
    }

    /// tower16, fp257, multi open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_microlotus_multi_open_odd_prime_tower16_fp257_valid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, VALID, 1, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_microlotus_multi_open_odd_prime_tower16_fp257_valid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, VALID, 2, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_microlotus_multi_open_odd_prime_tower16_fp257_valid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, VALID, 4, MULTI_OPEN);
    }

    /// tower16, fp65537, multi open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_microlotus_multi_open_trinomial_tower16_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, VALID, 1, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_microlotus_multi_open_trinomial_tower16_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, VALID, 2, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_microlotus_multi_open_trinomial_tower16_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, VALID, 4, MULTI_OPEN);
    }

    /// tower8, fp257, multi open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_microlotus_multi_open_trinomial_tower8_fp257_valid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, VALID, 1, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_microlotus_multi_open_trinomial_tower8_fp257_valid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, VALID, 2, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_microlotus_multi_open_trinomial_tower8_fp257_valid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, VALID, 4, MULTI_OPEN);
    }

    /// tower8, fp65537, multi open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_microlotus_multi_open_trinomial_tower8_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, VALID, 1, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_microlotus_multi_open_trinomial_tower8_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, VALID, 2, MULTI_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_microlotus_multi_open_trinomial_tower8_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, VALID, 4, MULTI_OPEN);
    }

    /// tower16, fp257, multi open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_microlotus_multi_open_trinomial_tower16_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, INVALID, 1, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_microlotus_multi_open_trinomial_tower16_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, INVALID, 2, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_microlotus_multi_open_trinomial_tower16_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, INVALID, 4, MULTI_OPEN);
    }

    /// odd prime tower16, fp257, multi open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_microlotus_multi_open_odd_prime_tower16_fp257_invalid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, INVALID, 1, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_microlotus_multi_open_odd_prime_tower16_fp257_invalid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, INVALID, 2, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_microlotus_multi_open_odd_prime_tower16_fp257_invalid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, INVALID, 4, MULTI_OPEN);
    }

    /// tower8, fp257, multi open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_microlotus_multi_open_trinomial_tower8_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, INVALID, 1, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_microlotus_multi_open_trinomial_tower8_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, INVALID, 2, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_microlotus_multi_open_trinomial_tower8_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, INVALID, 4, MULTI_OPEN);
    }

    /// tower8, fp65537, multi open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_microlotus_multi_open_trinomial_tower8_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, INVALID, 1, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_microlotus_multi_open_trinomial_tower8_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, INVALID, 2, MULTI_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_microlotus_multi_open_trinomial_tower8_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, INVALID, 4, MULTI_OPEN);
    }

    /// tower16, fp257, batch open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_microlotus_batch_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 1, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_microlotus_batch_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 2, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_microlotus_batch_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 4, BATCH_OPEN);
    }

    /// odd prime tower16, fp257, batch open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_microlotus_batch_open_odd_prime_tower16_fp257_valid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, VALID, 1, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_microlotus_batch_open_odd_prime_tower16_fp257_valid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, VALID, 2, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_microlotus_batch_open_odd_prime_tower16_fp257_valid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, VALID, 4, BATCH_OPEN);
    }

    /// tower16, fp65537, batch open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_microlotus_batch_open_trinomial_tower16_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, VALID, 1, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_microlotus_batch_open_trinomial_tower16_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, VALID, 2, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_microlotus_batch_open_trinomial_tower16_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, VALID, 4, BATCH_OPEN);
    }

    /// tower8, fp257, batch open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_microlotus_batch_open_trinomial_tower8_fp257_valid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, VALID, 1, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_microlotus_batch_open_trinomial_tower8_fp257_valid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, VALID, 2, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_microlotus_batch_open_trinomial_tower8_fp257_valid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, VALID, 4, BATCH_OPEN);
    }

    /// tower8, fp257, batch open, valid circuit, d=1,2,4
    #[test]
    fn test_speedy_spartan_d1_microlotus_batch_open_trinomial_tower8_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, VALID, 1, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d2_microlotus_batch_open_trinomial_tower8_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, VALID, 2, BATCH_OPEN);
    }
    #[test]
    fn test_speedy_spartan_d4_microlotus_batch_open_trinomial_tower8_fp65537_valid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, VALID, 4, BATCH_OPEN);
    }

    /// tower16, fp257, batch open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_microlotus_batch_open_trinomial_tower16_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, INVALID, 1, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_microlotus_batch_open_trinomial_tower16_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, INVALID, 2, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_microlotus_batch_open_trinomial_tower16_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, INVALID, 4, BATCH_OPEN);
    }

    /// odd prime tower16, fp257, batch open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_microlotus_batch_open_odd_prime_tower16_fp257_invalid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, INVALID, 1, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_microlotus_batch_open_odd_prime_tower16_fp257_invalid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, INVALID, 2, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_microlotus_batch_open_odd_prime_tower16_fp257_invalid() {
        run_snark::<Fp257, OddPrimeTower16<Fp257>>(LOG_N_GATES, INVALID, 4, BATCH_OPEN);
    }

    /// tower16, fp65537, batch open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_microlotus_batch_open_trinomial_tower16_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, INVALID, 1, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_microlotus_batch_open_trinomial_tower16_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, INVALID, 2, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_microlotus_batch_open_trinomial_tower16_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower16<Fp65537>>(LOG_N_GATES, INVALID, 4, BATCH_OPEN);
    }

    /// tower8, fp257, batch open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_microlotus_batch_open_trinomial_tower8_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, INVALID, 1, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_microlotus_batch_open_trinomial_tower8_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, INVALID, 2, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_microlotus_batch_open_trinomial_tower8_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower8<Fp257>>(LOG_N_GATES, INVALID, 4, BATCH_OPEN);
    }

    /// tower8, fp65537, batch open, invalid circuit, d=1,2,4
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_microlotus_batch_open_trinomial_tower8_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, INVALID, 1, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d2_microlotus_batch_open_trinomial_tower8_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, INVALID, 2, BATCH_OPEN);
    }
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d4_microlotus_batch_open_trinomial_tower8_fp65537_invalid() {
        run_snark::<Fp65537, TrinomialTower8<Fp65537>>(LOG_N_GATES, INVALID, 4, BATCH_OPEN);
    }
}
