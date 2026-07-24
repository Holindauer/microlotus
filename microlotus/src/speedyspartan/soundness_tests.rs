//! Adversarial tests for SpeedySpartan statement binding and transcript ordering.

#[cfg(test)]
mod tests {
    use crate::{
        core::transcript::ProofTranscript,
        field::{
            extension_field::ExtensionField,
            fermat::Fp257,
            field::Field,
            trinomial_tower::TrinomialTower16,
        },
        iopp::{fri::DEFAULT_ORACLE_SKIP, merkle_tree::{MerkleTree, MerkleTreeKeccak}},
        pcs::{
            basefold::Basefold,
            batched_basefold::BatchedBasefold,
            hyperplonk_multi_open::absorb_hyperplonk_opening_statement,
            ring_switching::lift_unpacked_mle_coeffs,
        },
        speedyspartan::{
            PCSBatchingStrategy, SpeedySpartanParams, SpeedySpartanProver,
            absorb_circuit_instance_digest, absorb_witness_commitment,
            compiler::{
                circuit::{circuit_satisfiability_check, example_circuit_log_k_4, example_circuit_log_k_valid},
                dag::CircuitDAG,
            },
            preprocessor::preprocess_circuit_basefold,
            speedy_spartan_basefold::SpeedySpartanBasefold,
        },
    };
    use rand::{SeedableRng, rngs::StdRng};

    type F = Fp257;
    type K = TrinomialTower16<Fp257>;
    type MT = MerkleTreeKeccak;

    fn test_params(log_n_gates: usize) -> SpeedySpartanParams<K> {
        let mut rng = StdRng::seed_from_u64(0);
        SpeedySpartanParams {
            inv_log_rate: 1,
            num_fri_queries: 10,
            target_oracle_skip_arity: DEFAULT_ORACLE_SKIP,
            pcs_batching_strategy: PCSBatchingStrategy::MultiOpen,
            encoding_scheme: crate::iopp::random_foldable_codes::RandomFoldableCode::new(
                ((log_n_gates * log_n_gates) / 1) + 2,
                1,
                &mut rng,
            ),
            d: 1,
        }
    }

    fn example_circuit_with_public_inputs() -> crate::speedyspartan::compiler::circuit::Circuit<F, K> {
        example_circuit_log_k_4::<F, K>()
    }

    #[test]
    fn test_constant_one_wire_rejects_zero() {
        let mut circuit = example_circuit_log_k_valid::<F, K>(4);
        circuit.z[0] = F::ZERO;
        assert!(!circuit_satisfiability_check(&circuit));
    }

    #[test]
    fn test_public_input_mutation_unsatisfiable() {
        let mut circuit = example_circuit_with_public_inputs();
        assert!(!circuit.public_inputs.is_empty());
        let (wire, _) = circuit.public_inputs[0];
        circuit.z[wire] = F::ZERO;
        assert!(!circuit_satisfiability_check(&circuit));
    }

    #[test]
    #[should_panic(expected = "public input statement does not match circuit instance")]
    fn test_verify_rejects_wrong_public_input_statement() {
        let log_n_gates = 4;
        let circuit = example_circuit_with_public_inputs();
        let params = test_params(log_n_gates);
        let preprocessed =
            preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(circuit, params.clone())
                .unwrap();
        let witness = lift_unpacked_mle_coeffs(&example_circuit_with_public_inputs().z);
        let prover = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::commit(
            witness.clone(),
            &params,
        );
        let witness_commitment = prover.witness_commitment();
        let proof = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
            preprocessed.clone(),
            &witness,
            prover.basefold_witness,
            witness_commitment.clone(),
        )
        .unwrap();

        let mut wrong_public_inputs = preprocessed.public_inputs.clone();
        wrong_public_inputs[0].1 = wrong_public_inputs[0].1 + F::ONE;

        let mut transcript = ProofTranscript::<K>::new();
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::verify(
            &preprocessed,
            &proof,
            witness_commitment,
            &wrong_public_inputs,
            &params,
            &mut transcript,
        )
        .unwrap();
    }

    #[test]
    fn test_assert_eq_wire_const_rejects_forged_value() {
        let mut c = CircuitDAG::<F, K>::new();
        let _one = c.one();
        let wire = c.input(F::from(7));
        c.assert_eq_wire_const(wire, F::from(7));
        let mut circuit = c.build();
        assert!(circuit_satisfiability_check(&circuit));
        circuit.z[wire.0] = F::from(9);
        assert!(!circuit_satisfiability_check(&circuit));
    }

    #[test]
    #[should_panic]
    fn test_verify_rejects_circuit_instance_digest_mismatch() {
        let log_n_gates = 4;
        let circuit = example_circuit_log_k_valid::<F, K>(log_n_gates);
        let params = test_params(log_n_gates);
        let mut preprocessed =
            preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(circuit, params.clone())
                .unwrap();
        let witness = lift_unpacked_mle_coeffs(&example_circuit_log_k_valid::<F, K>(log_n_gates).z);
        let prover = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::commit(
            witness.clone(),
            &params,
        );
        let witness_commitment = prover.witness_commitment();
        let proof = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
            preprocessed.clone(),
            &witness,
            prover.basefold_witness,
            witness_commitment.clone(),
        )
        .unwrap();

        preprocessed.circuit_instance_digest[0] ^= 0xff;

        let mut transcript = ProofTranscript::<K>::new();
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::verify(
            &preprocessed,
            &proof,
            witness_commitment,
            &preprocessed.public_inputs,
            &params,
            &mut transcript,
        )
        .unwrap();
    }

    #[test]
    fn test_tau_depends_on_witness_commitment() {
        let digest = [1u8; 32];
        let commitment_a = MT::digest_from_bytes(&[2u8; 32]);
        let commitment_b = MT::digest_from_bytes(&[3u8; 32]);

        let mut transcript_a = ProofTranscript::<K>::new();
        absorb_circuit_instance_digest(&mut transcript_a, &digest);
        absorb_witness_commitment::<K, MT>(&mut transcript_a, &commitment_a);
        let tau_a = transcript_a.squeeze_field_vector(4);

        let mut transcript_b = ProofTranscript::<K>::new();
        absorb_circuit_instance_digest(&mut transcript_b, &digest);
        absorb_witness_commitment::<K, MT>(&mut transcript_b, &commitment_b);
        let tau_b = transcript_b.squeeze_field_vector(4);

        assert_ne!(tau_a, tau_b);
    }

    #[test]
    fn test_hyperplonk_batching_challenge_depends_on_claims() {
        let claims_a = vec![K::lift(F::from(1)), K::lift(F::from(2)), K::lift(F::from(3)), K::lift(F::from(4))];
        let claims_b = vec![K::lift(F::from(1)), K::lift(F::from(2)), K::lift(F::from(3)), K::lift(F::from(5))];
        let points = vec![vec![K::lift(F::from(1)); 3]; 4];

        let mut transcript_a = ProofTranscript::<K>::new();
        absorb_hyperplonk_opening_statement(&mut transcript_a, &claims_a, &points);
        let challenge_a = transcript_a.squeeze_field_vector(2);

        let mut transcript_b = ProofTranscript::<K>::new();
        absorb_hyperplonk_opening_statement(&mut transcript_b, &claims_b, &points);
        let challenge_b = transcript_b.squeeze_field_vector(2);

        assert_ne!(challenge_a, challenge_b);
    }
}
