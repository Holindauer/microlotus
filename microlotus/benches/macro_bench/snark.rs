use criterion::{criterion_group, criterion_main, Criterion, BatchSize, black_box};
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak,},
    snark::{
        speedy_spartan::{SpeedySpartanProver, PCSBatchingStrategy}, 
        speedy_spartan_basefold::SpeedySpartanBasefold,
        speedy_spartan_fri_binius::SpeedySpartanFRIBinius, 
        preprocessor::{preprocess_circuit_fri_binius, preprocess_circuit_basefold, PreprocessedCircuit}, 
    },
    compiler::circuit::{Circuit, example_circuit_log_k_valid},
    pcs::{
        ring_switching::{lift_unpacked_mle_coeffs, pack_mle}, 
        fri_binius::FRIBinius, 
        basefold::Basefold,
        batched_fri_binius::BatchedFRIBinius,
        batched_basefold::BatchedBasefold
    }
};

type F = FermatPrimeField;
type K = FermatTower<F>;
type MT = MerkleTreeKeccak;

const RFC_SEED: u64 = 0;
const INV_LOG_RATE: usize = 1;
const NUM_FRI_QUERIES: usize = 10;
const ORACLE_SKIPPING: usize = 1;
const NUM_GATES_AND_SHOUT_DS: [(usize, usize); 11] = [
    (8, 1), (8, 2), (8, 4), 
    (12, 1), (12, 2), (12, 3), (12, 4), (12, 6), 
    // // (16, 1),  // too much memory at the moment
    (16, 2), (16, 4), (16, 8),
    ];

fn bench_snark_fri_binius_n_gates(c: &mut Criterion, num_gates: usize, shout_d: usize, pcs_batching_strategy: PCSBatchingStrategy) {
    
    // inputs
    let compiled_circuit: Circuit<F, K> = example_circuit_log_k_valid::<F, K>(num_gates);
    let witness_lifted = lift_unpacked_mle_coeffs(&compiled_circuit.z);
    let witness_packed = pack_mle(&compiled_circuit.z);

    let encoding_scheme = RandomFoldableCode::new(INV_LOG_RATE, RFC_SEED);

    // setup bench for heavy workloads (low sample size)
    let mut group = c.benchmark_group(format!("snark_fri_binius_gates_log_gates_{}_shout_d_{}", num_gates, shout_d));

    group.bench_function("preprocess", |b| {
        b.iter_batched(
            || compiled_circuit.clone(), // not timed
            |compiled_circuit| {         // timed
                let preprocessed_circuit: PreprocessedCircuit<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>> = 
                    preprocess_circuit_fri_binius::<F, K, MT, FRIBinius<F, K, MT>>(
                        compiled_circuit, 
                        INV_LOG_RATE, 
                        NUM_FRI_QUERIES, 
                        ORACLE_SKIPPING,
                        shout_d,
                        pcs_batching_strategy,
                        &encoding_scheme
                    ).unwrap();

                black_box(preprocessed_circuit);
            },
            BatchSize::LargeInput,
        )
    });

    // commit manually for next benchmark
    let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>> = 
        preprocess_circuit_fri_binius::<F, K, MT, FRIBinius<F, K, MT>>(
            compiled_circuit.clone(), 
            INV_LOG_RATE, 
            NUM_FRI_QUERIES, 
            ORACLE_SKIPPING,
            shout_d,
            pcs_batching_strategy,
            &encoding_scheme
        ).unwrap();

    group.bench_function("commit", |b| {
        b.iter_batched(
            || (witness_packed.clone(), preprocessed_circuit.transcript.clone()), // not timed
            |(witness_packed, mut transcript)| {                                  // timed
                let prover =  SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::commit(
                    witness_packed,
                    INV_LOG_RATE, 
                    &encoding_scheme,
                    &mut transcript,
                    NUM_FRI_QUERIES,
                    ORACLE_SKIPPING
                );

                black_box(prover);
            },
            BatchSize::LargeInput,
        )
    });

    // commit witness manually for next benchmark
    let prover =  
        SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::commit(
            witness_packed,
            INV_LOG_RATE, 
            &encoding_scheme,
            &mut preprocessed_circuit.transcript,
            NUM_FRI_QUERIES,
            ORACLE_SKIPPING
        );

    group.bench_function("prove", |b| {
        b.iter_batched(
            || (prover.clone(), preprocessed_circuit.clone()), // not timed
            |(prover, preprocessed_circuit)| {                 // timed
                let verifier_transcript = 
                    SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::prove(
                        preprocessed_circuit,
                        &witness_lifted,
                        prover.fri_binius_witness,
                    ).unwrap();
        

                black_box(verifier_transcript);
            },
            BatchSize::LargeInput,
        )
    });

    // prove manually for next benchmark
    let verifier_transcript = 
        SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::prove(
            preprocessed_circuit.clone(),
            &witness_lifted,
            prover.fri_binius_witness,
        ).unwrap();


    group.bench_function("verify", |b| {
        b.iter_batched(
            || (preprocessed_circuit.clone(), verifier_transcript.clone()), // not timed
            |(preprocessed_circuit, mut verifier_transcript)| {             // timed
                let result = SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::verify(
                    preprocessed_circuit,
                    &mut verifier_transcript, 
                    NUM_FRI_QUERIES, 
                    ORACLE_SKIPPING,
                    &encoding_scheme,
                ).unwrap();

                black_box(result);
            },
            BatchSize::LargeInput,
        )
    });
    
    group.finish();
}

fn bench_snark_basefold_n_gates(c: &mut Criterion, num_gates: usize, shout_d: usize, pcs_batching_strategy: PCSBatchingStrategy) {
        
    // inputs
    let compiled_circuit: Circuit<F, K> = example_circuit_log_k_valid::<F, K>(num_gates);
    let witness_lifted = lift_unpacked_mle_coeffs(&compiled_circuit.z);

    let encoding_scheme = RandomFoldableCode::new(INV_LOG_RATE, RFC_SEED);

    // setup bench for heavy workloads (low sample size)
    let mut group = c.benchmark_group(format!("snark_basefold_gates_log_gates_{}_shout_d_{}", num_gates, shout_d));

    group.bench_function("preprocess", |b| {
        b.iter_batched(
            || compiled_circuit.clone(), // not timed
            |compiled_circuit| {         // timed
                let preprocessed_circuit: PreprocessedCircuit<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>> = 
                    preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(
                        compiled_circuit, 
                        INV_LOG_RATE, 
                        NUM_FRI_QUERIES, 
                        ORACLE_SKIPPING,
                        shout_d,
                        pcs_batching_strategy,
                        &encoding_scheme
                    ).unwrap();

                black_box(preprocessed_circuit);
            },
            BatchSize::LargeInput,
        )
    });

    // commit manually for next benchmark
    let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>> = 
        preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(
            compiled_circuit.clone(), 
            INV_LOG_RATE, 
            NUM_FRI_QUERIES, 
            ORACLE_SKIPPING,
            shout_d,
            pcs_batching_strategy,
            &encoding_scheme
        ).unwrap();

    group.bench_function("commit", |b| {
        b.iter_batched(
            || (witness_lifted.clone(), preprocessed_circuit.transcript.clone()), // not timed
            |(witness_lifted, mut transcript)| {                                  // timed
                let prover = 
                    SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::commit(
                        witness_lifted,
                        INV_LOG_RATE, 
                        &encoding_scheme,
                        &mut transcript,
                        NUM_FRI_QUERIES,
                        ORACLE_SKIPPING
                    );

                black_box(prover);
            },
            BatchSize::LargeInput,
        )
    });

    // commit witness manually for next benchmark
    let prover = 
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::commit(
            witness_lifted.clone(),
            INV_LOG_RATE, 
            &encoding_scheme,
            &mut preprocessed_circuit.transcript,
            NUM_FRI_QUERIES,
            ORACLE_SKIPPING
        );

    group.bench_function("prove", |b| {
        b.iter_batched(
            || (prover.clone(), preprocessed_circuit.clone()), // not timed
            |(prover, preprocessed_circuit)| {                 // timed
                let verifier_transcript = 
                SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
                    preprocessed_circuit,
                    &witness_lifted,
                    prover.basefold_witness,
                ).unwrap();

                black_box(verifier_transcript);
            },
            BatchSize::LargeInput,
        )
    });

    // prove manually for next benchmark
    let verifier_transcript = 
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
            preprocessed_circuit.clone(),
            &witness_lifted,
            prover.basefold_witness,
        ).unwrap();

    group.bench_function("verify", |b| {
        b.iter_batched(
            || (preprocessed_circuit.clone(), verifier_transcript.clone()), // not timed
            |(preprocessed_circuit, mut verifier_transcript)| {             // timed
                let result = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::verify(
                    preprocessed_circuit,
                    &mut verifier_transcript, 
                    NUM_FRI_QUERIES, 
                    ORACLE_SKIPPING,
                    &encoding_scheme,
                ).unwrap();

                black_box(result);
            },
            BatchSize::LargeInput,
        )
    });
    
    group.finish();
}

fn bench_snark_fri_binius_all(c: &mut Criterion) {
    for (num_gates, shout_d) in NUM_GATES_AND_SHOUT_DS {
        for pcs_batching_strategy in [PCSBatchingStrategy::BatchedOpen, PCSBatchingStrategy::MultiOpen] {
            bench_snark_fri_binius_n_gates(c, num_gates, shout_d, pcs_batching_strategy);
        }
    }
}

fn bench_snark_basefold_all(c: &mut Criterion) {
    for pcs_batching_strategy in [PCSBatchingStrategy::BatchedOpen, PCSBatchingStrategy::MultiOpen] {
        for (num_gates, shout_d) in NUM_GATES_AND_SHOUT_DS {
            bench_snark_basefold_n_gates(c, num_gates, shout_d, pcs_batching_strategy);
        }
    }
}

criterion_group!(benches, bench_snark_fri_binius_all, bench_snark_basefold_all);
criterion_main!(benches);