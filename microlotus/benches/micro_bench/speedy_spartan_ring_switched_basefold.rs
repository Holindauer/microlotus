// use criterion::{criterion_group, criterion_main, Criterion};
// use microlotus::{
//     field::{fermat::FermatPrimeField, fermat_tower::FermatTower, extension_field::ExtensionField},
//     iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak},
//     snark::{
//         preprocessor::preprocess_circuit_ring_switched_basefold,
//         speedy_spartan::SpeedySpartanProver,
//         speedy_spartan_ring_switched_basefold::SpeedySpartanRingSwitchedBasefold,
//     },
//     compiler::circuit::{Circuit, example_circuit_log_k_4, example_circuit_log_k_valid},
//     pcs::{ring_switched_basefold::RingSwitchedBasefold, ring_switching::{lift_unpacked_mle_coeffs, pack_mle}},
// };

// type F = FermatPrimeField;
// type K = FermatTower<FermatPrimeField>;
// type MT = MerkleTreeKeccak;

// const INV_LOG_RATE: usize = 1;
// const NUM_FRI_QUERIES: usize = 10;
// const RFC_SEED: u64 = 0;

// fn bench_speedy_spartan_ring_switched_basefold_commit(c: &mut Criterion, circuit: Circuit<F, K>, name: &str, d: usize) {
//     let addr_flattened_len = circuit.A.len() * circuit.A[0].len();
//     let addr_packed_len = addr_flattened_len / (1 << K::LOG_DEGREE);
//     let addr_packed_log_n = addr_packed_len.ilog2() as usize;
//     let encoding_scheme = RandomFoldableCode::<K>::new(addr_packed_log_n, INV_LOG_RATE, RFC_SEED);
    
//     let preprocessed_circuit = preprocess_circuit_ring_switched_basefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>(
//         circuit.clone(),
//         INV_LOG_RATE,
//         NUM_FRI_QUERIES,
//         None,
//         d,
//         &encoding_scheme
//     ).unwrap();
    
//     let witness_packed = pack_mle(&circuit.z);
    
//     c.bench_function(&format!("speedy_spartan_ring_switched_basefold_commit_{}_d{}", name, d), |b| {
//         b.iter(|| {
//             let mut transcript = preprocessed_circuit.transcript.clone();
//             SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::commit(
//                 witness_packed.clone(),
//                 INV_LOG_RATE,
//                 &encoding_scheme,
//                 &mut transcript,
//                 NUM_FRI_QUERIES,
//                 None
//             )
//         })
//     });
// }

// fn bench_speedy_spartan_ring_switched_basefold_prove(c: &mut Criterion, circuit: Circuit<F, K>, name: &str, d: usize) {
//     let addr_flattened_len = circuit.A.len() * circuit.A[0].len();
//     let addr_packed_len = addr_flattened_len / (1 << K::LOG_DEGREE);
//     let addr_packed_log_n = addr_packed_len.ilog2() as usize;
//     let encoding_scheme = RandomFoldableCode::<K>::new(addr_packed_log_n, INV_LOG_RATE, RFC_SEED);
//     let preprocessed_circuit = preprocess_circuit_ring_switched_basefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>(
//         circuit.clone(),
//         INV_LOG_RATE,
//         NUM_FRI_QUERIES,
//         None,
//         d,
//         &encoding_scheme
//     ).unwrap();
    
//     let witness_lifted = lift_unpacked_mle_coeffs(&circuit.z);
//     let witness_packed = pack_mle(&circuit.z);
//     let prover = SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::commit(
//         witness_packed,
//         INV_LOG_RATE,
//         &encoding_scheme,
//         &mut preprocessed_circuit.transcript.clone(),
//         NUM_FRI_QUERIES,
//         None
//     );
    
//     c.bench_function(&format!("speedy_spartan_ring_switched_basefold_prove_{}_d{}", name, d), |b| {
//         b.iter(|| {
//             SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::prove(
//                 preprocessed_circuit.clone(),
//                 &witness_lifted,
//                 prover.rs_basefold_witness.clone(),
//             ).unwrap()
//         })
//     });
// }

// fn bench_speedy_spartan_ring_switched_basefold_verify(c: &mut Criterion, circuit: Circuit<F, K>, name: &str, d: usize) {
//     let addr_flattened_len = circuit.A.len() * circuit.A[0].len();
//     let addr_packed_len = addr_flattened_len / (1 << K::LOG_DEGREE);
//     let addr_packed_log_n = addr_packed_len.ilog2() as usize;
//     let encoding_scheme = RandomFoldableCode::<K>::new(addr_packed_log_n, INV_LOG_RATE, RFC_SEED);

//     let witness_lifted = lift_unpacked_mle_coeffs(&circuit.z);
//     let witness_packed = pack_mle(&circuit.z);
    
//     c.bench_function(&format!("speedy_spartan_ring_switched_basefold_verify_{}_d{}", name, d), |b| {
//         b.iter(|| {
//             // Generate proof and verify in each iteration to avoid cloning issues
//             let mut preprocessed_circuit = preprocess_circuit_ring_switched_basefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>(
//                 circuit.clone(),
//                 INV_LOG_RATE,
//                 NUM_FRI_QUERIES,
//                 None,
//                 d,
//                 &encoding_scheme
//             ).unwrap();
            
//             let prover = SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::commit(
//                 witness_packed.clone(),
//                 INV_LOG_RATE,
//                 &encoding_scheme,
//                 &mut preprocessed_circuit.transcript,
//                 NUM_FRI_QUERIES,
//                 None
//             );
            
//             let mut verifier_transcript = SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::prove(
//                 preprocessed_circuit.clone(),
//                 &witness_lifted,
//                 prover.rs_basefold_witness,
//             ).unwrap();
            
//             SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::verify(
//                 preprocessed_circuit,
//                 &mut verifier_transcript,
//                 NUM_FRI_QUERIES,
//                 None,
//                 None,
//                 &encoding_scheme,
//             ).unwrap()
//         })
//     });
// }

// fn get_valid_d_values(log_k: usize) -> Vec<usize> {
//     let mut divisors = Vec::new();
//     for d in 1..=log_k {
//         if log_k % d == 0 { divisors.push(d); }
//     }
//     divisors
// }

// fn speedy_spartan_ring_switched_basefold_bench(c: &mut Criterion) {
//     let circuit_log_k_4 = example_circuit_log_k_4::<F, K>();
//     let circuit_log_k_8 = example_circuit_log_k_valid::<F, K>(8);
//     let circuit_log_k_10 = example_circuit_log_k_valid::<F, K>(10);
    
//     let log_k_4 = circuit_log_k_4.A[0].len().ilog2() as usize;
//     let log_k_8 = circuit_log_k_8.A[0].len().ilog2() as usize;
//     let log_k_10 = circuit_log_k_10.A[0].len().ilog2() as usize;

//     let valid_d_values_for_log_k_4 = get_valid_d_values(log_k_4);
//     let valid_d_values_for_log_k_8 = get_valid_d_values(log_k_8);
//     let valid_d_values_for_log_k_10 = get_valid_d_values(log_k_10);

//     for &d in &valid_d_values_for_log_k_4 {
//         bench_speedy_spartan_ring_switched_basefold_commit(c, circuit_log_k_4.clone(), "log_k_4", d);
//         bench_speedy_spartan_ring_switched_basefold_prove(c, circuit_log_k_4.clone(), "log_k_4", d);
//         bench_speedy_spartan_ring_switched_basefold_verify(c, circuit_log_k_4.clone(), "log_k_4", d);
//     }
//     for &d in &valid_d_values_for_log_k_8 {
//         bench_speedy_spartan_ring_switched_basefold_commit(c, circuit_log_k_8.clone(), "log_k_8", d);
//         bench_speedy_spartan_ring_switched_basefold_prove(c, circuit_log_k_8.clone(), "log_k_8", d);
//         bench_speedy_spartan_ring_switched_basefold_verify(c, circuit_log_k_8.clone(), "log_k_8", d);
//     }
//     for &d in &valid_d_values_for_log_k_10 {
//         bench_speedy_spartan_ring_switched_basefold_commit(c, circuit_log_k_10.clone(), "log_k_10", d);
//         bench_speedy_spartan_ring_switched_basefold_prove(c, circuit_log_k_10.clone(), "log_k_10", d);
//         bench_speedy_spartan_ring_switched_basefold_verify(c, circuit_log_k_10.clone(), "log_k_10", d);
//     }
// }

// criterion_group!(benches, speedy_spartan_ring_switched_basefold_bench);
// criterion_main!(benches);

