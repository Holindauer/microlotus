// use criterion::{criterion_group, criterion_main, Criterion};
// use microlotus::{
//     field::{fermat::FermatPrimeField, fermat_tower::FermatTower, extension_field::ExtensionField},
//     iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak},
//     snark::preprocessor::{preprocess_circuit_basefold, preprocess_circuit_ring_switched_basefold},
//     compiler::circuit::{Circuit, example_circuit_log_k_4, example_circuit_log_k_valid, circuit_satisfiability_check_slow, circuit_satisfiability_check_fast},
//     pcs::{basefold::Basefold, ring_switched_basefold::RingSwitchedBasefold},
// };

// type F = FermatPrimeField;
// type K = FermatTower<FermatPrimeField>;
// type MT = MerkleTreeKeccak;

// const INV_LOG_RATE: usize = 1;
// const NUM_FRI_QUERIES: usize = 10;
// const RFC_SEED: u64 = 0;

// fn bench_preprocess_basefold(c: &mut Criterion, circuit: Circuit<F, K>, name: &str, d: usize) {

//     let addr_poly_log_size = (circuit.A.len().ilog2() as usize) + circuit.A[0].len().ilog2() as usize;
    
//     let encoding_scheme = RandomFoldableCode::<K>::new(addr_poly_log_size, INV_LOG_RATE, RFC_SEED);
    
//     c.bench_function(&format!("preprocess_basefold_{}_d{}", name, d), |b| {
//         b.iter(|| {
//             preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(
//                 circuit.clone(),
//                 INV_LOG_RATE,
//                 NUM_FRI_QUERIES,
//                 None,
//                 d,
//                 &encoding_scheme,
//             ).unwrap()
//         })
//     });
// }

// fn bench_preprocess_ring_switched_basefold(c: &mut Criterion, circuit: Circuit<F, K>, name: &str, d: usize) {
//     let addr_flattened_len = circuit.A.len() * circuit.A[0].len();
//     let addr_packed_len = addr_flattened_len / (1 << K::LOG_DEGREE);
//     let addr_packed_log_n = addr_packed_len.ilog2() as usize;
    
//     let encoding_scheme = RandomFoldableCode::<K>::new(addr_packed_log_n, INV_LOG_RATE, RFC_SEED);

//     c.bench_function(&format!("preprocess_ring_switched_basefold_{}_d{}", name, d), |b| {
//         b.iter(|| {
//             preprocess_circuit_ring_switched_basefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>(
//                 circuit.clone(),
//                 INV_LOG_RATE,
//                 NUM_FRI_QUERIES,
//                 None,
//                 d,
//                 &encoding_scheme
//             ).unwrap()
//         })
//     });
// }

// fn bench_circuit_satisfiability_check_slow(c: &mut Criterion, circuit: Circuit<F, K>, name: &str) {
//     c.bench_function(&format!("circuit_satisfiability_check_slow_{}", name), |b| {
//         b.iter(|| {
//             circuit_satisfiability_check_slow(&circuit)
//         })
//     });
// }

// fn bench_circuit_satisfiability_check_fast(c: &mut Criterion, circuit: Circuit<F, K>, name: &str) {
//     c.bench_function(&format!("circuit_satisfiability_check_fast_{}", name), |b| {
//         b.iter(|| {
//             circuit_satisfiability_check_fast(&circuit)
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

// fn preprocessor_bench(c: &mut Criterion) {
//     let circuit_log_k_4 = example_circuit_log_k_4::<F, K>();
//     let circuit_log_k_8 = example_circuit_log_k_valid::<F, K>(8);
    
//     let log_k_4 = circuit_log_k_4.A[0].len().ilog2() as usize;
//     let log_k_8 = circuit_log_k_8.A[0].len().ilog2() as usize;
    
//     let valid_d_values_for_log_k_4 = get_valid_d_values(log_k_4);
//     let valid_d_values_for_log_k_8 = get_valid_d_values(log_k_8);

//     for &d in &valid_d_values_for_log_k_4 {
//         bench_preprocess_basefold(c, circuit_log_k_4.clone(), "log_k_4", d);
//     }
//     for &d in &valid_d_values_for_log_k_8 {
//         bench_preprocess_basefold(c, circuit_log_k_8.clone(), "log_k_8", d);
//     }
//     for &d in &valid_d_values_for_log_k_4 {
//         bench_preprocess_ring_switched_basefold(c, circuit_log_k_4.clone(), "log_k_4", d);
//     }
//     for &d in &valid_d_values_for_log_k_8 {
//         bench_preprocess_ring_switched_basefold(c, circuit_log_k_8.clone(), "log_k_8", d);
//     }

//     bench_circuit_satisfiability_check_slow(c, circuit_log_k_4.clone(), "log_k_4");
//     bench_circuit_satisfiability_check_fast(c, circuit_log_k_4.clone(), "log_k_4");
//     bench_circuit_satisfiability_check_slow(c, circuit_log_k_8.clone(), "log_k_8");
//     bench_circuit_satisfiability_check_fast(c, circuit_log_k_8.clone(), "log_k_8");
// }

// criterion_group!(benches, preprocessor_bench);
// criterion_main!(benches);

