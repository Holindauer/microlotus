// use criterion::{
//     black_box, criterion_group, criterion_main, BatchSize, BenchmarkId, Criterion,
// };
// use microlotus::{
//     core::transcript::ProverTranscript,
//     field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
//     iopp::{
//         fri::{verify_fri_non_interactive, FRI, FRIProver},
//         batched_fri::{BatchedFRI, BatchedFRIProver, verify_batched_fri_non_interactive},
//         merkle_tree::MerkleTreeKeccak,
//         random_foldable_code::RandomFoldableCode,
//     },
// };
// use rand::{rngs::StdRng, SeedableRng};
// use std::time::Duration;

// type F = FermatTower<FermatPrimeField>;
// type MT = MerkleTreeKeccak;

// const RFC_SEED: u64 = 0;
// const INV_LOG_RATE: usize = 1;

// fn bench_batched_fri(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     const NUM_POLYNOMIALS: usize = 3;
//     let num_queries_list = [10, 20];

//     let mut group = c.benchmark_group("batched_fri");
//     group.sample_size(20);
//     group.measurement_time(Duration::from_secs(10));
//     group.warm_up_time(Duration::from_secs(2));

//     for &log_n in &[8, 10, 12] {
//         let n = 1 << log_n;
//         let polynomials: Vec<Vec<F>> = (0..NUM_POLYNOMIALS)
//             .map(|_| (0..n).map(|_| F::random(&mut rng)).collect())
//             .collect();
//         let encoding_scheme = RandomFoldableCode::<F>::new(log_n, INV_LOG_RATE, RFC_SEED);

//         for &num_queries in &num_queries_list {
//             let id = format!("log_n{}_polys{}_queries{}", log_n, NUM_POLYNOMIALS, num_queries);

//             group.bench_function(BenchmarkId::new("commit + prove", id.clone()), |b| {
//                 b.iter_batched(
//                     || {
//                         let mut batched_fri = BatchedFRI::<F, MT>::new(log_n, INV_LOG_RATE, None, &encoding_scheme);
//                         let mut transcript = ProverTranscript::<F>::new(0);
//                         batched_fri.commit(&polynomials, &mut transcript).unwrap();
                        
//                         for _ in 0..log_n {
//                             let challenge = transcript.sample_field_elm();
//                             batched_fri.fold(challenge, &mut transcript).unwrap();
//                         }
//                         batched_fri.finalize(&mut transcript).unwrap();
//                         (batched_fri, transcript)
//                     },
//                     |(mut batched_fri, mut transcript)| {
//                         black_box(batched_fri.prove_queries(num_queries, &mut transcript).unwrap());
//                     },
//                     BatchSize::SmallInput,
//                 )
//             });

//             group.bench_function(BenchmarkId::new("verify", id.clone()), |b| {
//                 b.iter_batched(
//                     || {
//                         let mut batched_fri = BatchedFRI::<F, MT>::new(log_n, INV_LOG_RATE, None, &encoding_scheme);
//                         let mut prover_transcript = ProverTranscript::<F>::new(0);
//                         batched_fri.commit(&polynomials, &mut prover_transcript).unwrap();
                        
//                         for _ in 0..log_n {
//                             let challenge = prover_transcript.sample_field_elm();
//                             batched_fri.fold(challenge, &mut prover_transcript).unwrap();
//                         }
//                         batched_fri.finalize(&mut prover_transcript).unwrap();
//                         batched_fri.prove_queries(num_queries, &mut prover_transcript).unwrap();
                        
//                         let batched_fri_clone = batched_fri.clone();
//                         let prover_transcript_clone = prover_transcript.clone();
//                         (batched_fri_clone, prover_transcript_clone)
//                     },
//                     |(batched_fri, prover_transcript)| {
//                         let mut verifier_transcript = prover_transcript.to_verifier();
//                         black_box(verify_batched_fri_non_interactive(
//                             &mut verifier_transcript,
//                             batched_fri.log_n,
//                             &batched_fri.folding_arities,
//                             batched_fri.encoding_scheme,
//                             NUM_POLYNOMIALS,
//                             num_queries,
//                         ));
//                     },
//                     BatchSize::SmallInput,
//                 )
//             });
//         }
//     }

//     group.finish();
// }

// fn bench_separate_fri_proofs(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     const NUM_POLYNOMIALS: usize = 3;
//     let num_queries_list = [10, 20];

//     let mut group = c.benchmark_group("separate_fri_proofs");
//     group.sample_size(20);
//     group.measurement_time(Duration::from_secs(10));
//     group.warm_up_time(Duration::from_secs(2));

//     for &log_n in &[8, 10, 12] {
//         let n = 1 << log_n;
//         let polynomials: Vec<Vec<F>> = (0..NUM_POLYNOMIALS)
//             .map(|_| (0..n).map(|_| F::random(&mut rng)).collect())
//             .collect();
//         let encoding_scheme = RandomFoldableCode::<F>::new(log_n, INV_LOG_RATE, RFC_SEED);

//         for &num_queries in &num_queries_list {
//             let id = format!("log_n{}_polys{}_queries{}", log_n, NUM_POLYNOMIALS, num_queries);

//             group.bench_function(BenchmarkId::new("commit + prove", id.clone()), |b| {
//                 b.iter_batched(
//                     || {
//                         let mut fri_instances: Vec<(FRI<F, MT>, ProverTranscript<F>)> = Vec::new();
//                         for polynomial in &polynomials {
//                             let mut fri = FRI::<F, MT>::new(log_n, INV_LOG_RATE, None, &encoding_scheme);
//                             let mut transcript = ProverTranscript::<F>::new(0);
//                             fri.commit(polynomial, &mut transcript).unwrap();
                            
//                             for _ in 0..log_n {
//                                 let challenge = transcript.sample_field_elm();
//                                 fri.fold(challenge, &mut transcript).unwrap();
//                             }
//                             fri.finalize(&mut transcript).unwrap();
//                             fri_instances.push((fri, transcript));
//                         }
//                         fri_instances
//                     },
//                     |mut fri_instances| {
//                         for (fri, transcript) in &mut fri_instances {
//                             black_box(fri.prove_queries(num_queries, transcript).unwrap());
//                         }
//                     },
//                     BatchSize::SmallInput,
//                 )
//             });

//             group.bench_function(BenchmarkId::new("verify", id.clone()), |b| {
//                 b.iter_batched(
//                     || {
//                         let mut fri_instances: Vec<(FRI<F, MT>, ProverTranscript<F>)> = Vec::new();
//                         for polynomial in &polynomials {
//                             let mut fri = FRI::<F, MT>::new(log_n, INV_LOG_RATE, None, &encoding_scheme);
//                             let mut prover_transcript = ProverTranscript::<F>::new(0);
//                             fri.commit(polynomial, &mut prover_transcript).unwrap();
                            
//                             for _ in 0..log_n {
//                                 let challenge = prover_transcript.sample_field_elm();
//                                 fri.fold(challenge, &mut prover_transcript).unwrap();
//                             }
//                             fri.finalize(&mut prover_transcript).unwrap();
//                             fri.prove_queries(num_queries, &mut prover_transcript).unwrap();
                            
//                             let fri_clone = fri.clone();
//                             let prover_transcript_clone = prover_transcript.clone();
//                             fri_instances.push((fri_clone, prover_transcript_clone));
//                         }
//                         fri_instances
//                     },
//                     |fri_instances| {
//                         for (fri, prover_transcript) in fri_instances {
//                             let mut verifier_transcript = prover_transcript.to_verifier();
//                             black_box(verify_fri_non_interactive(&mut verifier_transcript, &fri, num_queries));
//                         }
//                     },
//                     BatchSize::SmallInput,
//                 )
//             });
//         }
//     }

//     group.finish();
// }

// fn fri_bench(c: &mut Criterion) {
//     bench_batched_fri(c);
//     bench_separate_fri_proofs(c);
// }

// criterion_group!(benches, fri_bench);
// criterion_main!(benches);
