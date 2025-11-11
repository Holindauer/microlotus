use criterion::{
    black_box, criterion_group, criterion_main, BatchSize, BenchmarkId, Criterion, Throughput,
};
use microlotus::{
    core::transcript::ProverTranscript,
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
    iopp::{
        fri::{manual_encoded_fri_eval, verify_fri_non_interactive, verify_fri_queries, FRI, FRIProver},
        merkle_tree::{KeccakDigest, MerkleTreeKeccak},
        random_foldable_code::RandomFoldableCode,
    },
};
use rand::{rngs::StdRng, SeedableRng};
use std::mem::size_of;
use std::time::Duration;

type F = FermatTower<FermatPrimeField>;
type MT = MerkleTreeKeccak;

const RFC_SEED: u64 = 0;
const INV_LOG_RATE: usize = 1;

fn bench_fri_commit(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);

    let mut group = c.benchmark_group("fri_commit");
    group.sample_size(50);
    group.measurement_time(Duration::from_secs(5));
    group.warm_up_time(Duration::from_secs(1));

    for &log_n in &[8, 10, 12, 14] {
        let n = 1 << log_n;
        let polynomial: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
        let enc = RandomFoldableCode::<F>::new(log_n, INV_LOG_RATE, RFC_SEED);

        group.throughput(Throughput::Bytes((n * size_of::<F>()) as u64));
        group.bench_function(BenchmarkId::from_parameter(log_n), |b| {
            b.iter_batched(
                || {
                    let fri = FRI::<F, MT>::new(log_n, INV_LOG_RATE, None, &enc);
                    let tr = ProverTranscript::<F>::new(0);
                    (fri, tr)
                },
                |(mut fri, mut tr)| {
                    black_box(fri.commit(&polynomial, &mut tr).unwrap());
                },
                BatchSize::SmallInput,
            )
        });
    }

    group.finish();
}

fn bench_fri_fold(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);

    let mut group = c.benchmark_group("fri_fold");
    group.sample_size(50);
    group.measurement_time(Duration::from_secs(5));
    group.warm_up_time(Duration::from_secs(1));

    for &log_n in &[8, 10, 12] {
        let n = 1 << log_n;
        let polynomial: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
        let enc = RandomFoldableCode::<F>::new(log_n, INV_LOG_RATE, RFC_SEED);
        let challenge = F::random(&mut rng);

        group.throughput(Throughput::Bytes((n * size_of::<F>()) as u64));
        group.bench_function(BenchmarkId::from_parameter(log_n), |b| {
            b.iter_batched(
                || {
                    let mut fri = FRI::<F, MT>::new(log_n, INV_LOG_RATE, None, &enc);
                    let mut tr = ProverTranscript::<F>::new(0);
                    fri.commit(&polynomial, &mut tr).unwrap();
                    (fri, tr)
                },
                |(mut fri, mut tr)| {
                    black_box(fri.fold(challenge, &mut tr).unwrap());
                },
                BatchSize::SmallInput,
            )
        });
    }

    group.finish();
}

fn bench_fri_finalize(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);

    let mut group = c.benchmark_group("fri_finalize");
    group.sample_size(50);
    group.measurement_time(Duration::from_secs(5));
    group.warm_up_time(Duration::from_secs(1));

    for &log_n in &[8, 10, 12] {
        let n = 1 << log_n;
        let polynomial: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
        let enc = RandomFoldableCode::<F>::new(log_n, INV_LOG_RATE, RFC_SEED);

        group.throughput(Throughput::Bytes((n * size_of::<F>()) as u64));
        group.bench_function(BenchmarkId::from_parameter(log_n), |b| {
            b.iter_batched(
                || {
                    let mut fri = FRI::<F, MT>::new(log_n, INV_LOG_RATE, None, &enc);
                    let mut tr = ProverTranscript::<F>::new(0);
                    fri.commit(&polynomial, &mut tr).unwrap();
                    for _ in 0..log_n {
                        let ch = tr.sample_field_elm();
                        fri.fold(ch, &mut tr).unwrap();
                    }
                    (fri, tr)
                },
                |(mut fri, mut tr)| {
                    black_box(fri.finalize(&mut tr).unwrap());
                },
                BatchSize::SmallInput,
            )
        });
    }

    group.finish();
}

fn bench_fri_prove_queries(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    let num_queries_list = [10, 20, 50];

    let mut group = c.benchmark_group("fri_prove_queries");
    group.sample_size(50);
    group.measurement_time(Duration::from_secs(5));
    group.warm_up_time(Duration::from_secs(1));

    for &log_n in &[8, 10, 12] {
        let n = 1 << log_n;
        let polynomial: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
        let enc = RandomFoldableCode::<F>::new(log_n, INV_LOG_RATE, RFC_SEED);

        // Heuristic throughput: size of committed codeword
        group.throughput(Throughput::Bytes((n * size_of::<F>()) as u64));

        for &q in &num_queries_list {
            let id = format!("log_n{}_queries{}", log_n, q);
            group.bench_function(BenchmarkId::new("prove_queries", id), |b| {
                b.iter_batched(
                    || {
                        let mut fri = FRI::<F, MT>::new(log_n, INV_LOG_RATE, None, &enc);
                        let mut tr = ProverTranscript::<F>::new(0);
                        fri.commit(&polynomial, &mut tr).unwrap();
                        for _ in 0..log_n {
                            let ch = tr.sample_field_elm();
                            fri.fold(ch, &mut tr).unwrap();
                        }
                        fri.finalize(&mut tr).unwrap();
                        (fri, tr)
                    },
                    |(mut fri, mut tr)| {
                        black_box(fri.prove_queries(q, &mut tr).unwrap());
                    },
                    BatchSize::SmallInput,
                )
            });
        }
    }

    group.finish();
}

fn bench_verify_fri_queries(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    let num_queries_list = [10, 20, 50];

    let mut group = c.benchmark_group("verify_fri_queries");
    group.sample_size(50);
    group.measurement_time(Duration::from_secs(5));
    group.warm_up_time(Duration::from_secs(1));

    for &log_n in &[8, 10, 12] {
        let n = 1 << log_n;
        let polynomial: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
        let enc = RandomFoldableCode::<F>::new(log_n, INV_LOG_RATE, RFC_SEED);
        
        // Build a single full proof to rehydrate verifier state for each iter
        let mut fri = FRI::<F, MT>::new(log_n, INV_LOG_RATE, None, &enc);
        let mut prover_tr = ProverTranscript::<F>::new(0);
        fri.commit(&polynomial, &mut prover_tr).unwrap();

        let mut fold_challenges = Vec::with_capacity(log_n);
        for _ in 0..log_n {
            let ch = prover_tr.sample_field_elm();
            fold_challenges.push(ch);
            fri.fold(ch, &mut prover_tr).unwrap();
        }
        fri.finalize(&mut prover_tr).unwrap();

        for &q in &num_queries_list {
            let mut prover_tr_q = prover_tr.clone();

            fri.prove_queries(q, &mut prover_tr_q).unwrap();

            // Extract digests to feed verifier API
            let mut vt = prover_tr_q.clone().to_verifier();
            let initial_commit = KeccakDigest(vt.read_bytes().try_into().unwrap());
            let mut commitment_digests = vec![initial_commit];
            // Number of commit rounds is equal to number of folding_arities (one commit per arity)
            for &arity in &fri.folding_arities {
                for _ in 0..arity {
                    vt.sample_field_elm();
                }
                commitment_digests.push(KeccakDigest(vt.read_bytes().try_into().unwrap()));
            }
            vt.read_field_elm(); // final oracle

            let id = format!("log_n{}_queries{}", log_n, q);
            group.bench_function(BenchmarkId::new("verify_queries", id), |b| {
                b.iter(|| {
                    let mut transcript = prover_tr_q.clone().to_verifier();

                    // Skip to queries portion deterministically
                    transcript.read_bytes(); // initial commit
                    for &arity in &fri.folding_arities {
                        for _ in 0..arity {
                            transcript.sample_field_elm();
                        }
                        transcript.read_bytes(); // commitment
                    }
                    transcript.read_field_elm(); // final oracle

                    black_box(verify_fri_queries(
                        &mut transcript,
                        &commitment_digests,
                        &fold_challenges,
                        q,
                        log_n,
                        &fri.folding_arities,
                        &enc,
                    ));
                })
            });
        }
    }

    group.finish();
}

fn bench_verify_fri_non_interactive(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    let num_queries_list = [10, 20, 50];

    let mut group = c.benchmark_group("verify_fri_non_interactive");
    group.sample_size(50);
    group.measurement_time(Duration::from_secs(5));
    group.warm_up_time(Duration::from_secs(1));

    for &log_n in &[8, 10, 12] {
        let n = 1 << log_n;
        let polynomial: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
        let enc = RandomFoldableCode::<F>::new(log_n, INV_LOG_RATE, RFC_SEED);

        for &q in &num_queries_list {
            // Build a full transcript once; verifier will be rebuilt per iter
            let mut fri = FRI::<F, MT>::new(log_n, INV_LOG_RATE, None, &enc);
            let mut prover_tr = ProverTranscript::<F>::new(0);
            fri.commit(&polynomial, &mut prover_tr).unwrap();
            for _ in 0..log_n {
                let ch = prover_tr.sample_field_elm();
                fri.fold(ch, &mut prover_tr).unwrap();
            }
            fri.finalize(&mut prover_tr).unwrap();
            fri.prove_queries(q, &mut prover_tr).unwrap();

            let fri_clone = fri.clone();
            let prover_tr_clone = prover_tr.clone();

            let id = format!("log_n{}_queries{}", log_n, q);
            group.bench_function(BenchmarkId::new("verify_non_interactive", id), |b| {
                b.iter(|| {
                    let mut vt = prover_tr_clone.clone().to_verifier();
                    black_box(verify_fri_non_interactive(&mut vt, &fri_clone, q));
                })
            });
        }
    }

    group.finish();
}

fn bench_manual_encoded_fri_eval(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);

    let mut group = c.benchmark_group("manual_encoded_fri_eval");
    group.sample_size(50);
    group.measurement_time(Duration::from_secs(5));
    group.warm_up_time(Duration::from_secs(1));

    for &log_n in &[8, 10, 12, 14] {
        let n = 1 << log_n;
        let mle: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
        let challenges: Vec<F> = (0..log_n).map(|_| F::random(&mut rng)).collect();

        group.throughput(Throughput::Bytes((n * size_of::<F>()) as u64));
        group.bench_function(BenchmarkId::from_parameter(log_n), |b| {
            b.iter(|| {
                black_box(manual_encoded_fri_eval(
                    &mle,
                    &challenges,
                    log_n,
                    INV_LOG_RATE,
                    RFC_SEED,
                ))
            })
        });
    }

    group.finish();
}

fn bench_fri_composable(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    let num_queries_list = [10];

    let mut group = c.benchmark_group("fri_composable");
    group.sample_size(20);
    group.measurement_time(Duration::from_secs(10));
    group.warm_up_time(Duration::from_secs(2));

    for &log_n in &[8, 10, 12] {
        let n = 1 << log_n;
        let polynomial: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
        let enc = RandomFoldableCode::<F>::new(log_n, INV_LOG_RATE, RFC_SEED);

        for &q in &num_queries_list {
            let id = format!("log_n{}_queries{}", log_n, q);

            group.bench_function(BenchmarkId::new("prove", id.clone()), |b| {
                b.iter_batched(
                    || {
                        let mut fri = FRI::<F, MT>::new(log_n, INV_LOG_RATE, None, &enc);
                        let mut tr = ProverTranscript::<F>::new(0);
                        fri.commit(&polynomial, &mut tr).unwrap();
                        
                        for _ in 0..log_n {
                            let ch = tr.sample_field_elm();
                            fri.fold(ch, &mut tr).unwrap();
                        }
                        fri.finalize(&mut tr).unwrap();
                        (fri, tr)
                    },
                    |(mut fri, mut tr)| {
                        black_box(fri.prove_queries(q, &mut tr).unwrap());
                    },
                    BatchSize::SmallInput,
                )
            });

            group.bench_function(BenchmarkId::new("verify", id.clone()), |b| {
                b.iter_batched(
                    || {
                        let mut fri = FRI::<F, MT>::new(log_n, INV_LOG_RATE, None, &enc);
                        let mut prover_tr = ProverTranscript::<F>::new(0);
                        fri.commit(&polynomial, &mut prover_tr).unwrap();
                        
                        let mut fold_challenges = Vec::new();
                        for _ in 0..log_n {
                            let ch = prover_tr.sample_field_elm();
                            fold_challenges.push(ch);
                            fri.fold(ch, &mut prover_tr).unwrap();
                        }
                        fri.finalize(&mut prover_tr).unwrap();
                        fri.prove_queries(q, &mut prover_tr).unwrap();
                        
                        let fri_clone = fri.clone();
                        let prover_tr_clone = prover_tr.clone();
                        (fri_clone, prover_tr_clone, fold_challenges)
                    },
                    |(fri, prover_tr, _fold_challenges)| {
                        let mut vt = prover_tr.to_verifier();
                        black_box(verify_fri_non_interactive(&mut vt, &fri, q));
                    },
                    BatchSize::SmallInput,
                )
            });
        }
    }

    group.finish();
}

fn fri_bench(c: &mut Criterion) {
    // bench_fri_commit(c);
    // bench_fri_fold(c);
    // bench_fri_finalize(c);
    // bench_fri_prove_queries(c);
    // bench_verify_fri_queries(c);
    // bench_verify_fri_non_interactive(c);
    // bench_manual_encoded_fri_eval(c);
    bench_fri_composable(c);
}

criterion_group!(benches, fri_bench);
criterion_main!(benches);
