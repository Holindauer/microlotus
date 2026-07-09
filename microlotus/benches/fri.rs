use criterion::{BatchSize, BenchmarkId, Criterion, black_box, criterion_group, criterion_main};
use microlotus::{
    core::transcript::ProverTranscript,
    field::{fermat::Fp257, field::Field, tower::TrinomialTower16},
    iopp::{
        batched_fri::{BatchedFRI, BatchedFRIProver, verify_batched_fri_non_interactive},
        fri::{DEFAULT_ORACLE_SKIP, FRI, FRIProver, verify_fri_non_interactive},
        merkle_tree::MerkleTreeKeccak,
        rfc_prebuilt_table::RandomFoldableCode,
    },
};
use rand::{SeedableRng, rngs::StdRng};
use std::time::Duration;

type F = TrinomialTower16<Fp257>;
type MT = MerkleTreeKeccak;

const INV_LOG_RATE: usize = 1;
const NUM_QUERIES: usize = 20;
const NUM_POLYNOMIALS: usize = 3;

fn prove_fri(log_n: usize, polynomial: &[F], encoding_scheme: &RandomFoldableCode<F>) {
    let mut fri = FRI::<F, MT>::new(log_n, INV_LOG_RATE, DEFAULT_ORACLE_SKIP);
    let mut transcript = ProverTranscript::<F>::new();
    fri.commit(polynomial, encoding_scheme, &mut transcript)
        .unwrap();
    for &a_i in &fri.oracle_skipping_arities.clone() {
        for _ in 0..a_i {
            let challenge = transcript.sample_field_elm();
            fri.fold(challenge, encoding_scheme, &mut transcript)
                .unwrap();
        }
    }
    fri.finalize(&mut transcript).unwrap();
    fri.prove_queries(NUM_QUERIES, encoding_scheme, &mut transcript)
        .unwrap();
}

fn prove_batched_fri(
    log_n: usize,
    polynomials: &[Vec<F>],
    encoding_scheme: &RandomFoldableCode<F>,
) -> (BatchedFRI<F, MT>, ProverTranscript<F>) {
    let mut batched = BatchedFRI::<F, MT>::new(log_n, INV_LOG_RATE, DEFAULT_ORACLE_SKIP);
    let mut transcript = ProverTranscript::<F>::new();
    batched
        .commit(&polynomials.to_vec(), encoding_scheme, &mut transcript)
        .unwrap();
    for &a_i in &batched.fri.oracle_skipping_arities.clone() {
        for _ in 0..a_i {
            let challenge = transcript.sample_field_elm();
            batched
                .fold(challenge, encoding_scheme, &mut transcript)
                .unwrap();
        }
    }
    batched.finalize(&mut transcript).unwrap();
    batched
        .prove_queries(NUM_QUERIES, encoding_scheme, &mut transcript)
        .unwrap();
    (batched, transcript)
}

fn fri_bench(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    let mut group = c.benchmark_group("fri");
    group.sample_size(20);
    group.measurement_time(Duration::from_secs(8));

    for &log_n in &[8, 12] {
        let n = 1 << log_n;
        let polynomials: Vec<Vec<F>> = (0..NUM_POLYNOMIALS)
            .map(|_| (0..n).map(|_| F::random(&mut rng)).collect())
            .collect();
        let encoding_scheme = RandomFoldableCode::<F>::new(log_n, INV_LOG_RATE, &mut rng);

        group.bench_function(BenchmarkId::new("batched_prove", log_n), |b| {
            b.iter(|| black_box(prove_batched_fri(log_n, &polynomials, &encoding_scheme)))
        });

        group.bench_function(BenchmarkId::new("batched_verify", log_n), |b| {
            b.iter_batched(
                || prove_batched_fri(log_n, &polynomials, &encoding_scheme),
                |(batched, transcript)| {
                    let mut verifier = transcript.to_verifier();
                    black_box(verify_batched_fri_non_interactive(
                        &mut verifier,
                        batched.log_n,
                        INV_LOG_RATE,
                        &batched.fri.oracle_skipping_arities,
                        &encoding_scheme,
                        NUM_POLYNOMIALS,
                        NUM_QUERIES,
                    ));
                },
                BatchSize::SmallInput,
            )
        });

        group.bench_function(BenchmarkId::new("separate_prove", log_n), |b| {
            b.iter(|| {
                for polynomial in &polynomials {
                    black_box(prove_fri(log_n, polynomial, &encoding_scheme));
                }
            })
        });

        group.bench_function(BenchmarkId::new("separate_verify", log_n), |b| {
            b.iter_batched(
                || {
                    polynomials
                        .iter()
                        .map(|polynomial| {
                            let mut fri =
                                FRI::<F, MT>::new(log_n, INV_LOG_RATE, DEFAULT_ORACLE_SKIP);
                            let mut transcript = ProverTranscript::<F>::new();
                            fri.commit(polynomial, &encoding_scheme, &mut transcript)
                                .unwrap();
                            for &a_i in &fri.oracle_skipping_arities.clone() {
                                for _ in 0..a_i {
                                    let challenge = transcript.sample_field_elm();
                                    fri.fold(challenge, &encoding_scheme, &mut transcript)
                                        .unwrap();
                                }
                            }
                            fri.finalize(&mut transcript).unwrap();
                            fri.prove_queries(NUM_QUERIES, &encoding_scheme, &mut transcript)
                                .unwrap();
                            (fri, transcript)
                        })
                        .collect::<Vec<_>>()
                },
                |instances| {
                    for (fri, transcript) in instances {
                        let mut verifier = transcript.to_verifier();
                        black_box(verify_fri_non_interactive(
                            &mut verifier,
                            &fri,
                            &encoding_scheme,
                            NUM_QUERIES,
                        ));
                    }
                },
                BatchSize::SmallInput,
            )
        });
    }

    group.finish();
}

criterion_group!(benches, fri_bench);
criterion_main!(benches);
