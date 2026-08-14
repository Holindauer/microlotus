use criterion::{BatchSize, BenchmarkId, Criterion, black_box, criterion_group, criterion_main};
use microlotus::{
    core::transcript::ProofTranscript,
    field::{fermat::Fp257, field::Field, tower::TrinomialTower16},
    iopp::{
        batched_fri::{
            BatchedFRI, BatchedFRIProver, powers_from_challenge, verify_batched_fri,
        },
        fri::{
            DEFAULT_ORACLE_SKIP, FRIProveTrait, FRIProver, verify_fri,
        },
        merkle_tree::MerkleTreeKeccak,
        random_foldable_codes::RandomFoldableCode,
    },
};
use rand::{SeedableRng, rngs::StdRng};
use std::time::Duration;

type F = TrinomialTower16<Fp257>;
type MT = MerkleTreeKeccak;

const INV_LOG_RATE: usize = 1;
const NUM_QUERIES: usize = 20;
const NUM_POLYNOMIALS: usize = 3;

fn prove_fri(
    log_n: usize,
    polynomial: &[F],
    encoding_scheme: &RandomFoldableCode<F>,
) -> (
    microlotus::iopp::fri::FRIProof<F, MT>,
    Vec<usize>,
) {
    let mut fri = FRIProver::<F, MT>::new(log_n, INV_LOG_RATE, DEFAULT_ORACLE_SKIP);
    let mut transcript = ProofTranscript::<F>::new();
    fri.commit(polynomial, encoding_scheme, &mut transcript)
        .unwrap();
    let oracle_skipping_arities = fri.oracle_skipping_arities.clone();
    for &a_i in &oracle_skipping_arities {
        for _ in 0..a_i {
            let challenge = transcript.squeeze_field_elm();
            fri.fold(challenge, encoding_scheme, &mut transcript)
                .unwrap();
        }
    }
    fri.finalize(&mut transcript).unwrap();
    let proof = fri
        .prove_queries(NUM_QUERIES, encoding_scheme, &mut transcript)
        .unwrap();
    (proof, oracle_skipping_arities)
}

fn prove_batched_fri(
    log_n: usize,
    polynomials: &[Vec<F>],
    encoding_scheme: &RandomFoldableCode<F>,
) -> (
    microlotus::iopp::batched_fri::BatchedFRIProof<F, MT>,
    Vec<usize>,
) {
    let mut batched = BatchedFRI::<F, MT>::new(log_n, INV_LOG_RATE, DEFAULT_ORACLE_SKIP);
    let mut transcript = ProofTranscript::<F>::new();
    batched
        .commit_unaggregated(polynomials, encoding_scheme, &mut transcript)
        .unwrap();

    let lambda = transcript.squeeze_field_elm();
    let lambda_powers = powers_from_challenge(lambda, polynomials.len());
    let n = 1 << log_n;
    let mut aggregate = vec![F::ZERO; n];
    for (coeff, poly) in lambda_powers.iter().zip(polynomials.iter()) {
        for (acc, value) in aggregate.iter_mut().zip(poly.iter()) {
            *acc += *coeff * *value;
        }
    }
    batched
        .initialize_aggregate(&aggregate, lambda_powers, encoding_scheme, &mut transcript)
        .unwrap();

    let oracle_skipping_arities = batched.fri.oracle_skipping_arities.clone();
    for &a_i in &oracle_skipping_arities {
        for _ in 0..a_i {
            let challenge = transcript.squeeze_field_elm();
            batched
                .fold(challenge, encoding_scheme, &mut transcript)
                .unwrap();
        }
    }
    batched.finalize(&mut transcript).unwrap();
    let proof = batched
        .prove_queries(NUM_QUERIES, encoding_scheme, &mut transcript)
        .unwrap();
    (proof, oracle_skipping_arities)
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
                |(proof, oracle_skipping_arities)| {
                    let mut transcript = ProofTranscript::<F>::new();
                    black_box(verify_batched_fri::<F, MT>(
                        &mut transcript,
                        &proof,
                        &encoding_scheme,
                        log_n,
                        INV_LOG_RATE,
                        &oracle_skipping_arities,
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
                        .map(|polynomial| prove_fri(log_n, polynomial, &encoding_scheme))
                        .collect::<Vec<_>>()
                },
                |instances| {
                    for (proof, oracle_skipping_arities) in instances {
                        let mut transcript = ProofTranscript::<F>::new();
                        black_box(verify_fri::<F, MT>(
                            &mut transcript,
                            &proof,
                            &encoding_scheme,
                            log_n,
                            INV_LOG_RATE,
                            &oracle_skipping_arities,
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
