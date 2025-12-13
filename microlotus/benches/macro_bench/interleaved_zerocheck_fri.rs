use criterion::{criterion_group, criterion_main, Criterion, BatchSize, black_box};
use rand::{SeedableRng, rngs::StdRng};
use microlotus::{
    field::{fermat::FermatPrimeField, field::Field, fermat_tower::FermatTower},    
    sumcheck::{sumcheck::FoldDirection, interleaved_zerocheck_fri::{InterleavedZerocheckFRIProver, verify_interleaved_zerocheck_fri_non_interactive_proof}},
    pcs::ring_switching::lift_unpacked_mle_coeffs,
    core::test_utils::random_mle,
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak},
    core::{transcript::ProverTranscript, utils::tensor_expand},
};

type F = FermatPrimeField;
type K = FermatTower<F>;
type MT = MerkleTreeKeccak;

const RFC_SEED: u64 = 0;
const NUM_FRI_QUERIES: usize = 10;
const INV_LOG_RATE: usize = 1;
const ORACLE_SKIPPING: usize = 1;
const LOG_NS: [usize; 11] = [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28];

fn bench_interleaved_zerocheck_fri_log_n(c: &mut Criterion, log_n: usize, fold_direction: FoldDirection) {
    let mut rng = StdRng::seed_from_u64(0u64);

    let mut group = c.benchmark_group(
        format!("interleaved_zerocheck_fri_{:?}_log_n_{}", fold_direction, log_n));

    // a * b - c = 0
    let a = random_mle::<F>(&mut rng, log_n);
    let b = vec![F::ONE; 1 << log_n];
    let c = a.clone();

    let a_lifted: Vec<K> = lift_unpacked_mle_coeffs(&a);
    let b_lifted: Vec<K> = lift_unpacked_mle_coeffs(&b);
    let c_lifted: Vec<K> = lift_unpacked_mle_coeffs(&c);

    let sum_composition = InterleavedZerocheckFRIProver::<F, K, MT>::sum_composition(&a, &b, &c);

    // subfield composition is zero over all points in the domain
    assert_eq!(sum_composition, F::ZERO);

    // zerocheck challenges over the extension field
    let zerocheck_challenges = (0..log_n).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
    let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenges);

    // evaluating the composition at a random point will also be 0 if the
    // the composition truly evaluates to the zero polynomial
    let sum_zerocheck_composition = 
        InterleavedZerocheckFRIProver::<F, K, MT>::sum_zerocheck_composition(
            &a_lifted, &b_lifted, &c_lifted, &eq_zerocheck_challenge);

    assert_eq!(sum_zerocheck_composition, K::ZERO);

    let mut transcript = ProverTranscript::<K>::new(0u64);
    let encoding_scheme = RandomFoldableCode::new(INV_LOG_RATE, RFC_SEED);

    group.bench_function("commit", |b| {
        b.iter_batched(
            || (a_lifted.clone(), b_lifted.clone(), c_lifted.clone(), transcript.clone()),  // not timed
            |(a_lifted, b_lifted, c_lifted, mut transcript)| {                          // timed

                let prover: InterleavedZerocheckFRIProver<F, K, MT> = InterleavedZerocheckFRIProver::new(
                    a_lifted, b_lifted, c_lifted, fold_direction, NUM_FRI_QUERIES,
                    ORACLE_SKIPPING, INV_LOG_RATE, &encoding_scheme, &mut transcript
                );

                black_box(prover);
            },
            BatchSize::LargeInput,
        )
    });

    // commit manually for next benchmark
    let mut prover: InterleavedZerocheckFRIProver<F, K, MT> = InterleavedZerocheckFRIProver::new(
        a_lifted, b_lifted, c_lifted, fold_direction, NUM_FRI_QUERIES,
        ORACLE_SKIPPING, INV_LOG_RATE, &encoding_scheme, &mut transcript
    );

    group.bench_function("prove", |b| {
        b.iter_batched(
            || (prover.clone(), transcript.clone()),  // not timed
            |(mut prover, mut transcript)| {          // timed
                
                let result = prover.prove(&mut transcript).unwrap();
                black_box(result);
            },
            BatchSize::LargeInput,
        )
    });

    // prove manually for next benchmark
    prover.prove(&mut transcript).unwrap();

    let verifier_transcript = transcript.to_verifier();

    group.bench_function("verify", |b| {
        b.iter_batched(
            || (verifier_transcript.clone(), encoding_scheme),  // not timed
            |(mut verifier_transcript, encoding_scheme)| {              // timed

                verify_interleaved_zerocheck_fri_non_interactive_proof(
                    &mut verifier_transcript, encoding_scheme, NUM_FRI_QUERIES, ORACLE_SKIPPING, log_n);
            },
            BatchSize::LargeInput,
        )
    });

    group.finish();
}

fn bench_interleaved_zerocheck_fri_all(c: &mut Criterion) {
    for fold_direction in [FoldDirection::HighToLow, FoldDirection::LowToHigh] {
        for log_n in LOG_NS {
            bench_interleaved_zerocheck_fri_log_n(c, log_n, fold_direction);
        }
    }
}

fn configure_criterion() -> Criterion {
    Criterion::default()
        .sample_size(10)
        .with_flat_sampling(true)
}

criterion_group! {
    name = benches;
    config = configure_criterion();
    targets = bench_interleaved_zerocheck_fri_all
}

criterion_main!(benches);