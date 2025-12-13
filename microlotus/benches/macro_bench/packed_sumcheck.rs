use criterion::{criterion_group, criterion_main, Criterion, BatchSize, black_box};
use rand::{SeedableRng, rngs::StdRng};
use microlotus::{
    field::{fermat::FermatPrimeField, field::Field, extension_field::ExtensionField, univariate_extension::UnivariateExtension},    
    sumcheck::{packed_sumcheck::PackedSumcheck, sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic}},
    pcs::ring_switching::unpack_mle,
    core::{test_utils::random_mle, utils::inner_product},
};

type F = FermatPrimeField;
type K = UnivariateExtension<F>;

const LOG_NS: [usize; 11] = [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28];

fn bench_packed_sumcheck_log_n(c: &mut Criterion, unpacked_log_n: usize, fold_direction: FoldDirection) {
    let mut rng = StdRng::seed_from_u64(0);

    let packed_log_n = unpacked_log_n - K::LOG_DEGREE;

    let packed_mle_a = random_mle::<K>(&mut rng, packed_log_n);
    let packed_mle_b = random_mle::<K>(&mut rng, packed_log_n);

    let unpacked_mle_a = unpack_mle(&packed_mle_a);
    let unpacked_mle_b = unpack_mle(&packed_mle_b);

    let mut group = c.benchmark_group(
        format!("packed_sumcheck_{:?}_2^{}", fold_direction, unpacked_log_n));

    group.bench_function("compute_sum_claim", |b| {
        b.iter_batched(
            || (unpacked_mle_a.clone(), unpacked_mle_b.clone(), packed_mle_a.clone(), packed_mle_b.clone()),  // not timed
            |(unpacked_mle_a, unpacked_mle_b, packed_mle_a, packed_mle_b)| {                                  // timed

                let unpacked_claim = inner_product(&unpacked_mle_a, &unpacked_mle_b);

                let prover = PackedSumcheck::new(
                    packed_mle_a, packed_mle_b, unpacked_claim, fold_direction);

                black_box(prover);
                black_box(unpacked_claim);
            },
            BatchSize::LargeInput,
        )
    });
    
    // manually compute sum claim for next benchmark
    let unpacked_claim = inner_product(&unpacked_mle_a, &unpacked_mle_b);
    let prover = PackedSumcheck::new(packed_mle_a, packed_mle_b, unpacked_claim, fold_direction);

    group.bench_function("verify_packed_claim", |b| {
        b.iter_batched(
            || prover.clone(),     // not timed
            |prover| {             // timed

                let packed_claim = prover.packed_claim();
                let packed_claim_constant_coeff = packed_claim.first_basis_element();
                let unpacked_claim = prover.unpacked_claim();
            
                // get unpacked claim
                assert_eq!(packed_claim_constant_coeff, unpacked_claim);

                black_box(packed_claim_constant_coeff);
                black_box(unpacked_claim);
            },
            BatchSize::LargeInput,
        )
    });

    // manually relate packed and unpacked claims for next benchmark
    let packed_claim = prover.packed_claim();
    let packed_claim_constant_coeff = packed_claim.first_basis_element();
    let unpacked_claim = prover.unpacked_claim();

    // get unpacked claim
    assert_eq!(packed_claim_constant_coeff, unpacked_claim);

    // get packed claim 
    let claim =  prover.packed_claim();

    // sample challenges
    let challenges = (0..packed_log_n).map(|_| K::random(&mut rng)).collect::<Vec<_>>();

    group.bench_function("prove", |b| {
        b.iter_batched(
            || (prover.clone(), challenges.clone(), claim.clone()),  // not timed
            |(mut prover, challenges, mut claim)| {                  // timed

                for round in 0..packed_log_n {
                    let g = prover.execute().unwrap();
                    let next_claim = check_round_msg_consistency_quadratic(&g, claim, challenges[round]);
                    prover.fold(challenges[round]).unwrap();
                    claim = next_claim;
                }
            
                // final sumcheck check
                let final_msg = prover.finalize().unwrap();
                let final_claim = final_msg[0] * final_msg[1];
                assert_eq!(final_claim, claim, "final product check failed");
                
                black_box(final_claim);
                
            },
            BatchSize::LargeInput,
        )
    });

    group.finish();
}

fn bench_packed_sumcheck_all(c: &mut Criterion) {
    for fold_direction in [FoldDirection::HighToLow, FoldDirection::LowToHigh] {
        for log_n in LOG_NS {
            bench_packed_sumcheck_log_n(c, log_n, fold_direction);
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
    targets = bench_packed_sumcheck_all
}

criterion_main!(benches);