use criterion::{criterion_group, criterion_main, Criterion, BatchSize, black_box};
use rand::{SeedableRng, rngs::StdRng};
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field, univariate_extension::UnivariateExtension},    
    sumcheck::{bivariate_mlecheck::BivariateMLECheckProver, sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic}},
    core::test_utils::random_mle,
};

type FT = FermatTower<FermatPrimeField>;
type UE = UnivariateExtension<FT>;

const LOG_NS: [usize; 11] = [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28];

fn bench_bivariate_mlecheck_log_n<F: Field>(c: &mut Criterion, log_n: usize, fold_direction: FoldDirection, field_name: &str) {
    let mut rng = StdRng::seed_from_u64(0);

    let mle_a = random_mle(&mut rng, log_n);
    let mle_b = random_mle(&mut rng, log_n);

    let claim = BivariateMLECheckProver::<F>::sum_composition(&mle_a, &mle_b);
    let prover = BivariateMLECheckProver::new(mle_a, mle_b, claim, fold_direction);

    // in a non interactive proof, this would be sampled from the transcript
    let challenges = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

    let mut group = c.benchmark_group(
        format!("bivariate_mlecheck_{}_{:?}_2^{}", 
        field_name, fold_direction, log_n)
    );

    group.bench_function("prove", |b| {
        b.iter_batched(
            || (prover.clone(), challenges.clone(), claim.clone()),  // not timed
            |(mut prover, challenges, mut claim)| {                  // timed

                for round in 0..log_n {
                    let g = prover.execute().unwrap();
                    let next_claim = check_round_msg_consistency_quadratic(&g, claim, challenges[round]);
                    prover.fold(challenges[round]).unwrap();
                    claim = next_claim;
                }
            
                // check final sumcheck check
                let final_msg = prover.finalize().unwrap();
                let final_claim = final_msg[0] * final_msg[1];

                assert_eq!(final_claim, claim);
                
                black_box(final_claim);
            },
            BatchSize::LargeInput,
        )
    });

    group.finish();
}

fn bench_bivariate_mlecheck_all<F: Field>(c: &mut Criterion, field_name: &str) {
    for fold_direction in [FoldDirection::HighToLow, FoldDirection::LowToHigh] {
        for log_n in LOG_NS {
            bench_bivariate_mlecheck_log_n::<F>(c, log_n, fold_direction, field_name);
        }
    }
}

fn bench_bivariate_mlecheck_fermat_tower(c: &mut Criterion) {
    bench_bivariate_mlecheck_all::<FT>(c, "fermat_tower");
}

fn bench_bivariate_mlecheck_univariate_extension(c: &mut Criterion) {
    bench_bivariate_mlecheck_all::<UE>(c, "univariate_extension");
}

fn configure_criterion() -> Criterion {
    Criterion::default()
        .sample_size(10)
        .with_flat_sampling(true)
}

criterion_group! {
    name = benches;
    config = configure_criterion();
    targets = bench_bivariate_mlecheck_fermat_tower, bench_bivariate_mlecheck_univariate_extension
}

criterion_main!(benches);