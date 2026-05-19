use clap::Parser;
use microlotus::{
    core::test_utils::random_mle,
    field::{
        fermat::Fp257, field::Field, trinomial_tower::TrinomialTower16,
        univariate_extension::UnivariateExtension,
    },
    sumcheck::{
        bivariate_mlecheck::BivariateMLECheckProver,
        sumcheck::{FoldDirection, SumcheckProver, check_round_msg_consistency_quadratic},
    },
};
use rand::{SeedableRng, rngs::StdRng};
use std::time::Instant;

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(long, default_value_t = 8)]
    log_n: usize,
    #[arg(long, default_value = "high_to_low")]
    fold_direction: String,
    #[arg(long, default_value = "fermat_tower")]
    field: String,
}

fn run_bivariate_mlecheck<F: Field>(args: Args) {
    let mut rng = StdRng::seed_from_u64(0);

    let mle_a = random_mle(&mut rng, args.log_n);
    let mle_b = random_mle(&mut rng, args.log_n);

    #[cfg(feature = "profile")]
    let _guard = tracing_profile::init_tracing().unwrap();

    let compute_sum_claim_start = Instant::now();
    let mut claim = BivariateMLECheckProver::<F>::sum_composition(&mle_a, &mle_b);
    let compute_sum_claim_time = compute_sum_claim_start.elapsed();

    // in a non interactive proof, this would be sampled from the transcript
    let challenges = (0..args.log_n)
        .map(|_| F::random(&mut rng))
        .collect::<Vec<F>>();

    let fold_direction = match args.fold_direction.as_str() {
        "high_to_low" => FoldDirection::HighToLow,
        "low_to_high" => FoldDirection::LowToHigh,
        _ => panic!("Invalid fold direction"),
    };

    let mut prover = BivariateMLECheckProver::new(mle_a, mle_b, claim, fold_direction);

    let prove_start = Instant::now();
    for round in 0..args.log_n {
        let g = prover.execute().unwrap();
        let next_claim = check_round_msg_consistency_quadratic(&g, claim, challenges[round]);
        prover.fold(challenges[round]).unwrap();
        claim = next_claim;
    }

    // final sumcheck check
    let final_msg = prover.finalize().unwrap();
    let final_claim = final_msg[0] * final_msg[1];
    assert_eq!(final_claim, claim);

    let prove_time = prove_start.elapsed();

    // print output as a jsonl
    println!(
        r#"{{"bench":"bivariate_mlecheck","log_n":{},"fold_direction":"{}","field":"{}","compute_sum_claim":"{:?}","prove":"{:?}"}}"#,
        args.log_n, args.fold_direction, args.field, compute_sum_claim_time, prove_time,
    );
}

fn main() {
    let args = Args::parse();

    match args.field.as_str() {
        "fermat_tower" => run_bivariate_mlecheck::<TrinomialTower16<Fp257>>(args),
        "univariate_extension" => run_bivariate_mlecheck::<UnivariateExtension<Fp257>>(args),
        _ => panic!("Invalid field"),
    }
}
