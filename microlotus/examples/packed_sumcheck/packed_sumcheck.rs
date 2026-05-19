use clap::Parser;
use microlotus::{
    core::{test_utils::random_mle, utils::inner_product},
    field::{
        extension_field::ExtensionField, fermat::Fp257, field::Field,
        univariate_extension::UnivariateExtension,
    },
    pcs::ring_switching::unpack_mle,
    sumcheck::{
        packed_sumcheck::PackedSumcheck,
        sumcheck::{FoldDirection, SumcheckProver, check_round_msg_consistency_quadratic},
    },
};
use rand::{SeedableRng, rngs::StdRng};
use std::time::Instant;

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(long, default_value_t = 8)]
    unpacked_log_n: usize,
    #[arg(long, default_value = "high_to_low")]
    fold_direction: String,
}

type F = Fp257;
type K = UnivariateExtension<F>;

fn main() {
    let args = Args::parse();

    let mut rng = StdRng::seed_from_u64(0);

    let packed_log_n = args.unpacked_log_n - K::LOG_DEGREE;

    let packed_mle_a = random_mle::<K>(&mut rng, packed_log_n);
    let packed_mle_b = random_mle::<K>(&mut rng, packed_log_n);

    let unpacked_mle_a = unpack_mle(&packed_mle_a);
    let unpacked_mle_b = unpack_mle(&packed_mle_b);

    let fold_direction = match args.fold_direction.as_str() {
        "high_to_low" => FoldDirection::HighToLow,
        "low_to_high" => FoldDirection::LowToHigh,
        _ => panic!("Invalid fold direction"),
    };

    // init a tracing profile guard if rust flag parallel is enabled
    #[cfg(feature = "profile")]
    let _guard = tracing_profile::init_tracing().unwrap();

    let compute_sum_claim_start = Instant::now();
    let unpacked_claim = inner_product(&unpacked_mle_a, &unpacked_mle_b);

    let mut prover =
        PackedSumcheck::new(packed_mle_a, packed_mle_b, unpacked_claim, fold_direction);
    let compute_sum_claim_time = compute_sum_claim_start.elapsed();

    let relate_packed_and_unpacked_claims_start = Instant::now();
    let packed_claim = prover.packed_claim();
    let packed_claim_constant_coeff = packed_claim.first_basis_element();
    let unpacked_claim = prover.unpacked_claim();
    assert_eq!(packed_claim_constant_coeff, unpacked_claim);
    let relate_packed_and_unpacked_claims_time = relate_packed_and_unpacked_claims_start.elapsed();

    let challenges = (0..packed_log_n)
        .map(|_| K::random(&mut rng))
        .collect::<Vec<_>>();

    let prove_start = Instant::now();

    let mut claim = prover.packed_claim();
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

    let prove_time = prove_start.elapsed();

    // print output as a jsonl
    println!(
        r#"{{"bench":"packed_sumcheck","unpacked_log_n":{},"fold_direction":"{}","compute_sum_claim":"{:?}","relate_packed_and_unpacked_claims":"{:?}","prove":"{:?}"}}"#,
        args.unpacked_log_n,
        args.fold_direction,
        compute_sum_claim_time,
        relate_packed_and_unpacked_claims_time,
        prove_time,
    );
}
