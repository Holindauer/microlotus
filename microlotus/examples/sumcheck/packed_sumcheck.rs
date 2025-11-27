use microlotus::{
    field::{fermat::FermatPrimeField, field::Field, extension_field::ExtensionField, univariate_extension::UnivariateExtension},
    pcs::ring_switching::unpack_mle,
    sumcheck::{packed_sumcheck::PackedSumcheck, sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic}},
    core::{utils::inner_product, test_utils::random_mle},
};
use clap::Parser;
use rand::{rngs::StdRng, SeedableRng};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(long, default_value_t = 8)]
    unpacked_log_n: usize,
    #[arg(long, default_value = "high_to_low")]
    fold_direction: String,
}

type F = FermatPrimeField;
type K = UnivariateExtension<F>;

fn main() {
    let args = Args::parse();
    println!("running bivariate mlecheck with {:?}", args);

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

    let _guard = tracing_profile::init_tracing().unwrap();

    let _span = tracing::debug_span!("compute sum claim").entered();
    let unpacked_claim = inner_product(&unpacked_mle_a, &unpacked_mle_b);

    let mut prover = PackedSumcheck::new(
        packed_mle_a, 
        packed_mle_b, 
        unpacked_claim, 
        fold_direction
    );
    drop(_span);

    let _span = tracing::debug_span!("relate packed and unpacked claims").entered();
    let packed_claim = prover.packed_claim();
    let packed_claim_constant_coeff = packed_claim.first_basis_element();
    let unpacked_claim = prover.unpacked_claim();
    assert_eq!(packed_claim_constant_coeff, unpacked_claim);
    drop(_span);

    let challenges = (0..packed_log_n).map(|_| K::random(&mut rng)).collect::<Vec<_>>();

    let _span = tracing::debug_span!("prove").entered();

    let mut claim =  prover.packed_claim();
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

    drop(_span);
}