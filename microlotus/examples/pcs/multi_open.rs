use clap::Parser;
use rand::{SeedableRng, rngs::StdRng};
use microlotus::{
    field::{extension_field::ExtensionField, fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},    
    pcs::{
        ring_switching::{lift_unpacked_mle_coeffs, pack_mle}, 
        hyperplonk_multi_open::{HyperPlonkMultiOpen, HyperPlonkMultiOpenBasefold, HyperPlonkMultiOpenFRIBinius},
        batched_basefold::BatchedBasefold,
        batched_fri_binius::BatchedFRIBinius,
        pcs::BatchedPCSProver,
    },
    core::{transcript::ProverTranscript, utils::{inner_product, tensor_expand}, test_utils::random_mle},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak, fri::DEFAULT_ORACLE_SKIP},
    sumcheck::sumcheck::FoldDirection,
};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(long, default_value_t = 8)]
    log_n: usize,
    #[arg(long, default_value_t = 2)]
    log_n_mles: usize,
    #[arg(long, default_value_t = 1)]
    inv_log_rate: usize,
    #[arg(long, default_value_t = 10)]
    num_fri_queries: usize,
    #[arg(long, default_value = "basefold")]
    pcs: String,
    #[arg(long, default_value_t = 0u64)]
    seed: u64,
}

type F = FermatPrimeField;
type K = FermatTower<F>;
type MT = MerkleTreeKeccak;

// multi open input setup
fn setup_inputs<F: Field>(n_polynomials: usize, log_n: usize, seed: u64) -> (Vec<Vec<F>>, Vec<Vec<F>>, Vec<Vec<F>>, Vec<F>) {
    let mut rng = StdRng::seed_from_u64(seed);

    let polynomials: Vec<Vec<F>> = 
        (0..n_polynomials).map(|_| random_mle::<F>(&mut rng, log_n) ).collect();

    let eval_points: Vec<Vec<F>> = 
        (0..n_polynomials).map(|_| 
            (0..log_n).map(|_| F::random(&mut rng)).collect()
        ).collect();

    let eq_eval_points: Vec<Vec<F>> = 
        eval_points.iter().map(|eval_point| tensor_expand(eval_point)).collect();

    let eval_claims: Vec<F> = 
        eq_eval_points.iter().enumerate().map(|(i, eq_eval_point)| 
            inner_product(eq_eval_point, &polynomials[i])).collect();

    (polynomials, eval_points, eq_eval_points, eval_claims)
}

fn run_multi_open_basefold_non_interactive(
    n_mles: usize, 
    log_n: usize, 
    inv_log_rate: usize,
    num_fri_queries: usize,
    seed: u64,
) {
    let (polynomials, eval_points, _, eval_claims) = setup_inputs(n_mles, log_n, seed);

    // setup
    let mut transcript = ProverTranscript::<K>::new(seed);
    let fold_direction = FoldDirection::HighToLow;
    let encoding_scheme = RandomFoldableCode::new(inv_log_rate, seed);

    // commit to each polynomial separely w/ batched basefold
    let mut batched_pcs = BatchedBasefold::<K, MT>::new(
        log_n, inv_log_rate, num_fri_queries, DEFAULT_ORACLE_SKIP, encoding_scheme.clone());

    let _guard = tracing_profile::init_tracing().unwrap();

    // commit to each polynomial using batched fri
    let _span = tracing::debug_span!("commit").entered();
    batched_pcs.commit(&polynomials, &encoding_scheme, &mut transcript).unwrap();
    drop(_span);

    // setup multi open prover
    let _span = tracing::debug_span!("setup multi open prover").entered();
    let hyperplonk_multi_open = HyperPlonkMultiOpenBasefold::<F, K, MT, BatchedBasefold<K, MT>>::new(
        &polynomials, &eval_points, &eval_claims, fold_direction, &mut transcript,
    );
    drop(_span);

    // prove multi open sumcheck
    let _span = tracing::debug_span!("prove multi open sumcheck").entered();
    let (_, multi_open_challenges) = hyperplonk_multi_open.prove_sumcheck(&mut transcript).unwrap();
    drop(_span);

    // prove sumcheck eval reduction
    let _span = tracing::debug_span!("prove sumcheck eval reduction").entered();
    HyperPlonkMultiOpenBasefold::prove_sumcheck_reduction_openings(
        multi_open_challenges, polynomials, batched_pcs, &mut transcript,
    ).unwrap();
    drop(_span);


    let _span = tracing::debug_span!("verify").entered();
    let mut verifier_transcript = transcript.to_verifier();

    // read batched basefold aggregated commitments
    let (unaggregated_poly_commitments, aggregate_commitment, lambda_powers) = 
        BatchedBasefold::<K, MT>::read_aggregate_commitment(n_mles, &mut verifier_transcript).unwrap();

    HyperPlonkMultiOpenBasefold::<F, K, MT, BatchedBasefold<K, MT>>::verify(
        unaggregated_poly_commitments,
        aggregate_commitment,
        lambda_powers,
        &eval_claims,
        &eval_points, 
        n_mles, 
        log_n, 
        inv_log_rate, 
        num_fri_queries, 
        DEFAULT_ORACLE_SKIP,
        &encoding_scheme, 
        &mut verifier_transcript,
    ).unwrap();
    drop(_span);
}

fn run_multi_open_fri_binius_non_interactive(
    n_mles: usize,
    log_n: usize,
    inv_log_rate: usize,
    num_fri_queries: usize,
    seed: u64,
) {
    // over the base field
    let (polynomials, eval_points, _, eval_claims) = setup_inputs(n_mles, log_n, seed);

    let packed_polynomials: Vec<Vec<K>> = 
        (0..n_mles).map(|i| pack_mle::<F, K>(&polynomials[i])).collect();

    let lifted_polynomials: Vec<Vec<K>> = 
        (0..n_mles).map(|i| lift_unpacked_mle_coeffs::<F, K>(&polynomials[i])).collect();

    let lifted_eval_points: Vec<Vec<K>> =
        eval_points.iter().map(|pt| pt.iter().map(|&x| K::lift(x)).collect()).collect();

    let lifted_eval_claims: Vec<K> = (0..n_mles).map(|i| K::lift(eval_claims[i])).collect();

    // setup
    let mut transcript = ProverTranscript::<K>::new(seed);
    let fold_direction = FoldDirection::HighToLow;
    let encoding_scheme = RandomFoldableCode::new(inv_log_rate, seed);

    // commit to each polynomial separely w/ batched fri binius
    let mut batched_pcs = BatchedFRIBinius::<F, K, MT>::new(
        log_n, inv_log_rate, num_fri_queries, DEFAULT_ORACLE_SKIP, encoding_scheme.clone());

    // commit to each polynomial using batched fri
    batched_pcs.commit(&packed_polynomials, &encoding_scheme, &mut transcript).unwrap();

    // setup multi open prover
    let hyperplonk_multi_open = HyperPlonkMultiOpenFRIBinius::<F, K, MT, BatchedFRIBinius<F, K, MT>>::new(
        &lifted_polynomials, &lifted_eval_points, &lifted_eval_claims, fold_direction, &mut transcript,
    );

    // prove multi open sumcheck
    let (_, multi_open_challenges) = hyperplonk_multi_open.prove_sumcheck(&mut transcript).unwrap();

    // prove sumcheck eval reduction
    HyperPlonkMultiOpenFRIBinius::prove_sumcheck_reduction_openings(
        multi_open_challenges,
        packed_polynomials,
        batched_pcs,
        &mut transcript,
    ).unwrap();

    let mut verifier_transcript = transcript.to_verifier();

    // read batched fri binius aggregated commitments
    let (unaggregated_poly_commitments, aggregate_commitment, lambda_powers) = 
        BatchedFRIBinius::<F, K, MT>::read_aggregate_commitment(n_mles, &mut verifier_transcript).unwrap();

    HyperPlonkMultiOpenFRIBinius::<F, K, MT, BatchedFRIBinius<F, K, MT>>::verify(
        unaggregated_poly_commitments,
        aggregate_commitment,
        lambda_powers,
        &lifted_eval_claims,
        &lifted_eval_points, 
        n_mles, 
        log_n, 
        inv_log_rate, 
        num_fri_queries, 
        DEFAULT_ORACLE_SKIP,
        &encoding_scheme, 
        &mut verifier_transcript,
    ).unwrap();
}

fn main() {
    let args = Args::parse();
    let num_mles = 1 << args.log_n_mles;
    
    match args.pcs.as_str() {
        "basefold" => {
            run_multi_open_basefold_non_interactive(
                num_mles, args.log_n, args.inv_log_rate, args.num_fri_queries, args.seed);
        }
        "fri_binius" => {
            run_multi_open_fri_binius_non_interactive( 
                num_mles, args.log_n, args.inv_log_rate, args.num_fri_queries, args.seed);
        }
        _ => panic!()
    }
}
