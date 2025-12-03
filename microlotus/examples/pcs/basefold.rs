use clap::Parser;
use rand::{SeedableRng, rngs::StdRng};
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field}, 
    pcs::{basefold::{Basefold, verify_basefold_non_interactive_proof, check_fri_sumcheck_consistency}, pcs::PCSProver},
    core::{transcript::ProverTranscript, utils::{inner_product, tensor_expand, eq_r_eval}, test_utils::random_mle},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak, fri::oracle_skip_by_target_increment},
};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(short, long, default_value_t = 8)]
    log_n: usize,
    #[arg(short, long, default_value_t = 1)]
    inv_log_rate: usize,
    #[arg(short, long, default_value_t = 10)]
    num_fri_queries: usize,
    #[arg(short, long, default_value = "basefold_proof.bin")]
    proof_file: String,
}

// large and small field types
type K = FermatPrimeField;
type L = FermatTower<K>;

const RFC_SEED: u64 = 0;

fn main() {
    let args = Args::parse();
    println!(
        "basefold: MLE size: 2^{}, Inverse log rate: {}, num fri queries: {}", 
        args.log_n, args.inv_log_rate, args.num_fri_queries
    );

    let mut rng = StdRng::seed_from_u64(0u64);

    let mle = random_mle(&mut rng, args.log_n);

    // eval point over the large field
    let eval_point = (0..args.log_n)
        .map(|_| L::random(&mut rng))
        .collect::<Vec<L>>();

    // expected eval of the small field mle at the full eval point
    let eval_point_tensor = tensor_expand(&eval_point);
    let eval_claim = inner_product(&eval_point_tensor, &mle);

    // Create encoding scheme for FRI
    let encoding_scheme: RandomFoldableCode<L> =
        RandomFoldableCode::new(args.inv_log_rate, RFC_SEED);

	let _guard = tracing_profile::init_tracing().unwrap();

    let mut transcript: ProverTranscript<L> = ProverTranscript::new(0u64);

    let fri_oracle_skipping_arities = oracle_skip_by_target_increment(args.log_n, 1);

    let mut basefold_prover = Basefold::<'_, L, MerkleTreeKeccak>::new(
        args.log_n, args.inv_log_rate, args.num_fri_queries, fri_oracle_skipping_arities.clone());

    // commit
    let _span = tracing::debug_span!("commit").entered();
    basefold_prover.commit(&mle, &encoding_scheme, &mut transcript).unwrap();
    drop(_span);

    basefold_prover.setup_sumcheck(eval_claim, mle, eval_point_tensor);
    
    // prove
    let _span = tracing::debug_span!("prove").entered();
    basefold_prover.prove(&mut transcript).unwrap();
    drop(_span);

    let mut verifier_transcript = transcript.to_verifier();
    
    // Save the proof to a file
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    // verify basefold
    let _span = tracing::debug_span!("verify").entered();

    let commitment = Basefold::<L, MerkleTreeKeccak>::read_commitment(&mut verifier_transcript).unwrap();
    let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) = 
        verify_basefold_non_interactive_proof(
            eval_claim, 
            args.log_n, 
            args.num_fri_queries,
            fri_oracle_skipping_arities,
            &encoding_scheme, 
            &mut verifier_transcript,
            commitment,
        );
    
    // fri folds high to low atm so we need to reverse the challenges
    let mut rev_basefold_challenges: Vec<L> = basefold_challenges.to_vec();
    rev_basefold_challenges.reverse();

    // verify sumcheck/fri consistency
    let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);
    check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);
    
    drop(_span);
}