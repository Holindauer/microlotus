use clap::Parser;
use rand::{SeedableRng, rngs::StdRng};
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field}, 
    pcs::{
        basefold::{Basefold, verify_basefold_non_interactive_proof, check_fri_sumcheck_consistency},
        pcs::PCSProver,
    },
    core::{
        transcript::ProverTranscript,
        utils::{inner_product, tensor_expand, eq_r_eval},
    },
    iopp::{
        random_foldable_code::RandomFoldableCode,
        merkle_tree::MerkleTreeKeccak,
    },
};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(short, long, default_value_t = 14)]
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

fn main() {
    let args = Args::parse();
    println!(
        "basefold: MLE size: 2^{}, Inverse log rate: {}, num fri queries: {}", 
        args.log_n, args.inv_log_rate, args.num_fri_queries
    );

    let seed = 0u64;
    let mut rng = StdRng::seed_from_u64(seed);

    let mle = (0..(1 << args.log_n))
        .map(|_| L::random(&mut rng))
        .collect::<Vec<L>>();

    // eval point over the large field
    let eval_point = (0..args.log_n)
        .map(|_| L::random(&mut rng))
        .collect::<Vec<L>>();

    // expected eval of the small field mle at the full eval point
    let eval_point_tensor = tensor_expand(&eval_point);
    let eval_claim = inner_product(&eval_point_tensor, &mle);

    // Create encoding scheme for FRI
    let encoding_scheme: RandomFoldableCode<L> =
        RandomFoldableCode::new(args.log_n, args.inv_log_rate, &mut rng);

	let _guard = tracing_profile::init_tracing().unwrap();

    let mut transcript: ProverTranscript<L> = ProverTranscript::new(seed);

    // commit
    let _span = tracing::debug_span!("basefold commit").entered();

    let mut basefold_prover = Basefold::<'_, L, MerkleTreeKeccak>::new(
        args.log_n, args.inv_log_rate, args.num_fri_queries);

    basefold_prover.commit(&mle, &encoding_scheme, &mut transcript).unwrap();
    basefold_prover.set_eval_claim(eval_claim, mle, eval_point_tensor);
    
    drop(_span);

    // prove
    let _span = tracing::debug_span!("basefold pcs prove").entered();
    basefold_prover.prove_non_interactive(&mut transcript).unwrap();
    drop(_span);

    let mut verifier_transcript = transcript.to_verifier();
    
    // Save the proof to a file
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    // verify basefold
    let _span = tracing::debug_span!("basefold pcs verify").entered();

    let commitment = Basefold::<L, MerkleTreeKeccak>::read_commitment(&mut verifier_transcript).unwrap();
    let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) = 
        verify_basefold_non_interactive_proof(
            eval_claim, 
            args.log_n, 
            args.num_fri_queries,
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