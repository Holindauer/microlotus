// use clap::Parser;
// use rand::{SeedableRng, rngs::StdRng};
// use std::time::Instant;
// use microlotus::{
//     field::{fermat::Fp257, tower::Tower16, field::Field}, 
//     pcs::{basefold::{Basefold, verify_basefold_non_interactive_proof, check_fri_sumcheck_consistency}, pcs::PCSProver},
//     core::{transcript::ProverTranscript, utils::{inner_product, tensor_expand, eq_r_eval}, test_utils::random_mle},
//     iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak},
// };

// #[derive(Parser, Debug)]
// #[command(author, version, about, long_about = None)]
// struct Args {
//     #[arg(short, long, default_value_t = 8)]
//     log_n: usize,
//     #[arg(short, long, default_value_t = 1)]
//     inv_log_rate: usize,
//     #[arg(short, long, default_value_t = 100)]
//     num_fri_queries: usize,
//     #[arg(short, long, default_value = "basefold_proof.bin")]
//     proof_file: String,
//     #[arg(short, long, default_value_t = 1)]
//     oracle_skip_arity: usize,
// }

// // large and small field types
// type K = Fp257;
// type L = Tower16<K>;

// const RFC_SEED: u64 = 0;

// fn main() {
//     let args = Args::parse();

//     let mut rng = StdRng::seed_from_u64(0u64);

//     let mle = random_mle(&mut rng, args.log_n);

//     // eval point over the large field
//     let eval_point = (0..args.log_n)
//         .map(|_| L::random(&mut rng))
//         .collect::<Vec<L>>();

//     // expected eval of the small field mle at the full eval point
//     let eval_point_tensor = tensor_expand(&eval_point);
//     let eval_claim = inner_product(&eval_point_tensor, &mle);

//     // Create encoding scheme for FRI
//     let encoding_scheme: RandomFoldableCode<L> =
//         RandomFoldableCode::new(args.inv_log_rate, RFC_SEED);

//     // init a tracing profile guard if rust flag parallel is enabled
//     #[cfg(feature = "profile")]
// 	let _guard = tracing_profile::init_tracing().unwrap();

//     let mut transcript: ProverTranscript<L> = ProverTranscript::new();

//     let mut basefold_prover = Basefold::<L, MerkleTreeKeccak>::new(
//         args.log_n, args.inv_log_rate, args.num_fri_queries, args.oracle_skip_arity);

//     // commit
//     let commit_start = Instant::now();
//     basefold_prover.commit(&mle, &encoding_scheme, &mut transcript).unwrap();
//     let commit_time = commit_start.elapsed();

//     basefold_prover.setup_sumcheck(eval_claim, mle, eval_point_tensor);
    
//     // prove
//     let prove_start = Instant::now();
//     basefold_prover.prove(&mut transcript).unwrap();
//     let prove_time = prove_start.elapsed();

//     let mut verifier_transcript = transcript.to_verifier();
    
//     // Save the proof to a file
//     verifier_transcript.save_proof(&args.proof_file).unwrap();

//     let proof_bytes = verifier_transcript.n_bytes();

//     // verify basefold
//     let verify_start = Instant::now();

//     let commitment = Basefold::<L, MerkleTreeKeccak>::read_commitment(&mut verifier_transcript).unwrap();
//     let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) = 
//         verify_basefold_non_interactive_proof(
//             eval_claim, 
//             args.log_n, 
//             args.num_fri_queries,
//             args.oracle_skip_arity,
//             &encoding_scheme, 
//             &mut verifier_transcript,
//             commitment,
//         );
    
//     // fri folds high to low atm so we need to reverse the challenges
//     let mut rev_basefold_challenges: Vec<L> = basefold_challenges.to_vec();
//     rev_basefold_challenges.reverse();

//     // verify sumcheck/fri consistency
//     let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);
//     check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);
    
//    let verify_time = verify_start.elapsed();

//    // print output as a jsonl
//     println!(
//         r#"{{"bench":"basefold","log_n":{},"inv_log_rate":{},"num_fri_queries":{},"oracle_skip_arity":{},"proof_bytes":{},"commit":"{:?}","prove":"{:?}","verify":"{:?}"}}"#, 
//         args.log_n, args.inv_log_rate, args.num_fri_queries, args.oracle_skip_arity, proof_bytes, commit_time, prove_time, verify_time,
//     );
// }


use clap::Parser;
use rand::{SeedableRng, rngs::StdRng};
use std::time::Instant;
use microlotus::{
    field::{fermat::Fp257, tower::Tower16, field::Field, goldilocks::GoldilocksField, goldilocks_cubic::GoldilocksCubic}, 

    pcs::{basefold_new::{Basefold, verify_basefold_non_interactive_proof, check_fri_sumcheck_consistency}, pcs_new::PCSProver},
    iopp::{rfc_prebuilt_table::RandomFoldableCode, merkle_tree::MerkleTreeKeccak},


    core::{transcript::ProverTranscript, utils::{inner_product, tensor_expand, eq_r_eval}, test_utils::random_mle},
};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(short, long, default_value_t = 8)]
    log_n: usize,
    #[arg(short, long, default_value_t = 1)]
    inv_log_rate: usize,
    #[arg(short, long, default_value_t = 100)]
    num_fri_queries: usize,
    #[arg(short, long, default_value = "basefold_proof.bin")]
    proof_file: String,
    #[arg(short, long, default_value_t = 1)]
    oracle_skip_arity: usize,
}

// large and small field types
// type K = Fp257;
// type L = Tower16<K>;
// type L = GoldilocksField;
type L = GoldilocksCubic;

fn main() {
    let args = Args::parse();

    let mut rng = StdRng::seed_from_u64(0u64);

    let mle = random_mle(&mut rng, args.log_n);

    // eval point over the large field
    let eval_point = (0..args.log_n)
        .map(|_| L::random(&mut rng))
        // .map(|_| GoldilocksCubic::random(&mut rng))
        .collect::<Vec<L>>();

    // expected eval of the small field mle at the full eval point
    let eval_point_tensor = tensor_expand(&eval_point);
    let eval_claim = inner_product(&eval_point_tensor, &mle);

    // Create encoding scheme for FRI
    let encoding_scheme: RandomFoldableCode<L> =
        RandomFoldableCode::new(args.log_n, args.inv_log_rate, &mut rng);

    // init a tracing profile guard if rust flag parallel is enabled
    #[cfg(feature = "profile")]
	let _guard = tracing_profile::init_tracing().unwrap();

    let mut transcript: ProverTranscript<L> = ProverTranscript::new();

    let mut basefold_prover = Basefold::<L, MerkleTreeKeccak>::new(
        args.log_n, args.inv_log_rate, args.num_fri_queries, args.oracle_skip_arity);

    // commit
    let commit_start = Instant::now();
    basefold_prover.commit(&mle, &encoding_scheme, &mut transcript).unwrap();
    let commit_time = commit_start.elapsed();

    basefold_prover.setup_sumcheck(eval_claim, mle, eval_point_tensor);
    
    // prove
    let prove_start = Instant::now();
    basefold_prover.prove(&encoding_scheme, &mut transcript).unwrap();
    let prove_time = prove_start.elapsed();

    let mut verifier_transcript = transcript.to_verifier();
    
    // Save the proof to a file
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    let proof_bytes = verifier_transcript.n_bytes();

    // verify basefold
    let verify_start = Instant::now();

    let commitment = Basefold::<L, MerkleTreeKeccak>::read_commitment(&mut verifier_transcript).unwrap();
    let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) = 
        verify_basefold_non_interactive_proof(
            eval_claim, 
            args.log_n, 
            args.num_fri_queries,
            args.oracle_skip_arity,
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
    
   let verify_time = verify_start.elapsed();

   // print output as a jsonl
    println!(
        r#"{{"bench":"basefold","log_n":{},"inv_log_rate":{},"num_fri_queries":{},"oracle_skip_arity":{},"proof_bytes":{},"commit":"{:?}","prove":"{:?}","verify":"{:?}"}}"#, 
        args.log_n, args.inv_log_rate, args.num_fri_queries, args.oracle_skip_arity, proof_bytes, commit_time, prove_time, verify_time,
    );
}