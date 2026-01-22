// use clap::Parser;
// use rand::{SeedableRng, rngs::StdRng};
// use std::time::Instant;
// use microlotus::{
//     field::{extension_field::ExtensionField, fermat::Fp257, tower::Tower16, field::Field},    
//     pcs::{fri_binius::{FRIBinius, verify_fri_binius_non_interactive}, ring_switching::{unpack_mle, lift_unpacked_mle_coeffs}, pcs::PCSProver},
//     core::{transcript::ProverTranscript, utils::{inner_product, tensor_expand}},
//     iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak},
// };

// #[derive(Parser, Debug)]
// #[command(author, version, about, long_about = None)]
// struct Args {
//     #[arg(short, long, default_value_t = 14)]
//     log_n: usize,
//     #[arg(short, long, default_value_t = 1)]
//     inv_log_rate: usize,
//     #[arg(short, long, default_value_t = 100)]
//     num_fri_queries: usize,
//     #[arg(short, long, default_value = "fri_binius_proof.bin")]
//     proof_file: String,
//     #[arg(short, long, default_value_t = 1)]
//     oracle_skip_arity: usize,
// }

// type F = Fp257;
// type K = Tower16<F>;
// type MT = MerkleTreeKeccak;

// const RFC_SEED: u64 = 0;
// fn main() {
//     let args = Args::parse();
    
//     let seed = 0u64;
//     let mut rng = StdRng::seed_from_u64(seed);

//     // extension degree parameters
//     let kappa = K::LOG_DEGREE;
//     let large_field_log_n = args.log_n - kappa;

//     // packed mle
//     let packed_mle = (0..(1 << large_field_log_n))
//         .map(|_| K::random(&mut rng))
//         .collect::<Vec<K>>();

//     // eval point over the large field
//     let eval_point = (0..args.log_n)
//         .map(|_| K::random(&mut rng))
//         .collect::<Vec<K>>();

//     let eval_point_tensor = tensor_expand(&eval_point);
//     let lifted_small_field_mle = lift_unpacked_mle_coeffs(&unpack_mle(&packed_mle));

//     // expected eval of the small field mle at the full eval point
//     let eval_claim = inner_product(&eval_point_tensor, &lifted_small_field_mle);

//     // Create encoding scheme for FRI
//     let encoding_scheme: RandomFoldableCode<K> =
//         RandomFoldableCode::new(args.inv_log_rate, RFC_SEED);

//     // init a tracing profile guard if rust flag parallel is enabled
//     #[cfg(feature = "profile")]
// 	let _guard = tracing_profile::init_tracing().unwrap();

//     let mut pcs = FRIBinius::<F, K, MT>::new( // TODO: should this be outside of the commit span?
//         args.log_n, args.inv_log_rate, args.num_fri_queries, args.oracle_skip_arity);

//     pcs.set_eval_claim(eval_claim);
//     pcs.set_eval_point(eval_point);
//     pcs.set_mle(packed_mle.clone());

//     let mut transcript: ProverTranscript<K> = ProverTranscript::new();

//     // Commit
//     let commit_start = Instant::now();
//     pcs.commit(&packed_mle, &encoding_scheme, &mut transcript).unwrap();
//     let commit_time = commit_start.elapsed();

//     // prove
//     let prove_start = Instant::now();
//     pcs.prove(&mut transcript).unwrap();
//     let prove_time = prove_start.elapsed();

//     let mut verifier_transcript = transcript.to_verifier();

//     let proof_bytes = verifier_transcript.n_bytes();

//     // write proof to a file
//     verifier_transcript.save_proof(&args.proof_file).unwrap();

//     // verify
//     let verify_start = Instant::now();
    
//     let packed_mle_commit = 
//         FRIBinius::<F, K, MT>::read_commitment(&mut verifier_transcript).unwrap();
    
//     verify_fri_binius_non_interactive::<F, K, MT>(
//         packed_mle_commit,
//         &mut verifier_transcript, 
//         &encoding_scheme, 
//         args.oracle_skip_arity,
//         args.num_fri_queries,
//     ).unwrap();

//     let verify_time = verify_start.elapsed();

//     // print output as a jsonl
//     println!(
//         r#"{{"bench":"fri_binius","log_n":{},"inv_log_rate":{},"num_fri_queries":{},"oracle_skip_arity":{},"proof_bytes":{},"commit":"{:?}","prove":"{:?}","verify":"{:?}"}}"#, 
//         args.log_n, args.inv_log_rate, args.num_fri_queries, args.oracle_skip_arity, proof_bytes, commit_time, prove_time, verify_time,
//     );
// }


use clap::Parser;
use rand::{SeedableRng, rngs::StdRng};
use std::time::Instant;
use microlotus::{
    field::{extension_field::ExtensionField, fermat::Fp257, tower::Tower16, field::Field}, 
    pcs::{fri_binius_new::{FRIBinius, verify_fri_binius_non_interactive}, ring_switching::{unpack_mle, lift_unpacked_mle_coeffs}, pcs_new::PCSProver},
    core::{transcript::ProverTranscript, utils::{inner_product, tensor_expand}, test_utils::random_mle},
    iopp::{rfc_prebuilt_table::RandomFoldableCode, merkle_tree::MerkleTreeKeccak},
};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(short, long, default_value_t = 14)]
    log_n: usize,
    #[arg(short, long, default_value_t = 1)]
    inv_log_rate: usize,
    #[arg(short, long, default_value_t = 100)]
    num_fri_queries: usize,
    #[arg(short, long, default_value = "fri_binius_proof.bin")]
    proof_file: String,
    #[arg(short, long, default_value_t = 1)]
    oracle_skip_arity: usize,
}

type F = Fp257;
type K = Tower16<F>;
type MT = MerkleTreeKeccak;

fn main() {
    let args = Args::parse();
    
    let seed = 0u64;
    let mut rng = StdRng::seed_from_u64(seed);

    // extension degree parameters
    let kappa = K::LOG_DEGREE;
    let packed_log_n = args.log_n - kappa;

    // packed mle
    let packed_mle = random_mle(&mut rng, packed_log_n);

    // eval point over the large field
    let eval_point = (0..args.log_n)
        .map(|_| K::random(&mut rng))
        .collect::<Vec<K>>();

    let eval_point_tensor = tensor_expand(&eval_point);
    let lifted_small_field_mle = lift_unpacked_mle_coeffs(&unpack_mle(&packed_mle));

    // expected eval of the small field mle at the full eval point
    let eval_claim = inner_product(&eval_point_tensor, &lifted_small_field_mle);

    // Create encoding scheme for FRI
    let encoding_scheme: RandomFoldableCode<K> =
        RandomFoldableCode::new(packed_log_n, args.inv_log_rate, &mut rng);

    // init a tracing profile guard if rust flag parallel is enabled
    #[cfg(feature = "profile")]
	let _guard = tracing_profile::init_tracing().unwrap();

    let mut pcs = FRIBinius::<F, K, MT>::new( // TODO: should this be outside of the commit span?
        args.log_n, args.inv_log_rate, args.num_fri_queries, args.oracle_skip_arity);

    pcs.set_eval_claim(eval_claim);
    pcs.set_eval_point(eval_point);
    pcs.set_mle(packed_mle.clone());

    let mut transcript: ProverTranscript<K> = ProverTranscript::new();

    // Commit
    let commit_start = Instant::now();
    pcs.commit(&packed_mle, &encoding_scheme, &mut transcript).unwrap();
    let commit_time = commit_start.elapsed();

    // prove
    let prove_start = Instant::now();
    pcs.prove(&encoding_scheme, &mut transcript).unwrap();
    let prove_time = prove_start.elapsed();

    let mut verifier_transcript = transcript.to_verifier();

    let proof_bytes = verifier_transcript.n_bytes();

    // write proof to a file
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    // verify
    let verify_start = Instant::now();
    
    let packed_mle_commit = 
        FRIBinius::<F, K, MT>::read_commitment(&mut verifier_transcript).unwrap();
    
    verify_fri_binius_non_interactive::<F, K, MT>(
        packed_mle_commit,
        &mut verifier_transcript, 
        &encoding_scheme, 
        args.oracle_skip_arity,
        args.num_fri_queries,
    ).unwrap();

    let verify_time = verify_start.elapsed();

    // print output as a jsonl
    println!(
        r#"{{"bench":"fri_binius","log_n":{},"inv_log_rate":{},"num_fri_queries":{},"oracle_skip_arity":{},"proof_bytes":{},"commit":"{:?}","prove":"{:?}","verify":"{:?}"}}"#, 
        args.log_n, args.inv_log_rate, args.num_fri_queries, args.oracle_skip_arity, proof_bytes, commit_time, prove_time, verify_time,
    );
}
