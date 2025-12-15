use clap::Parser;
use std::time::Instant;
use microlotus::{
    field::{field::Field, fermat::FermatPrimeField, fermat_tower::FermatTower},
    sumcheck::{interleaved_zerocheck_fri_multilinear::{BatchedInterleavedZerocheckProver, verify_interleaved_zerocheck_fri_non_interactive_batched_proof}, sumcheck::FoldDirection},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak, fri::DEFAULT_ORACLE_SKIP},
    core::{transcript::ProverTranscript, utils::tensor_expand, test_utils::random_mle},
    pcs::ring_switching::lift_unpacked_mle_coeffs,
};
use rand::{rngs::StdRng, SeedableRng};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(short = 'v', long, default_value_t = 14)]
    n_vars: usize,
    #[arg(short, long, default_value_t = 10)]
    num_fri_queries: usize,
    #[arg(short, long, default_value_t = 1)]
    inv_log_rate: usize,
    #[arg(short, long, default_value = "interleaved_zerocheck_fri_batched_proof.bin")]
    proof_file: String,
}

type MT = MerkleTreeKeccak;
type F = FermatPrimeField;
type K = FermatTower<F>;

const FOLD_DIRECTION: FoldDirection = FoldDirection::HighToLow;
const RFC_SEED: u64 = 0;

fn main() {
    let args = Args::parse();

    let mut rng = StdRng::seed_from_u64(0u64);

    // a * b - c = 0
    let a = random_mle::<F>(&mut rng, args.n_vars);
    let b = vec![F::ONE; 1 << args.n_vars];
    let c = a.clone();

    let a_lifted: Vec<K> = lift_unpacked_mle_coeffs(&a);
    let b_lifted: Vec<K> = lift_unpacked_mle_coeffs(&b);
    let c_lifted: Vec<K> = lift_unpacked_mle_coeffs(&c);

    let sum_composition = BatchedInterleavedZerocheckProver::<F, K, MT>::sum_composition(&a, &b, &c);

    // subfield composition is zero over all points in the domain
    assert_eq!(sum_composition, F::ZERO);

    // zerocheck challenges over the extension field
    let zerocheck_challenges = (0..args.n_vars).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
    let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenges);

    // evaluating the composition at a random point will also be 0 if the
    // the composition truly evaluates to the zero polynomial
    let sum_zerocheck_composition = 
        BatchedInterleavedZerocheckProver::<F, K, MT>::sum_zerocheck_composition(
            &a_lifted, &b_lifted, &c_lifted, &eq_zerocheck_challenge);

    assert_eq!(sum_zerocheck_composition, K::ZERO);

    let mut transcript = ProverTranscript::<K>::new(0u64);

    let encoding_scheme = RandomFoldableCode::new(args.inv_log_rate, RFC_SEED);

    #[cfg(feature = "profile")]
	let _guard = tracing_profile::init_tracing().unwrap();

    let commit_start = Instant::now();
    let mut prover: BatchedInterleavedZerocheckProver<F, K, MT> = BatchedInterleavedZerocheckProver::new(
        a_lifted, 
        b_lifted, 
        c_lifted, 
        FOLD_DIRECTION,
        args.num_fri_queries, 
        DEFAULT_ORACLE_SKIP,
        args.inv_log_rate, 
        &encoding_scheme, 
        &mut transcript
    );
    let commit_time = commit_start.elapsed();

    let prove_start = Instant::now();
    prover.prove(&mut transcript).unwrap();
    let prove_time = prove_start.elapsed();

    let mut verifier_transcript = transcript.to_verifier();

    // write proof to a file
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    // verify
    let verify_start = Instant::now();
    verify_interleaved_zerocheck_fri_non_interactive_batched_proof(
        &mut verifier_transcript,
        encoding_scheme,
        args.num_fri_queries,
        DEFAULT_ORACLE_SKIP,
        args.n_vars
    );
    let verify_time = verify_start.elapsed();

    // print output as a jsonl
    println!(
        r#"{{"bench":"interleaved_zerocheck_fri_multilinear","n_vars":{},"inv_log_rate":{},"num_fri_queries":{},"commit":"{:?}","prove":"{:?}","verify":"{:?}"}}"#, 
        args.n_vars, args.inv_log_rate, args.num_fri_queries, commit_time, prove_time, verify_time,
    );
}