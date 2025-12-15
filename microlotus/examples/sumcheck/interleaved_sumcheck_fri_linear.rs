use clap::Parser;
use std::time::Instant;
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower},
    sumcheck::{interleaved_sumcheck_fri_linear::{BatchedInterleavedSumcheckProver, verify_interleaved_sumcheck_fri_batched}, sumcheck::FoldDirection},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak, fri::DEFAULT_ORACLE_SKIP},
    core::{transcript::ProverTranscript, test_utils::random_mle},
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
    #[arg(short, long, default_value = "interleaved_sumcheck_fri_batched_proof.bin")]
    proof_file: String,
}

type MT = MerkleTreeKeccak;
type F = FermatPrimeField;
type K = FermatTower<F>;

const RFC_SEED: u64 = 0;

fn main() {
    let args = Args::parse();

    let mut rng = StdRng::seed_from_u64(0);

    let q = random_mle::<K>(&mut rng, args.n_vars);
    let p = random_mle::<K>(&mut rng, args.n_vars);

    let claim = BatchedInterleavedSumcheckProver::<F, K, MT>::sum_composition(&p, &q);

    let mut prover_transcript = ProverTranscript::<K>::new(0);

    // encoding scheme for the r(x, z) commitment, which is +1 variable more than p and q
    let encoding_scheme = RandomFoldableCode::new(args.inv_log_rate, RFC_SEED);

    #[cfg(feature = "profile")]
	let _guard = tracing_profile::init_tracing().unwrap();

    // commit
    let commit_start = Instant::now();
    let mut prover: BatchedInterleavedSumcheckProver<F, K, MT> = BatchedInterleavedSumcheckProver::new(
        q, 
        p, 
        claim,
        FoldDirection::HighToLow, 
        args.num_fri_queries, 
        DEFAULT_ORACLE_SKIP,
        args.inv_log_rate, 
        &encoding_scheme, 
        &mut prover_transcript
    );
    let commit_time = commit_start.elapsed();

    // prove
    let prove_start = Instant::now();
    prover.prove(&mut prover_transcript).unwrap();
    let prove_time = prove_start.elapsed();

    let mut verifier_transcript = prover_transcript.to_verifier();

    // write proof to a file
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    // verify
    let verify_start = Instant::now();
    verify_interleaved_sumcheck_fri_batched::<F, K>(
        &mut verifier_transcript, 
        encoding_scheme, 
        args.num_fri_queries, 
        DEFAULT_ORACLE_SKIP,
        args.n_vars
    );
    let verify_time = verify_start.elapsed();

    // print output as a jsonl
    println!(
        r#"{{"bench":"interleaved_sumcheck_fri_linear","n_vars":{},"inv_log_rate":{},"num_fri_queries":{},"commit":"{:?}","prove":"{:?}","verify":"{:?}"}}"#, 
        args.n_vars, args.inv_log_rate, args.num_fri_queries, commit_time, prove_time, verify_time,
    );
}