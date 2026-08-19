use clap::Parser;
use flate2::{Compression, write::GzEncoder};
use microlotus::{
    core::{
        test_utils::random_mle,
        transcript::ProofTranscript,
        utils::{inner_product, tensor_expand},
    },
    field::{fermat::Fp257, field::Field, odd_prime_tower::OddPrimeTower16},
    iopp::{
        fri::oracle_skip_by_target_increment, merkle_tree::MerkleTreeKeccak,
        random_foldable_codes::RandomFoldableCode,
    },
    pcs::{
        basefold::{Basefold, verify_basefold},
        pcs::PCSProver,
    },
};
use rand::{SeedableRng, rngs::StdRng};
use std::{io::Write, time::Instant};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(short, long, default_value_t = 8)]
    log_n: usize,
    #[arg(short, long, default_value_t = 1)]
    inv_log_rate: usize,
    #[arg(short, long, default_value_t = 100)]
    num_fri_queries: usize,
    #[arg(short, long, default_value_t = 1)]
    oracle_skip_arity: usize,
}

type F = Fp257;
type K = OddPrimeTower16<F>;
type MT = MerkleTreeKeccak;

fn main() {
    let args = Args::parse();

    let mut rng = StdRng::seed_from_u64(0u64);

    let mle = random_mle(&mut rng, args.log_n);

    // eval point over the large field
    let eval_point = (0..args.log_n)
        .map(|_| K::random(&mut rng))
        .collect::<Vec<K>>();

    // expected eval of the small field mle at the full eval point
    let eval_point_tensor = tensor_expand(&eval_point);
    let eval_claim = inner_product(&eval_point_tensor, &mle);

    // Create encoding scheme for FRI
    let encoding_scheme: RandomFoldableCode<K> =
        RandomFoldableCode::new(args.log_n, args.inv_log_rate, &mut rng);

    let oracle_skipping_arities =
        oracle_skip_by_target_increment(args.log_n, args.oracle_skip_arity).unwrap();

    // init a tracing profile guard if rust flag parallel is enabled
    #[cfg(feature = "profile")]
    let _guard = tracing_profile::init_tracing().unwrap();

    let mut transcript = ProofTranscript::new();

    let mut basefold_prover = Basefold::<K, MT>::new(
        args.log_n,
        args.inv_log_rate,
        args.num_fri_queries,
        args.oracle_skip_arity,
    );

    // commit
    let commit_start = Instant::now();
    basefold_prover
        .commit(&mle, &encoding_scheme, &mut transcript)
        .unwrap();
    let expected_initial_commitment = basefold_prover.initial_commitment();
    let commit_time = commit_start.elapsed();

    basefold_prover.setup_sumcheck(eval_claim, mle, eval_point_tensor);

    // prove
    let prove_start = Instant::now();
    let proof = basefold_prover
        .prove(&encoding_scheme, &mut transcript)
        .unwrap();
    let prove_time = prove_start.elapsed();

    // get proof size
    let proof_bytes = bincode::serialize(&proof).unwrap();

    // zipped proof size
    let mut encoder = GzEncoder::new(Vec::new(), Compression::best());
    encoder.write_all(&proof_bytes).unwrap();
    let proof_bytes_len = proof_bytes.len();
    let proof_bytes_zipped = encoder.finish().unwrap().len();

    // verify basefold
    let verify_start = Instant::now();
    let mut verify_transcript = ProofTranscript::new();
    verify_basefold(
        &mut verify_transcript,
        &proof,
        &expected_initial_commitment,
        eval_claim,
        &eval_point,
        &encoding_scheme,
        args.log_n,
        args.inv_log_rate,
        &oracle_skipping_arities,
        args.num_fri_queries,
        true,
    );
    let verify_time = verify_start.elapsed();

    // print output as a jsonl
    println!(
        r#"{{"bench":"basefold","log_n":{},"inv_log_rate":{},"num_fri_queries":{},"oracle_skip_arity":{},"commit":"{:?}","prove":"{:?}","verify":"{:?}","proof_bytes":{},"proof_bytes_zipped":{}}}"#,
        args.log_n,
        args.inv_log_rate,
        args.num_fri_queries,
        args.oracle_skip_arity,
        commit_time,
        prove_time,
        verify_time,
        proof_bytes_len,
        proof_bytes_zipped,
    );
}
