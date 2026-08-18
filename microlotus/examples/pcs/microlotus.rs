use clap::Parser;
use flate2::{Compression, write::GzEncoder};
use microlotus::{
    core::{
        test_utils::random_mle,
        transcript::ProofTranscript,
        utils::{inner_product, tensor_expand},
    },
    field::{
        extension_field::ExtensionField, fermat::Fp257, field::Field,
        odd_prime_tower::OddPrimeTower16,
    },
    iopp::{merkle_tree::MerkleTreeKeccak, random_foldable_codes::RandomFoldableCode},
    pcs::{
        microlotus::{Microlotus, verify_microlotus},
        pcs::PCSProver,
        ring_switching::{lift_unpacked_mle_coeffs, unpack_mle},
    },
};
use rand::{SeedableRng, rngs::StdRng};
use std::{io::Write, time::Instant};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(short, long, default_value_t = 14)]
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

    let mut pcs = Microlotus::<F, K, MT>::new(
        args.log_n,
        args.inv_log_rate,
        args.num_fri_queries,
        args.oracle_skip_arity,
    );

    pcs.set_eval_claim(eval_claim);
    pcs.set_eval_point(eval_point.clone());
    pcs.set_mle(packed_mle.clone());

    let mut transcript = ProofTranscript::new();

    // Commit
    let commit_start = Instant::now();
    pcs.commit(&packed_mle, &encoding_scheme, &mut transcript)
        .unwrap();
    let expected_initial_commitment = pcs.initial_commitment();
    let commit_time = commit_start.elapsed();

    // prove
    let prove_start = Instant::now();
    let proof = pcs.prove(&encoding_scheme, &mut transcript).unwrap();
    let prove_time = prove_start.elapsed();

    // proof size
    let proof_bytes = bincode::serialize(&proof).unwrap();

    // zipped proof size
    let mut encoder = GzEncoder::new(Vec::new(), Compression::best());
    encoder.write_all(&proof_bytes).unwrap();
    let proof_bytes_len = proof_bytes.len();
    let proof_bytes_zipped = encoder.finish().unwrap().len();

    // verify
    let verify_start = Instant::now();
    let mut verify_transcript = ProofTranscript::new();
    verify_microlotus::<F, K, MT>(
        &mut verify_transcript,
        &proof,
        &expected_initial_commitment,
        eval_claim,
        &eval_point,
        &encoding_scheme,
        args.log_n,
        args.inv_log_rate,
        args.oracle_skip_arity,
        args.num_fri_queries,
        true,
    );
    let verify_time = verify_start.elapsed();

    // print output as a jsonl
    println!(
        r#"{{"bench":"microlotus","log_n":{},"inv_log_rate":{},"num_fri_queries":{},"oracle_skip_arity":{},"commit":"{:?}","prove":"{:?}","verify":"{:?}","proof_bytes":{},"proof_bytes_zipped":{}}}"#,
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
