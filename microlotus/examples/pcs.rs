use clap::Parser;
use rand::{SeedableRng, rngs::StdRng};
use microlotus::{
    field::{extension_field::ExtensionField, fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},    
    pcs::{
        packed_basefold::{RingSwitchedPCS, verify_ring_switched_pcs_non_interactive},
        ring_switching::{large_to_small_field_mle, lift_small_to_large_field},
        pcs::PCSProver,
    },
    core::{
        transcript::ProverTranscript,
        utils::{inner_product, tensor_expand},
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
    #[arg(short, long, default_value = "pcs_proof.bin")]
    proof_file: String,
}

type F = FermatPrimeField;
type K = FermatTower<F>;
type MT = MerkleTreeKeccak;
fn main() {
    let args = Args::parse();
    println!(
        "ring switched pcs: MLE size: 2^{}, Inverse log rate: {}, num fri queries: {}", 
        args.log_n, args.inv_log_rate, args.num_fri_queries
    );
    
    let seed = 0u64;
    let mut rng = StdRng::seed_from_u64(seed);

    // extension degree parameters
    let kappa = K::LOG_DEGREE;
    let large_field_log_n = args.log_n - kappa;

    // packed mle
    let packed_mle = (0..(1 << large_field_log_n))
        .map(|_| K::random(&mut rng))
        .collect::<Vec<K>>();

    // eval point over the large field
    let eval_point = (0..args.log_n)
        .map(|_| K::random(&mut rng))
        .collect::<Vec<K>>();

    let eval_point_tensor = tensor_expand(&eval_point);
    let lifted_small_field_mle = lift_small_to_large_field(&large_to_small_field_mle(&packed_mle));

    // expected eval of the small field mle at the full eval point
    let eval_claim = inner_product(&eval_point_tensor, &lifted_small_field_mle);

    // Create encoding scheme for FRI
    let encoding_scheme: RandomFoldableCode<K> =
        RandomFoldableCode::new(large_field_log_n, args.inv_log_rate, &mut rng);

	let _guard = tracing_profile::init_tracing().unwrap();

    let _span = tracing::debug_span!("commit").entered();

    let mut transcript: ProverTranscript<K> = ProverTranscript::new(seed);
    
    let mut pcs = RingSwitchedPCS::<'_, F, K, MT>::new( // TODO: should this be outside of the commit span?
        packed_mle.clone(),
        eval_point,
        eval_claim,
        args.log_n,
        args.inv_log_rate,
        args.num_fri_queries,
        &encoding_scheme,
    );

    pcs.commit(&packed_mle, &encoding_scheme, &mut transcript).unwrap();
    
    drop(_span);

    // prove
    let _span = tracing::debug_span!("ring switched pcs prove").entered();
    let mut transcript: ProverTranscript<K> = ProverTranscript::new(seed);
    pcs.prove_non_interactive(&mut transcript).unwrap();
    drop(_span);

    let mut verifier_transcript = transcript.to_verifier();

    // write proof to a file
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    // verify
    let _span = tracing::debug_span!("ring switched pcs verify").entered();
    verify_ring_switched_pcs_non_interactive::<F, K, MT>(
        &mut verifier_transcript, &encoding_scheme, args.num_fri_queries).unwrap();
    drop(_span);
}
