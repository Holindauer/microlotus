use clap::Parser;
use microlotus::{
    field::{field::Field, fermat::FermatPrimeField, fermat_tower::FermatTower},
    sumcheck::{
        interleaved_zerocheck_fri_multilinear::{
            BatchedInterleavedZerocheckProver, 
            verify_interleaved_zerocheck_fri_non_interactive_batched_proof
        },
        sumcheck::FoldDirection,
    },
    iopp::{
        random_foldable_code::RandomFoldableCode,
        merkle_tree::MerkleTreeKeccak,
    },
    core::{
        transcript::ProverTranscript,
        utils::{random_mle, tensor_expand},
    },
    pcs::packed_basefold::lift_small_to_large_field,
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

fn main() {
    let args = Args::parse();
    println!(
        "batched interleaved zerocheck fri: MLE size: 2^{}, Inverse log rate: {}, num fri queries: {}", 
        args.n_vars, args.inv_log_rate, args.num_fri_queries
    );

    let seed = 0u64;
    let mut rng = StdRng::seed_from_u64(0);

    // a * b - c = 0
    let a = random_mle::<F>(&mut rng, args.n_vars);
    let b = vec![F::ONE; 1 << args.n_vars];
    let c = a.clone();

    let a_lifted: Vec<K> = lift_small_to_large_field(&a);
    let b_lifted: Vec<K> = lift_small_to_large_field(&b);
    let c_lifted: Vec<K> = lift_small_to_large_field(&c);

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

    let mut transcript = ProverTranscript::<K>::new(seed);

    let encoding_scheme = RandomFoldableCode::new(args.n_vars + 2, args.inv_log_rate, &mut rng);

    // initialize tracing
	let _guard = tracing_profile::init_tracing().unwrap();

    let _span = tracing::debug_span!("commit").entered();
    let mut prover: BatchedInterleavedZerocheckProver<'_, F, K, MT> = BatchedInterleavedZerocheckProver::new(
        a_lifted, 
        b_lifted, 
        c_lifted, 
        FOLD_DIRECTION,
        args.num_fri_queries, 
        args.inv_log_rate, 
        &encoding_scheme, 
        &mut transcript
    );
    drop(_span);

    let _span = tracing::debug_span!("prove").entered();
    prover.prove_non_interactive(&mut transcript).unwrap();
    drop(_span);

    let mut verifier_transcript = transcript.to_verifier();

    // write proof to a file
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    // verify
    let _span = tracing::debug_span!("verify").entered();
    verify_interleaved_zerocheck_fri_non_interactive_batched_proof(
        &mut verifier_transcript,
        encoding_scheme,
        args.num_fri_queries,
        args.n_vars
    );
    drop(_span);
}