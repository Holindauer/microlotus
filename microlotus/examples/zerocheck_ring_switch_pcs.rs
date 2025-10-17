use clap::Parser;
use rand::{rngs::StdRng, SeedableRng};
use microlotus::{
    field::{field::Field, fermat::FermatPrimeField, fermat_tower::FermatTower, extension_field::ExtensionField},
    sumcheck::zerocheck::{ZerocheckProver, verify_zerocheck_non_interactive_proof},
    sumcheck::sumcheck::FoldDirection,
    core::{transcript::ProverTranscript, utils::tensor_expand, test_utils::random_mle},
    pcs::{ring_switched_basefold::{RingSwitchedBasefold, verify_ring_switched_pcs_non_interactive}, ring_switching::{large_to_small_field_mle, lift_small_to_large_field}, pcs::PCSProver},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak},
};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(short = 'v', long, default_value_t = 14)]
    n_vars: usize,
    #[arg(short, long, default_value_t = 10)]
    num_fri_queries: usize,
    #[arg(short, long, default_value_t = 1)]
    inv_log_rate: usize,
    #[arg(short, long, default_value = "zerocheck_ring_switch_pcs_proof.bin")]
    proof_file: String,
}

type F = FermatPrimeField;
type K = FermatTower<F>;
type MT = MerkleTreeKeccak;

const FOLD_DIRECTION: FoldDirection = FoldDirection::HighToLow;

fn main() {
    // let args = Args::parse();
    // println!(
    //     "zerocheck with ring switched pcs: MLE size: 2^{}, Inverse log rate: {}, num fri queries: {}", 
    //     args.n_vars, args.inv_log_rate, args.num_fri_queries
    // );

    // let mut rng = StdRng::seed_from_u64(0u64);

    // let packed_log_n = args.n_vars - K::LOG_DEGREE;

    // // packed a * b - c = 0
    // let a_packed: Vec<K> = random_mle::<K>(&mut rng, packed_log_n);
    // let b_packed: Vec<K> = vec![K::all_ones(); 1 << packed_log_n];
    // let c_packed: Vec<K> = a_packed.clone();

    // // unpacked a * b - c = 0
    // let a_unpacked: Vec<F> = large_to_small_field_mle(&a_packed);
    // let b_unpacked: Vec<F> = large_to_small_field_mle(&b_packed);
    // let c_unpacked: Vec<F> = large_to_small_field_mle(&c_packed);

    // // lift to the extension field for the zerocheck
    // let a_unpacked_lifted: Vec<K> = lift_small_to_large_field(&a_unpacked);
    // let b_unpacked_lifted: Vec<K> = lift_small_to_large_field(&b_unpacked);
    // let c_unpacked_lifted: Vec<K> = lift_small_to_large_field(&c_unpacked);

    // // subfield composition is zero over all points in the domain
    // let sum_composition = ZerocheckProver::<F, K>::sum_composition(
    //     &a_unpacked, &b_unpacked, &c_unpacked);

    // assert_eq!(sum_composition, F::ZERO);

    // // zerocheck challenges over the extension field
    // let zerocheck_challenges: Vec<K> = (0..args.n_vars).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
    // let eq_zerocheck_challenge: Vec<K> = tensor_expand(&zerocheck_challenges);

    // // evaluating the composition at a random point will also be 0 if the
    // // the composition truly evaluates to the zero polynomial
    // let sum_zerocheck_composition = 
    //     ZerocheckProver::<F, K>::sum_zerocheck_composition(
    //         &a_unpacked_lifted, 
    //         &b_unpacked_lifted, 
    //         &c_unpacked_lifted, 
    //         &eq_zerocheck_challenge
    //     );

    // assert_eq!(sum_zerocheck_composition, K::ZERO);

    // let mut prover_transcript = ProverTranscript::<K>::new(0u64);

    // // random foldable code w/ max log n for the packed context
    // let encoding_scheme = RandomFoldableCode::new(packed_log_n, args.inv_log_rate, &mut rng);

    // // initialize tracing
    // let _guard = tracing_profile::init_tracing().unwrap();

    // // Create zerocheck prover over the extension field with the lifted unpacked composition
    // let _span = tracing::debug_span!("zerocheck w/ rs pcs init").entered();
    // let prover = ZerocheckProver::<F, K>::new(
    //     a_unpacked_lifted, 
    //     b_unpacked_lifted, 
    //     c_unpacked_lifted, 
    //     eq_zerocheck_challenge, 
    //     FOLD_DIRECTION, 
    //     sum_zerocheck_composition
    // );
    // drop(_span);

    // // Prove non-interactive zerocheck
    // let _span = tracing::debug_span!("zerocheck w/ rs pcs prove").entered();

    // // zerocheck prove,
    // let (final_msg, mut fold_challenges) = 
    //     prover.prove_non_interactive(&mut prover_transcript).unwrap();

    // // because we folded high to low, we need to reverse the challenges
    // fold_challenges.reverse();

    // // prove reductions...
    // let mut pcs_prover_a = RingSwitchedBasefold::<'_, F, K, MT>::new(
    //     a_packed.clone(),
    //     fold_challenges.clone(),
    //     final_msg[0],
    //     args.n_vars,
    //     args.inv_log_rate,
    //     args.num_fri_queries,
    // );
    // pcs_prover_a.commit(&a_packed, &encoding_scheme, &mut prover_transcript).unwrap();
    // pcs_prover_a.prove_non_interactive(&mut prover_transcript).unwrap();

    // let mut pcs_prover_b = RingSwitchedBasefold::<'_, F, K, MT>::new(
    //     b_packed.clone(),
    //     fold_challenges.clone(),
    //     final_msg[1],
    //     args.n_vars,
    //     args.inv_log_rate,
    //     args.num_fri_queries,
    // );
    // pcs_prover_b.commit(&b_packed, &encoding_scheme, &mut prover_transcript).unwrap();
    // pcs_prover_b.prove_non_interactive(&mut prover_transcript).unwrap();

    // let mut pcs_prover_c = RingSwitchedBasefold::<'_, F, K, MT>::new(
    //     c_packed.clone(),
    //     fold_challenges,
    //     final_msg[2],
    //     args.n_vars,
    //     args.inv_log_rate,
    //     args.num_fri_queries,
    // );
    // pcs_prover_c.commit(&c_packed, &encoding_scheme, &mut prover_transcript).unwrap();
    // pcs_prover_c.prove_non_interactive(&mut prover_transcript).unwrap();

    // drop(_span);

    // let mut verifier_transcript = prover_transcript.to_verifier();

    // // Save the proof to a file
    // verifier_transcript.save_proof(&args.proof_file).unwrap();

    // // verify zerocheck
    // let _span = tracing::debug_span!("zerocheck w/ rs pcs verify").entered();
    
    // // verify the zerocheck protocol
    // let _ = verify_zerocheck_non_interactive_proof(
    //     &mut verifier_transcript, args.n_vars).unwrap();

    // // verify each pcs proof 
    // verify_ring_switched_pcs_non_interactive::<F, K, MT>(
    //     &mut verifier_transcript, 
    //     &encoding_scheme, 
    //     args.num_fri_queries
    // ).unwrap();

    // verify_ring_switched_pcs_non_interactive::<F, K, MT>(
    //     &mut verifier_transcript, 
    //     &encoding_scheme, 
    //     args.num_fri_queries
    // ).unwrap();

    // verify_ring_switched_pcs_non_interactive::<F, K, MT>(
    //     &mut verifier_transcript, 
    //     &encoding_scheme, 
    //     args.num_fri_queries
    // ).unwrap();
}