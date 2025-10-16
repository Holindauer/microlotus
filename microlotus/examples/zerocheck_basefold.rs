
use clap::Parser;
use rand::{rngs::StdRng, SeedableRng};
use microlotus::{
    field::{field::Field, fermat::FermatPrimeField, fermat_tower::FermatTower},
    utils::{eq_r_eval, random_mle, tensor_expand},
    sumcheck::{
        zerocheck::{ZerocheckProver, verify_zerocheck_non_interactive_proof},
        sumcheck::FoldDirection,
    },
    merkle_tree::MerkleTreeKeccak,
    random_foldable_code::RandomFoldableCode,
    transcript::ProverTranscript,
    pcs::{
        packed_basefold::lift_small_to_large_field,
        // basefold::{Basefold, BasefoldProver, verify_basefold_non_interactive_proof, check_fri_sumcheck_consistency},
        pcs::PCSProver,
    },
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
    #[arg(short, long, default_value = "zerocheck_basefold_proof.bin")]
    proof_file: String,
}

type MT = MerkleTreeKeccak;
type F = FermatPrimeField;
type K = FermatTower<F>;

const FOLD_DIRECTION: FoldDirection = FoldDirection::HighToLow;

fn main() {
    // let args = Args::parse();
    // println!(
    //     "zerocheck with basefold: MLE size: 2^{}, Inverse log rate: {}, num fri queries: {}", 
    //     args.n_vars, args.inv_log_rate, args.num_fri_queries
    // );

    // let mut rng = StdRng::seed_from_u64(0u64);

    // // a * b - c = 0
    // let a = random_mle::<F>(&mut rng, args.n_vars);
    // let b = vec![F::ONE; 1 << args.n_vars];
    // let c = a.clone();

    // let a_lifted: Vec<K> = lift_small_to_large_field(&a);
    // let b_lifted: Vec<K> = lift_small_to_large_field(&b);
    // let c_lifted: Vec<K> = lift_small_to_large_field(&c);

    // // Sum the subfield composition
    // let sum_composition = ZerocheckProver::<F, K>::sum_composition(&a, &b, &c);

    // assert_eq!(sum_composition, F::ZERO);

    // // zerocheck challenges over the extension field
    // let zerocheck_challenges = (0..args.n_vars).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
    // let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenges);

    // // evaluating the composition at a random point will also be 0 if the
    // // the composition truly evaluates to the zero polynomial
    // let sum_zerocheck_composition = 
    //     ZerocheckProver::<F, K>::sum_zerocheck_composition(
    //         &a_lifted, &b_lifted, &c_lifted, &eq_zerocheck_challenge);

    // assert_eq!(sum_zerocheck_composition, K::ZERO);

    // let mut transcript = ProverTranscript::<K>::new(0u64);

    // let encoding_scheme = RandomFoldableCode::new(args.n_vars, args.inv_log_rate, &mut rng);

    // // initialize tracing
    // let _guard = tracing_profile::init_tracing().unwrap();

    // // Create zerocheck prover
    // let _span = tracing::debug_span!("zerocheck init").entered();
    // let prover = ZerocheckProver::new(
    //     a_lifted.clone(), 
    //     b_lifted.clone(), // ! TODO: Commit first? yes. Though, these clones are still necessary since zerocheck and basefold both need ownership to fold. This is an aspect of the sequential nature of the protocol.
    //     c_lifted.clone(), 
    //     eq_zerocheck_challenge, 
    //     FOLD_DIRECTION, 
    //     sum_zerocheck_composition
    // );
    // drop(_span);

    // // Prove non-interactive zerocheck
    // let _span = tracing::debug_span!("zerocheck prove").entered();

    // // prove the zerocheck protocol, reducing to eval claims a(r), b(r), c(r)
    // let (final_msg, mut fold_challenges) = 
    //     prover.prove_non_interactive(&mut transcript).unwrap();

    // // because we folded high to low, we need to reverse the challenges
    // fold_challenges.reverse();
    // let eval_point_tensor = tensor_expand(&fold_challenges);

    // // prove a opening
    // let mut basefold_a_prover = Basefold::<'_, K, MT>::commit(
    //     &a_lifted, 
    //     args.n_vars, 
    //     args.inv_log_rate, 
    //     &encoding_scheme, 
    //     &mut transcript, 
    //     args.num_fri_queries,
    // );
    // basefold_a_prover.set_eval_claim(final_msg[0], a_lifted, eval_point_tensor.clone());
    // basefold_a_prover.prove_non_interactive(&mut transcript).unwrap();

    // // prove b opening
    // let mut basefold_b_prover = Basefold::<'_, K, MT>::commit(
    //     &b_lifted, 
    //     args.n_vars, 
    //     args.inv_log_rate, 
    //     &encoding_scheme, 
    //     &mut transcript, 
    //     args.num_fri_queries,
    // );
    // basefold_b_prover.set_eval_claim(final_msg[1], b_lifted, eval_point_tensor.clone());
    // basefold_b_prover.prove_non_interactive(&mut transcript).unwrap();

    // // prove c opening
    // let mut basefold_c_prover = Basefold::<'_, K, MT>::commit(
    //     &c_lifted, 
    //     args.n_vars, 
    //     args.inv_log_rate, 
    //     &encoding_scheme, 
    //     &mut transcript, 
    //     args.num_fri_queries,
    // );
    // basefold_c_prover.set_eval_claim(final_msg[2], c_lifted, eval_point_tensor.clone());
    // basefold_c_prover.prove_non_interactive(&mut transcript).unwrap();
    // drop(_span);

    // let mut verifier_transcript = transcript.to_verifier();

    // // Save the proof to a file
    // verifier_transcript.save_proof(&args.proof_file).unwrap();

    // // verify zerocheck
    // let _span = tracing::debug_span!("zerocheck verify").entered();

    // // verify the zerocheck protocol
    // let (verified_final_msg, mut verified_zerocheck_fold_challenges) = 
    //     verify_zerocheck_non_interactive_proof(&mut verifier_transcript, args.n_vars).unwrap();

    // // verify each basefold proof of the sumcheck reduction
    // let (fri_final_oracle_a, sumcheck_final_claim_a, mut basefold_challenges_a) = verify_basefold_non_interactive_proof(
    //     verified_final_msg[0], 
    //     args.n_vars, 
    //     args.num_fri_queries, 
    //     &encoding_scheme, 
    //     &mut verifier_transcript,
    // );
    // let (fri_final_oracle_b, sumcheck_final_claim_b, mut basefold_challenges_b) = verify_basefold_non_interactive_proof(
    //     verified_final_msg[1], 
    //     args.n_vars, 
    //     args.num_fri_queries, 
    //     &encoding_scheme, 
    //     &mut verifier_transcript,
    // );
    // let (fri_final_oracle_c, sumcheck_final_claim_c, mut basefold_challenges_c) = verify_basefold_non_interactive_proof(
    //     verified_final_msg[2], 
    //     args.n_vars, 
    //     args.num_fri_queries, 
    //     &encoding_scheme, 
    //     &mut verifier_transcript,
    // );

    // // because we folded high to low, we need to reverse the challenges
    // verified_zerocheck_fold_challenges.reverse(); 

    // // verify basefold a sumcheck/fri consistency
    // basefold_challenges_a.reverse();
    // check_fri_sumcheck_consistency(
    //     fri_final_oracle_a, 
    //     sumcheck_final_claim_a, 
    //     eq_r_eval(&verified_zerocheck_fold_challenges, &basefold_challenges_a)
    // );
    
    // // verify basefold b sumcheck/fri consistency
    // basefold_challenges_b.reverse();
    // check_fri_sumcheck_consistency(
    //     fri_final_oracle_b, 
    //     sumcheck_final_claim_b, 
    //     eq_r_eval(&verified_zerocheck_fold_challenges, &basefold_challenges_b)
    // );
    
    // // verify basefold c sumcheck/fri consistency    
    // basefold_challenges_c.reverse();
    // check_fri_sumcheck_consistency(
    //     fri_final_oracle_c, 
    //     sumcheck_final_claim_c, 
    //     eq_r_eval(&verified_zerocheck_fold_challenges, &basefold_challenges_c)
    // );

    // drop(_span);
}