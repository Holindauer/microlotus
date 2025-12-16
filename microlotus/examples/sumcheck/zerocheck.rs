
use clap::Parser;
use rand::{rngs::StdRng, SeedableRng};
use std::time::Instant;
use microlotus::{
    field::{field::Field, fermat::FermatPrimeField, fermat_tower::FermatTower},
    sumcheck::{zerocheck::{ZerocheckProver, verify_zerocheck_non_interactive_proof}, sumcheck::FoldDirection},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak, fri::DEFAULT_ORACLE_SKIP},
    core::{transcript::ProverTranscript, utils::{eq_r_eval, tensor_expand}, test_utils::random_mle},
    pcs::{ring_switching::lift_unpacked_mle_coeffs, basefold::{Basefold, verify_basefold_non_interactive_proof, check_fri_sumcheck_consistency}, pcs::PCSProver},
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
}

type MT = MerkleTreeKeccak;
type F = FermatPrimeField;
type K = FermatTower<F>;

const FOLD_DIRECTION: FoldDirection = FoldDirection::HighToLow;
const RFC_SEED: u64 = 0;

fn main() {
    let mut rng = StdRng::seed_from_u64(0u64);
    let args = Args::parse();

    // a * b - c = 0
    let a = random_mle::<F>(&mut rng, args.n_vars);
    let b = vec![F::ONE; 1 << args.n_vars];
    let c = a.clone();

    let a_lifted: Vec<K> = lift_unpacked_mle_coeffs(&a);
    let b_lifted: Vec<K> = lift_unpacked_mle_coeffs(&b);
    let c_lifted: Vec<K> = lift_unpacked_mle_coeffs(&c);

    // Sum the subfield composition
    let sum_composition = ZerocheckProver::<F, K>::sum_composition(&a, &b, &c);
    assert_eq!(sum_composition, F::ZERO);

    // zerocheck challenges over the extension field
    let zerocheck_challenges = (0..args.n_vars).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
    let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenges);

    // evaluating the composition at a random point will also be 0 if the
    // the composition truly evaluates to the zero polynomial
    let sum_zerocheck_composition = 
        ZerocheckProver::<F, K>::sum_zerocheck_composition(
            &a_lifted, &b_lifted, &c_lifted, &eq_zerocheck_challenge);

    assert_eq!(sum_zerocheck_composition, K::ZERO);

    let mut transcript = ProverTranscript::<K>::new(0u64);
    let encoding_scheme = RandomFoldableCode::new(args.inv_log_rate, RFC_SEED);

    // init a tracing profile guard if rust flag parallel is enabled
    #[cfg(feature = "profile")]
    let _guard = tracing_profile::init_tracing().unwrap();

    // Create zerocheck prover
    let zerocheck_prover = ZerocheckProver::new(
        a_lifted.clone(), 
        b_lifted.clone(), 
        c_lifted.clone(), 
        eq_zerocheck_challenge, 
        FOLD_DIRECTION, 
        sum_zerocheck_composition
    );

    let mut basefold_a_prover = Basefold::<K, MT>::new(args.n_vars, args.inv_log_rate, args.num_fri_queries, DEFAULT_ORACLE_SKIP);
    let mut basefold_b_prover = Basefold::<K, MT>::new(args.n_vars, args.inv_log_rate, args.num_fri_queries, DEFAULT_ORACLE_SKIP);
    let mut basefold_c_prover = Basefold::<K, MT>::new(args.n_vars, args.inv_log_rate, args.num_fri_queries, DEFAULT_ORACLE_SKIP);

    let commit_start = Instant::now();
    basefold_a_prover.commit(&a_lifted, &encoding_scheme, &mut transcript).unwrap();    
    basefold_b_prover.commit(&b_lifted, &encoding_scheme, &mut transcript).unwrap();    
    basefold_c_prover.commit(&c_lifted, &encoding_scheme, &mut transcript).unwrap();
    let commit_time = commit_start.elapsed();
    
    // Prove non-interactive zerocheck
    let prove_start = Instant::now();

    // prove the zerocheck protocol, reducing to eval claims a(r), b(r), c(r)
    let (final_msg, mut fold_challenges) = 
        zerocheck_prover.prove(&mut transcript).unwrap();

    // because we folded high to low, we need to reverse the challenges
    fold_challenges.reverse();
    let eval_point_tensor = tensor_expand(&fold_challenges);

    // prove openings
    basefold_a_prover.setup_sumcheck(final_msg[0], a_lifted, eval_point_tensor.clone());
    basefold_b_prover.setup_sumcheck(final_msg[1], b_lifted, eval_point_tensor.clone());
    basefold_c_prover.setup_sumcheck(final_msg[2], c_lifted, eval_point_tensor.clone());

    basefold_a_prover.prove(&mut transcript).unwrap();
    basefold_b_prover.prove(&mut transcript).unwrap();
    basefold_c_prover.prove(&mut transcript).unwrap();

    let prove_time = prove_start.elapsed();

    let mut verifier_transcript = transcript.to_verifier();

    // Save the proof to a file
    verifier_transcript.save_proof(
        &format!("zerocheck_{}_log_n.bin", args.n_vars)
    ).unwrap();

    // verify zerocheck
    let verify_start = Instant::now();

    // read commitments to a,b,c
    let a_commit = Basefold::<K, MT>::read_commitment(&mut verifier_transcript).unwrap();
    let b_commit = Basefold::<K, MT>::read_commitment(&mut verifier_transcript).unwrap();
    let c_commit = Basefold::<K, MT>::read_commitment(&mut verifier_transcript).unwrap();

    // verify the zerocheck protocol
    let (verified_final_msg, mut verified_zerocheck_fold_challenges) = 
        verify_zerocheck_non_interactive_proof(&mut verifier_transcript, args.n_vars).unwrap();

    // verify each basefold proof of the sumcheck reduction
    let (fri_final_oracle_a, sumcheck_final_claim_a, mut basefold_challenges_a) = verify_basefold_non_interactive_proof(
        verified_final_msg[0], 
        args.n_vars, 
        args.num_fri_queries, 
        DEFAULT_ORACLE_SKIP,
        &encoding_scheme, 
        &mut verifier_transcript,
        a_commit,
    );

    let (fri_final_oracle_b, sumcheck_final_claim_b, mut basefold_challenges_b) = verify_basefold_non_interactive_proof(
        verified_final_msg[1], 
        args.n_vars, 
        args.num_fri_queries, 
        DEFAULT_ORACLE_SKIP,
        &encoding_scheme, 
        &mut verifier_transcript,
        b_commit,
    );

    let (fri_final_oracle_c, sumcheck_final_claim_c, mut basefold_challenges_c) = verify_basefold_non_interactive_proof(
        verified_final_msg[2], 
        args.n_vars, 
        args.num_fri_queries, 
        DEFAULT_ORACLE_SKIP,
        &encoding_scheme, 
        &mut verifier_transcript,
        c_commit,
    );

    // because we folded high to low, we need to reverse the challenges
    verified_zerocheck_fold_challenges.reverse(); 

    // verify basefold a sumcheck/fri consistency
    basefold_challenges_a.reverse();
    check_fri_sumcheck_consistency(
        fri_final_oracle_a, 
        sumcheck_final_claim_a, 
        eq_r_eval(&verified_zerocheck_fold_challenges, &basefold_challenges_a)
    );
    
    // verify basefold b sumcheck/fri consistency
    basefold_challenges_b.reverse();
    check_fri_sumcheck_consistency(
        fri_final_oracle_b, 
        sumcheck_final_claim_b, 
        eq_r_eval(&verified_zerocheck_fold_challenges, &basefold_challenges_b)
    );
    
    // verify basefold c sumcheck/fri consistency    
    basefold_challenges_c.reverse();
    check_fri_sumcheck_consistency(
        fri_final_oracle_c, 
        sumcheck_final_claim_c, 
        eq_r_eval(&verified_zerocheck_fold_challenges, &basefold_challenges_c)
    );

    let verify_time = verify_start.elapsed();

    // print output as a jsonl
    println!(
        r#"{{"bench":"zerocheck","n_vars":{},"inv_log_rate":{},"num_fri_queries":{},"commit":"{:?}","prove":"{:?}","verify":"{:?}"}}"#, 
        args.n_vars, args.inv_log_rate, args.num_fri_queries, commit_time, prove_time, verify_time,
    );
}