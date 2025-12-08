use clap::Parser;
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak, fri::DEFAULT_ORACLE_SKIP},
    snark::{
        speedy_spartan::{SpeedySpartanProver, PCSBatchingStrategy}, 
        speedy_spartan_basefold::SpeedySpartanBasefold,
        speedy_spartan_fri_binius::SpeedySpartanFRIBinius, 
        preprocessor::{preprocess_circuit_fri_binius, preprocess_circuit_basefold, PreprocessedCircuit}, 
    },
    compiler::circuit::{Circuit, example_circuit_log_k_valid},
    pcs::{
        ring_switching::{lift_unpacked_mle_coeffs, pack_mle}, 
        fri_binius::FRIBinius, 
        basefold::Basefold,
        batched_fri_binius::BatchedFRIBinius,
        batched_basefold::BatchedBasefold
    }
};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(long, default_value_t = 1)]
    inv_log_rate: usize,
    #[arg(long, default_value_t = 10)]
    num_fri_queries: usize,
    #[arg(long, default_value = "snark_proof.bin")]
    proof_file: String,
    #[arg(long, default_value_t = 3)]
    shout_d: usize,
    #[arg(long, default_value_t = 9)]
    log_n_gates: usize,
    #[arg(long, default_value = "fri_binius")]   // or "basefold"
    pcs: String,
    #[arg(long, default_value = "batch_open")] // or "multi_open"
    pcs_batching_strategy: String,
}

type F = FermatPrimeField;
type K = FermatTower<F>;
type MT = MerkleTreeKeccak;

const RFC_SEED: u64 = 0;

fn prove_and_verify_fri_binius(args: Args) {
    let _guard = tracing_profile::init_tracing().unwrap();

    println!("speedy spartan w/ fri-binius pcs, shout_d={}, log_n_gates={}", args.shout_d, args.log_n_gates);

    let compiled_circuit: Circuit<F, K> = example_circuit_log_k_valid::<F, K>(args.log_n_gates);

    let witness_lifted = lift_unpacked_mle_coeffs(&compiled_circuit.z);
    let witness_packed = pack_mle(&compiled_circuit.z);

    let encoding_scheme = RandomFoldableCode::new(args.inv_log_rate, RFC_SEED);

    let batching_strategy = match args.pcs_batching_strategy.as_str() {
        "batch_open" => PCSBatchingStrategy::BatchedOpen,
        "multi_open" => PCSBatchingStrategy::MultiOpen,
        _ => panic!(),
    };

    let _span = tracing::debug_span!("preprocess").entered();
    let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>> = 
        preprocess_circuit_fri_binius::<F, K, MT, FRIBinius<F, K, MT>>(
            compiled_circuit.clone(), 
            args.inv_log_rate, 
            args.num_fri_queries, 
            DEFAULT_ORACLE_SKIP,
            args.shout_d,
            batching_strategy,
            &encoding_scheme
        ).unwrap();
    drop(_span);

    // Commit to witness
    let _span = tracing::debug_span!("commit").entered();
    let prover = 
    SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::commit(
            witness_packed,
            args.inv_log_rate, 
            &encoding_scheme,
            &mut preprocessed_circuit.transcript,
            args.num_fri_queries,
            DEFAULT_ORACLE_SKIP
        );
    drop(_span);

    // Prove
    let _span = tracing::debug_span!("proof gen").entered();
    let mut verifier_transcript = 
        SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::prove(
            preprocessed_circuit.clone(),
            &witness_lifted,
            prover.fri_binius_witness,
        ).unwrap();
    drop(_span);

    // save proof to file
    let proof_fname = format!(
        "snark_shout_d_{}_log_n_gates_{}_batch_strategy_{}_fri_binius_proof.bin", 
        args.shout_d, args.log_n_gates, args.pcs_batching_strategy
    );
    verifier_transcript.save_proof(&proof_fname).unwrap();

    // Verify
    let _span = tracing::debug_span!("verify").entered();
    SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::verify(
        preprocessed_circuit,
        &mut verifier_transcript, 
        args.num_fri_queries,   
        DEFAULT_ORACLE_SKIP,
        &encoding_scheme,
    ).unwrap();
    drop(_span);
}

fn prove_and_verify_basefold(args: Args) {
    let _guard = tracing_profile::init_tracing().unwrap();

    println!("speedy spartan w/ basefold pcs, shout_d={}, log_n_gates={}", args.shout_d, args.log_n_gates);

    let compiled_circuit: Circuit<F, K> = example_circuit_log_k_valid::<F, K>(args.log_n_gates);

    let witness_lifted = lift_unpacked_mle_coeffs(&compiled_circuit.z);

    let encoding_scheme = RandomFoldableCode::new(args.inv_log_rate, RFC_SEED);

    let batching_strategy = match args.pcs_batching_strategy.as_str() {
        "batch_open" => PCSBatchingStrategy::BatchedOpen,
        "multi_open" => PCSBatchingStrategy::MultiOpen,
        _ => panic!(),
    };

    let _span = tracing::debug_span!("preprocess").entered();
    let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>> = 
        preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(
            compiled_circuit.clone(), 
            args.inv_log_rate, 
            args.num_fri_queries, 
            DEFAULT_ORACLE_SKIP,
            args.shout_d,
            batching_strategy,
            &encoding_scheme
        ).unwrap();
    drop(_span);

    // Commit to witness
    let _span = tracing::debug_span!("commit").entered();
    let prover = 
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::commit(
            witness_lifted.clone(),
            args.inv_log_rate, 
            &encoding_scheme,
            &mut preprocessed_circuit.transcript,
            args.num_fri_queries,
            DEFAULT_ORACLE_SKIP
        );
    drop(_span);

    // Prove
    let _span = tracing::debug_span!("proof gen").entered();
    let mut verifier_transcript = 
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
            preprocessed_circuit.clone(),
            &witness_lifted,
            prover.basefold_witness,
        ).unwrap();
    drop(_span);

    // save proof to file
    let proof_fname = format!(
        "snark_shout_d_{}_log_n_gates_{}_batch_strategy_{}_basefold_proof.bin", 
        args.shout_d, args.log_n_gates, args.pcs_batching_strategy
    );
    verifier_transcript.save_proof(&proof_fname).unwrap();

    // Verify
    let _span = tracing::debug_span!("verify").entered();
    SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::verify(
        preprocessed_circuit,
        &mut verifier_transcript, 
        args.num_fri_queries, 
        DEFAULT_ORACLE_SKIP,
        &encoding_scheme,
    ).unwrap();
    drop(_span);
}

fn main() {
    let args = Args::parse();
    let pcs_backend: &str = &args.pcs;
    match pcs_backend {
        "fri_binius" => prove_and_verify_fri_binius(args),
        "basefold" => prove_and_verify_basefold(args),
        _ => panic!(),
    }
}