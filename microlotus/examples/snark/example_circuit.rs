use clap::Parser;
use microlotus::{
    core::{proof::Proof, proof_bytes::ProofBytes, transcript::ProofTranscript},
    field::{fermat::Fp257, odd_prime_tower::OddPrimeTower16},
    iopp::{merkle_tree::MerkleTreeKeccak, random_foldable_codes::RandomFoldableCode},
    pcs::{
        basefold::Basefold,
        batched_basefold::BatchedBasefold,
        batched_microlotus::BatchedMicrolotus,
        microlotus::Microlotus,
        ring_switching::{lift_unpacked_mle_coeffs, pack_mle},
    },
    speedyspartan::compiler::circuit::{Circuit, example_circuit_log_k_valid},
    speedyspartan::{
        PCSBatchingStrategy, SpeedySpartanParams, SpeedySpartanProver,
        preprocessor::{
            PreprocessedCircuit, preprocess_circuit_basefold, preprocess_circuit_microlotus,
        },
        speedy_spartan_basefold::SpeedySpartanBasefold,
        speedy_spartan_microlotus::SpeedySpartanMicrolotus,
    },
};
use rand::{SeedableRng, rngs::StdRng};
use std::time::Instant;

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(long, default_value_t = 1)]
    inv_log_rate: usize,
    #[arg(long, default_value_t = 100)]
    num_fri_queries: usize,
    #[arg(long, default_value = "snark_proof.bin")]
    proof_file: String,
    #[arg(long, default_value_t = 3)]
    shout_d: usize,
    #[arg(long, default_value_t = 9)]
    log_n_gates: usize,
    #[arg(long, default_value = "microlotus")]
    pcs: String,
    #[arg(long, default_value = "batch_open")]
    pcs_batching_strategy: String,
    #[arg(long, default_value_t = 1)]
    oracle_skip_arity: usize,
}

type F = Fp257;
type K = OddPrimeTower16<F>;
type MT = MerkleTreeKeccak;

fn prove_and_verify_microlotus(args: Args) {
    #[cfg(feature = "profile")]
    let _guard = tracing_profile::init_tracing().unwrap();

    let compiled_circuit: Circuit<F, K> = example_circuit_log_k_valid::<F, K>(args.log_n_gates);

    let witness_lifted = lift_unpacked_mle_coeffs(&compiled_circuit.z);
    let witness_packed = pack_mle(&compiled_circuit.z);

    let mut rng = StdRng::seed_from_u64(0);
    let max_log_h =
        (compiled_circuit.n.ilog2() as usize + compiled_circuit.m.ilog2() as usize) - args.shout_d;
    let encoding_scheme = RandomFoldableCode::new(max_log_h, args.inv_log_rate, &mut rng);

    let batching_strategy = match args.pcs_batching_strategy.as_str() {
        "batch_open" => PCSBatchingStrategy::BatchedOpen,
        "multi_open" => PCSBatchingStrategy::MultiOpen,
        _ => panic!(),
    };

    let params = SpeedySpartanParams::<K> {
        inv_log_rate: args.inv_log_rate,
        num_fri_queries: args.num_fri_queries,
        target_oracle_skip_arity: args.oracle_skip_arity,
        pcs_batching_strategy: batching_strategy,
        encoding_scheme,
        d: args.shout_d,
    };

    let preprocess_start = Instant::now();
    let preprocessed_circuit: PreprocessedCircuit<
        F,
        K,
        MT,
        Microlotus<F, K, MT>,
        BatchedMicrolotus<F, K, MT>,
    > = preprocess_circuit_microlotus::<F, K, MT, Microlotus<F, K, MT>>(
        compiled_circuit,
        params.clone(),
    )
    .unwrap();
    let preprocess_time = preprocess_start.elapsed();

    let commit_start = Instant::now();
    let prover = SpeedySpartanMicrolotus::<
        F,
        K,
        MT,
        Microlotus<F, K, MT>,
        BatchedMicrolotus<F, K, MT>,
    >::commit(witness_packed, &params);
    let commit_time = commit_start.elapsed();

    let prove_start = Instant::now();
    let witness_commitment = prover.witness_commitment();
    let proof = SpeedySpartanMicrolotus::<
        F,
        K,
        MT,
        Microlotus<F, K, MT>,
        BatchedMicrolotus<F, K, MT>,
    >::prove(
        preprocessed_circuit.clone(),
        &witness_lifted,
        prover.microlotus_witness,
        witness_commitment.clone(),
    )
    .unwrap();
    let prove_time = prove_start.elapsed();

    std::fs::write(&args.proof_file, proof.to_proof_bytes()).unwrap();
    let proof_bytes = proof.proof_size_bytes();
    proof.print_proof_size_breakdown();

    let verify_start = Instant::now();
    let mut transcript = ProofTranscript::<K>::new();
    SpeedySpartanMicrolotus::<F, K, MT, Microlotus<F, K, MT>, BatchedMicrolotus<F, K, MT>>::verify(
        &preprocessed_circuit,
        &proof,
        witness_commitment,
        &preprocessed_circuit.public_inputs,
        &params,
        &mut transcript,
    )
    .unwrap();
    let verify_time = verify_start.elapsed();

    println!(
        r#"{{"bench":"snark_microlotus","shout_d":{},"log_n_gates":{},"inv_log_rate":{},"num_fri_queries":{},"pcs_batching_strategy":"{}","oracle_skip_arity":{},"proof_bytes":{},"preprocess":"{:?}","commit":"{:?}","prove":"{:?}","verify":"{:?}"}}"#,
        args.shout_d,
        args.log_n_gates,
        args.inv_log_rate,
        args.num_fri_queries,
        args.pcs_batching_strategy,
        args.oracle_skip_arity,
        proof_bytes,
        preprocess_time,
        commit_time,
        prove_time,
        verify_time,
    );
}

fn prove_and_verify_basefold(args: Args) {
    #[cfg(feature = "profile")]
    let _guard = tracing_profile::init_tracing().unwrap();

    let compiled_circuit: Circuit<F, K> = example_circuit_log_k_valid::<F, K>(args.log_n_gates);
    let witness_lifted = lift_unpacked_mle_coeffs(&compiled_circuit.z);

    let mut rng = StdRng::seed_from_u64(0);
    let max_log_h =
        (compiled_circuit.n.ilog2() as usize + compiled_circuit.m.ilog2() as usize) - args.shout_d;
    let encoding_scheme = RandomFoldableCode::new(max_log_h, args.inv_log_rate, &mut rng);

    let batching_strategy = match args.pcs_batching_strategy.as_str() {
        "batch_open" => PCSBatchingStrategy::BatchedOpen,
        "multi_open" => PCSBatchingStrategy::MultiOpen,
        _ => panic!(),
    };

    let params = SpeedySpartanParams::<K> {
        inv_log_rate: args.inv_log_rate,
        num_fri_queries: args.num_fri_queries,
        target_oracle_skip_arity: args.oracle_skip_arity,
        pcs_batching_strategy: batching_strategy,
        encoding_scheme,
        d: args.shout_d,
    };

    let preprocess_start = Instant::now();
    let preprocessed_circuit: PreprocessedCircuit<
        F,
        K,
        MT,
        Basefold<K, MT>,
        BatchedBasefold<K, MT>,
    > = preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(compiled_circuit, params.clone())
        .unwrap();
    let preprocess_time = preprocess_start.elapsed();

    let commit_start = Instant::now();
    let prover = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::commit(
        witness_lifted.clone(),
        &params,
    );
    let commit_time = commit_start.elapsed();

    let prove_start = Instant::now();
    let witness_commitment = prover.witness_commitment();
    let proof = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
        preprocessed_circuit.clone(),
        &witness_lifted,
        prover.basefold_witness,
        witness_commitment.clone(),
    )
    .unwrap();
    let prove_time = prove_start.elapsed();

    std::fs::write(&args.proof_file, proof.to_proof_bytes()).unwrap();
    let proof_bytes = proof.proof_size_bytes();
    proof.print_proof_size_breakdown();

    let verify_start = Instant::now();
    let mut transcript = ProofTranscript::<K>::new();
    SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::verify(
        &preprocessed_circuit,
        &proof,
        witness_commitment,
        &preprocessed_circuit.public_inputs,
        &params,
        &mut transcript,
    )
    .unwrap();
    let verify_time = verify_start.elapsed();

    println!(
        r#"{{"bench":"snark_basefold","shout_d":{},"log_n_gates":{},"inv_log_rate":{},"num_fri_queries":{},"pcs_batching_strategy":"{}","oracle_skip_arity":{},"proof_bytes":{},"preprocess":"{:?}","commit":"{:?}","prove":"{:?}","verify":"{:?}"}}"#,
        args.shout_d,
        args.log_n_gates,
        args.inv_log_rate,
        args.num_fri_queries,
        args.pcs_batching_strategy,
        args.oracle_skip_arity,
        proof_bytes,
        preprocess_time,
        commit_time,
        prove_time,
        verify_time,
    );
}

fn main() {
    let args = Args::parse();
    match args.pcs.as_str() {
        "microlotus" => prove_and_verify_microlotus(args),
        "basefold" => prove_and_verify_basefold(args),
        _ => panic!(),
    }
}
