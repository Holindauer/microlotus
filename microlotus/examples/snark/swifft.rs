use clap::Parser;
use microlotus::{
    core::{proof::Proof, proof_bytes::ProofBytes, transcript::ProofTranscript},
    field::{fermat::Fp257, field::Field, odd_prime_tower::OddPrimeTower16},
    iopp::{merkle_tree::MerkleTreeKeccak, random_foldable_codes::RandomFoldableCode},
    pcs::{
        basefold::Basefold,
        batched_basefold::BatchedBasefold,
        batched_microlotus::BatchedMicrolotus,
        microlotus::Microlotus,
        ring_switching::{lift_unpacked_mle_coeffs, pack_mle},
    },
    speedyspartan::compiler::{circuit::Circuit, dag::CircuitDAG},
    speedyspartan::{
        PCSBatchingStrategy, SpeedySpartanParams, SpeedySpartanProver,
        circuits::{
            swifft::reference::{M, N, OMEGA_2N, OMEGA_N, swifft},
            swifft::swifft_gadget::SWIFFTGadget,
        },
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
    #[arg(long, default_value_t = 7)]
    shout_d: usize,
    #[arg(long, default_value = "microlotus")]
    pcs: String,
    #[arg(long, default_value = "batch_open")]
    pcs_batching_strategy: String,
    #[arg(long, default_value = "swifft_gadget_proof.bin")]
    proof_file: String,
    #[arg(long, default_value_t = 1)]
    oracle_skip_arity: usize,
}

type F = Fp257;
type K = OddPrimeTower16<F>;
type MT = MerkleTreeKeccak;

#[inline]
fn setup_swifft() -> (Vec<F>, Vec<F>, Vec<F>) {
    let mut rng = StdRng::seed_from_u64(0u64);
    let message: Vec<F> = (0..(N * M)).map(|_| F::ONE).collect();
    let fixed_multipliers: Vec<F> = (0..(M * N)).map(|_| F::random(&mut rng)).collect();
    let expected_output = swifft(&message, &fixed_multipliers);
    (message, fixed_multipliers, expected_output)
}

fn prove_and_verify_swifft_microlotus(args: Args, compiled_circuit: Circuit<F, K>) {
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

    let witness_lifted = lift_unpacked_mle_coeffs(&compiled_circuit.z);
    let witness_packed = pack_mle(&compiled_circuit.z);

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
        r#"{{"bench":"swifft_microlotus","shout_d":{},"inv_log_rate":{},"num_fri_queries":{},"pcs_batching_strategy":"{}","oracle_skip_arity":{},"proof_bytes":{},"preprocess":"{:?}","commit":"{:?}","prove":"{:?}","verify":"{:?}"}}"#,
        args.shout_d,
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

fn prove_and_verify_swifft_basefold(args: Args, compiled_circuit: Circuit<F, K>) {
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
    let lifted_witness = lift_unpacked_mle_coeffs(&compiled_circuit.z);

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
        lifted_witness.clone(),
        &params,
    );
    let commit_time = commit_start.elapsed();

    let prove_start = Instant::now();
    let witness_commitment = prover.witness_commitment();
    let proof = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
        preprocessed_circuit.clone(),
        &lifted_witness,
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
        r#"{{"bench":"swifft_basefold","shout_d":{},"inv_log_rate":{},"num_fri_queries":{},"pcs_batching_strategy":"{}","oracle_skip_arity":{},"proof_bytes":{},"preprocess":"{:?}","commit":"{:?}","prove":"{:?}","verify":"{:?}"}}"#,
        args.shout_d,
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

    #[cfg(feature = "profile")]
    let _guard = tracing_profile::init_tracing().unwrap();

    let (message, fixed_multipliers, _) = setup_swifft();

    let mut circuit = CircuitDAG::<F, K>::new();
    let mut _swifft_hash_output_wires = SWIFFTGadget::new(
        &mut circuit,
        message,
        fixed_multipliers,
        N,
        M,
        OMEGA_N,
        OMEGA_2N,
    );

    let compiled_circuit: Circuit<F, K> = circuit.build();

    match args.pcs.as_str() {
        "microlotus" => prove_and_verify_swifft_microlotus(args, compiled_circuit),
        "basefold" => prove_and_verify_swifft_basefold(args, compiled_circuit),
        _ => panic!(),
    }
}
