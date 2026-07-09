use clap::Parser;
use microlotus::{
    field::{fermat::Fp257, field::Field, odd_prime_tower::OddPrimeTower16},
    iopp::{merkle_tree::MerkleTreeKeccak, rfc_prebuilt_table::RandomFoldableCode},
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
    #[arg(long, default_value = "microlotus")] // or "basefold"
    pcs: String,
    #[arg(long, default_value = "batch_open")] // or "multi_open"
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

    // input msgs in swifft are interpreted as binary NxM matrices
    let message: Vec<F> = (0..(N * M)).map(|_| F::ONE).collect();

    // fixed multipliers will vary depending on the specific
    // instantiation of the SWIFFT compression function.
    let fixed_multipliers: Vec<F> = (0..(M * N)).map(|_| F::random(&mut rng)).collect();

    // compute the true output of the SWIFFT compression function on the input msg
    let expected_output = swifft(&message, &fixed_multipliers);

    (message, fixed_multipliers, expected_output)
}

/// proves using microlotus pcs in snark backend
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
        encoding_scheme: encoding_scheme,
        d: args.shout_d,
    };

    let witness_lifted = lift_unpacked_mle_coeffs(&compiled_circuit.z);
    let witness_packed = pack_mle(&compiled_circuit.z);

    let preprocess_start = Instant::now();
    let mut preprocessed_circuit: PreprocessedCircuit<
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

    // Commit to witness
    let commit_start = Instant::now();
    let prover = SpeedySpartanMicrolotus::<
        F,
        K,
        MT,
        Microlotus<F, K, MT>,
        BatchedMicrolotus<F, K, MT>,
    >::commit(
        witness_packed,
        &mut preprocessed_circuit.transcript,
        &params,
    );
    let commit_time = commit_start.elapsed();

    // Prove
    let prove_start = Instant::now();
    let mut verifier_transcript = SpeedySpartanMicrolotus::<
        F,
        K,
        MT,
        Microlotus<F, K, MT>,
        BatchedMicrolotus<F, K, MT>,
    >::prove(
        preprocessed_circuit.clone(),
        &witness_lifted,
        prover.microlotus_witness,
    )
    .unwrap();
    let prove_time = prove_start.elapsed();

    // save proof to file
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    let proof_bytes = verifier_transcript.n_bytes();

    // Verify
    let verify_start = Instant::now();
    SpeedySpartanMicrolotus::<F, K, MT, Microlotus<F, K, MT>, BatchedMicrolotus<F, K, MT>>::verify(
        &preprocessed_circuit,
        &mut verifier_transcript,
        &params,
    )
    .unwrap();
    let verify_time = verify_start.elapsed();

    // print output as a jsonl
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

/// proves using basefold pcs in snark backend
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
        encoding_scheme: encoding_scheme,
        d: args.shout_d,
    };
    let lifted_witness: Vec<K> = lift_unpacked_mle_coeffs(&compiled_circuit.z);

    // Preprocess/commit to circuit
    let preprocess_start = Instant::now();
    let mut preprocessed_circuit: PreprocessedCircuit<
        F,
        K,
        MT,
        Basefold<K, MT>,
        BatchedBasefold<K, MT>,
    > = preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(compiled_circuit, params.clone())
        .unwrap();
    let preprocess_time = preprocess_start.elapsed();

    // Commit to witness
    let commit_start = Instant::now();
    let prover = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::commit(
        lifted_witness.clone(),
        &mut preprocessed_circuit.transcript,
        &params,
    );
    let commit_time = commit_start.elapsed();

    // Prove
    let prove_start = Instant::now();
    let mut verifier_transcript =
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
            preprocessed_circuit.clone(),
            &lifted_witness,
            prover.basefold_witness,
        )
        .unwrap();
    let prove_time = prove_start.elapsed();

    // save proof to file
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    let proof_bytes = verifier_transcript.n_bytes();

    // Verify
    let verify_start = Instant::now();
    SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::verify(
        &preprocessed_circuit,
        &mut verifier_transcript,
        &params,
    )
    .unwrap();
    let verify_time = verify_start.elapsed();

    // print output as a jsonl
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

    // init a tracing profile guard if rust flag parallel is enabled
    #[cfg(feature = "profile")]
    let _guard = tracing_profile::init_tracing().unwrap();

    // swifft msg, output, and parameters to prove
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
