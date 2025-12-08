use clap::Parser;
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak, fri::DEFAULT_ORACLE_SKIP},
    snark::{
        speedy_spartan::{SpeedySpartanProver, PCSBatchingStrategy}, 
        speedy_spartan_basefold::SpeedySpartanBasefold,
        speedy_spartan_fri_binius::SpeedySpartanFRIBinius, 
        preprocessor::{preprocess_circuit_fri_binius, preprocess_circuit_basefold, PreprocessedCircuit}, 
    },
    compiler::circuit::Circuit,
    pcs::{
        ring_switching::{lift_unpacked_mle_coeffs, pack_mle}, 
        fri_binius::FRIBinius, 
        basefold::Basefold,
        batched_fri_binius::BatchedFRIBinius,
        batched_basefold::BatchedBasefold
    },
    circuits::{
        swifft::circuit::SWIFFT,
        swifft::reference::{M, N, OMEGA_2N, OMEGA_N, swifft},
    },
};
use rand::{rngs::StdRng, SeedableRng};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(long, default_value_t = 1)]
    inv_log_rate: usize,
    #[arg(long, default_value_t = 10)]
    num_fri_queries: usize,
    #[arg(long, default_value_t = 5)]
    shout_d: usize,
    #[arg(long, default_value = "fri_binius")] // or "basefold"
    pcs: String,
    #[arg(long, default_value = "batch_open")] // or "multi_open"
    pcs_batching_strategy: String,
}

type F = FermatPrimeField;
type K = FermatTower<F>;
type MT = MerkleTreeKeccak;

const RFC_SEED: u64 = 0;

#[inline]
fn setup_swifft() -> (Vec<F>, Vec<F>, Vec<F>) {
    let mut rng = StdRng::seed_from_u64(0u64);

    // input msgs in swifft are interpreted as binary NxM matrices
    let message: Vec<F> = (0..(N * M)).map(|_| F::ONE ).collect();

    // fixed multipliers will vary depending on the specific 
    // instantiation of the SWIFFT compression function.
    let fixed_multipliers: Vec<F> = (0..(M*N)).map(|_| F::random(&mut rng)).collect();

    // compute the true output of the SWIFFT compression function on the input msg
    let expected_output = swifft(&message, &fixed_multipliers);

    (message, fixed_multipliers, expected_output)
}

/// proves using fri-binius pcs in snark backend
fn prove_and_verify_swifft_fri_binius(args: Args, compiled_circuit: Circuit<F, K>) {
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

    let witness_lifted = lift_unpacked_mle_coeffs(&compiled_circuit.z);
    let witness_packed = pack_mle(&compiled_circuit.z);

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
    verifier_transcript.save_proof(
        &format!("swifft_fri_binius_shout_d_{}_batch_strategy_{}_proof.bin", args.shout_d, args.pcs_batching_strategy)
    ).unwrap();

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

/// proves using basefold pcs in snark backend
fn prove_and_verify_swifft_basefold(args: Args, compiled_circuit: Circuit<F, K>) {
    let encoding_scheme: RandomFoldableCode<K> = RandomFoldableCode::new(args.inv_log_rate, RFC_SEED);

    let batching_strategy = match args.pcs_batching_strategy.as_str() {
        "batch_open" => PCSBatchingStrategy::BatchedOpen,
        "multi_open" => PCSBatchingStrategy::MultiOpen,
        _ => panic!(),
    };

    // Preprocess/commit to circuit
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

    let lifted_witness: Vec<K> = lift_unpacked_mle_coeffs(&compiled_circuit.z);

    // Commit to witness
    let _span = tracing::debug_span!("commit").entered();
    let prover = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::commit(
        lifted_witness.clone(),
        args.inv_log_rate, 
        &encoding_scheme,
        &mut preprocessed_circuit.transcript,
        args.num_fri_queries,
        DEFAULT_ORACLE_SKIP
    );
    drop(_span);

    // Prove
    let _span = tracing::debug_span!("prove").entered();
    let mut verifier_transcript = 
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
            preprocessed_circuit.clone(),
            &lifted_witness,
            prover.basefold_witness,
        ).unwrap();
    drop(_span);

    // save proof to file
    verifier_transcript.save_proof(
        &format!("swifft_basefold_shout_d_{}_batch_strategy_{}_proof.bin", args.shout_d, args.pcs_batching_strategy)
    ).unwrap();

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

    let _guard = tracing_profile::init_tracing().unwrap();

    // swifft msg, output, and parameters to prove
    let _span = tracing::debug_span!("setup and compute swifft digest").entered();
    let (message, fixed_multipliers, expected_output) = setup_swifft();
    drop(_span);

    // compile circuit to prove. Arithmetization is over Z_257
    let _span = tracing::debug_span!("compile circuit").entered();
    let mut swifft_gadget = SWIFFT::new(message, expected_output, fixed_multipliers, N, M, OMEGA_N, OMEGA_2N);
    let compiled_circuit: Circuit<F, K> = swifft_gadget.compile();
    drop(_span);

    match args.pcs.as_str() {
        "fri_binius" => prove_and_verify_swifft_fri_binius(args, compiled_circuit),
        "basefold" => prove_and_verify_swifft_basefold(args, compiled_circuit),
        _ => panic!(),
    }
}