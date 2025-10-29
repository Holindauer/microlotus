use rand::{rngs::StdRng, SeedableRng};
use clap::Parser;
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field, extension_field::ExtensionField},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak,},
    snark::{
        speedy_spartan::SpeedySpartanProver, 
        speedy_spartan_ring_switched_basefold::SpeedySpartanRingSwitchedBasefold, 
        preprocessor::{preprocess_circuit_ring_switched_basefold, PreprocessedCircuit}, 
    },
    compiler::circuit::Circuit,
    pcs::{ring_switching::{lift_unpacked_mle_coeffs, pack_mle}, ring_switched_basefold::RingSwitchedBasefold},
    circuits::{
        swifft::SWIFFT,
        swifft_reference::{M, N, OMEGA_2N, OMEGA_N, swifft},
    },
};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(long, default_value_t = 1)]
    inv_log_rate: usize,
    #[arg(long, default_value_t = 10)]
    num_fri_queries: usize,
    #[arg(long, default_value = "speedy_spartan_ring_switch_basefold_proof.bin")]
    proof_file: String,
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
    let fixed_multipliers: Vec<F> = (0..(M*N)).map(|i| F::random(&mut rng)).collect();

    // compute the true output of the SWIFFT compression function on the input msg
    let expected_output = swifft(&message, &fixed_multipliers);

    (message, fixed_multipliers, expected_output)
}

fn main() {
    let args = Args::parse();
    let mut rng = StdRng::seed_from_u64(0u64);

    println!("starting...");

    let _guard = tracing_profile::init_tracing().unwrap();


    // swifft msg, output, and parameters to prove
    let _span = tracing::debug_span!("setup and compute swifft digest").entered();
    let (message, fixed_multipliers, expected_output) = setup_swifft();
    drop(_span);

    // compile circuit to prove. Arithmetization is over Z_257
    let _span = tracing::debug_span!("compile circuit").entered();
    let mut swifft_gadget = SWIFFT::new(
        message, expected_output, fixed_multipliers, N, M, OMEGA_N, OMEGA_2N);

    let compiled_circuit: Circuit<F, K> = swifft_gadget.compile();

    drop(_span);

    // Calculate the packed dimensions for address poly
    let addr_flattened_len = compiled_circuit.A.len() * compiled_circuit.A[0].len(); 
    let addr_packed_len = addr_flattened_len / (1 << K::LOG_DEGREE); 
    let addr_packed_log_n = addr_packed_len.ilog2() as usize; 

    let _span = tracing::debug_span!("init encoding scheme").entered();

    let encoding_scheme_address = RandomFoldableCode::new(addr_packed_log_n, args.inv_log_rate, RFC_SEED);
    
    // Use rfc setup for the packed context
    let witness_packed_log_n = (compiled_circuit.z.len() / (1 << K::LOG_DEGREE)).ilog2() as usize;
    let encoding_scheme_witness = RandomFoldableCode::new(witness_packed_log_n, args.inv_log_rate, RFC_SEED);

    drop(_span);

    let _span = tracing::debug_span!("preprocess").entered();
    let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, RingSwitchedBasefold<F, K, MT>> = 
        preprocess_circuit_ring_switched_basefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>(
            compiled_circuit.clone(), 
            args.inv_log_rate, 
            args.num_fri_queries, 
            &encoding_scheme_address
        ).unwrap();
    drop(_span);
    

    let witness_lifted = lift_unpacked_mle_coeffs(&compiled_circuit.z);
    let witness_packed = pack_mle(&compiled_circuit.z);

    // Commit to witness
    let _span = tracing::debug_span!("commit").entered();
    let prover = 
        SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::commit(
            witness_packed,
            args.inv_log_rate, 
            &encoding_scheme_witness,
            &mut preprocessed_circuit.transcript,
            args.num_fri_queries
        );
    drop(_span);

    // Prove
    let _span = tracing::debug_span!("proof gen").entered();
    let mut verifier_transcript = 
        SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::prove_non_interactive(
            preprocessed_circuit.clone(),
            &witness_lifted,
            prover.rs_basefold_witness,
        ).unwrap();
    drop(_span);

    // save proof to file
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    // Verify
    let _span = tracing::debug_span!("verify").entered();
    SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::verify_non_interactive(
        preprocessed_circuit,
        &mut verifier_transcript, 
        args.num_fri_queries, 
        &encoding_scheme_witness,
        &encoding_scheme_address,
    ).unwrap();
    drop(_span);
}