use rand::{rngs::StdRng, SeedableRng};
use clap::Parser;
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field, extension_field::ExtensionField},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak,},
    snark::{
        speedy_spartan::SpeedySpartanProver, 
        speedy_spartan_ring_switched_basefold::SpeedySpartanRingSwitchedBasefold, 
        plonkish_circuit::PlonkishCircuit, 
        preprocessor::{preprocess_plonkish_circuit_ring_switched_basefold, PreprocessedPlonkishCircuit}, 
        gate::Gate},
    pcs::{ring_switching::{lift_unpacked_mle_coeffs, pack_mle}, ring_switched_basefold::RingSwitchedBasefold},
};

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(long, default_value_t = 1)]
    inv_log_rate: usize,
    #[arg(long, default_value_t = 10)]
    num_fri_queries: usize,
    #[arg(long, default_value_t = 6)]
    log_n_gates: usize,
    #[arg(long, default_value_t = 2)]
    num_io_gates: usize,
    #[arg(long, default_value = "speedy_spartan_ring_switch_basefold_proof.bin")]
    proof_file: String,
}

type F = FermatPrimeField;
type K = FermatTower<F>;
type MT = MerkleTreeKeccak;

fn main() {
    let mut rng = StdRng::seed_from_u64(0u64);
    let args = Args::parse();
    
    let n_gates = 1 << args.log_n_gates;
    let n_gates_excluding_io = n_gates - args.num_io_gates;
    

    // IO gates
    let (input_a, input_b) = (F::random(&mut rng), F::random(&mut rng));
    let mut gates = vec![Gate::<F>::io(input_a), Gate::<F>::io(input_b)];

    // Add/Mul Gates
    for i in 0..n_gates_excluding_io {
        if i % 2 == 0 { gates.push(Gate::<F>::mul(i, i)); } 
        else { gates.push(Gate::<F>::add(i, i)); }
    }

    let circuit = PlonkishCircuit::new(gates);

    // Calculate the packed dimensions for address poly
    let addr_flattened_len = circuit.A.len() * circuit.A[0].len(); 
    let addr_packed_len = addr_flattened_len / (1 << K::LOG_DEGREE); 
    let addr_packed_log_n = addr_packed_len.ilog2() as usize; 
            
    let encoding_scheme_address = RandomFoldableCode::new(addr_packed_log_n, args.inv_log_rate, &mut rng);
    
    // Use rfc setup for the packed context
    let witness_packed_log_n = (circuit.z.len() / (1 << K::LOG_DEGREE)).ilog2() as usize;
    let encoding_scheme_witness = RandomFoldableCode::new(witness_packed_log_n, args.inv_log_rate, &mut rng);

    let _guard = tracing_profile::init_tracing().unwrap();

    let _span = tracing::debug_span!("preprocess").entered();
    let mut preprocessed_circuit: PreprocessedPlonkishCircuit<F, K, MT, RingSwitchedBasefold<F, K, MT>> = 
        preprocess_plonkish_circuit_ring_switched_basefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>(
            circuit.clone(), 
            args.inv_log_rate, 
            args.num_fri_queries, 
            &encoding_scheme_address
        ).unwrap();
    drop(_span);
    

    let witness_lifted = lift_unpacked_mle_coeffs(&circuit.z);
    let witness_packed = pack_mle(&circuit.z);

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
        SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::prove_non_interactive_plonkish(
            preprocessed_circuit.clone(),
            &witness_lifted,
            prover.rs_basefold_witness,
        ).unwrap();
    drop(_span);

    // save proof to file
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    // Verify
    let _span = tracing::debug_span!("verify").entered();
    SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>::verify_non_interactive_plonkish(
        preprocessed_circuit,
        &mut verifier_transcript, 
        args.num_fri_queries, 
        &encoding_scheme_witness,
        &encoding_scheme_address,
    ).unwrap();
    drop(_span);
}