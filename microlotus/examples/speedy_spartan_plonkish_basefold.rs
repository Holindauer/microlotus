use rand::{rngs::StdRng, SeedableRng};
use clap::Parser;
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak,},
    snark::{
        speedy_spartan::SpeedySpartanProver, 
        speedy_spartan_basefold::SpeedySpartanBasefold, 
        plonkish_circuit::PlonkishCircuit, 
        preprocessor::{preprocess_plonkish_circuit_basefold, PreprocessedPlonkishCircuit}, 
        gate::Gate},
    pcs::basefold::Basefold,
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
    #[arg(long, default_value = "speedy_spartan_basefold_proof.bin")]
    proof_file: String,
}

type F = FermatPrimeField;
type K = FermatTower<F>;
type MT = MerkleTreeKeccak;

fn main() {
    let args = Args::parse();
    
    let n_gates = 1 << args.log_n_gates;
    let n_gates_excluding_io = n_gates - args.num_io_gates;
    
    let mut rng = StdRng::seed_from_u64(0u64);

    // IO gates
    let (input_a, input_b) = (K::random(&mut rng), K::random(&mut rng));
    let mut gates = vec![Gate::<K>::io(input_a), Gate::<K>::io(input_b)];

    // Add/Mul Gates
    for i in 0..n_gates_excluding_io {
        if i % 2 == 0 { gates.push(Gate::<K>::mul(i, i)); } 
        else { gates.push(Gate::<K>::add(i, i)); }
    }

    let circuit = PlonkishCircuit::new(gates);
    let witness = circuit.z.clone();

    let witness_log_size = witness.len().ilog2() as usize;
    let addr_poly_log_size = (circuit.A.len().ilog2() as usize) + circuit.A[0].len().ilog2() as usize;

    // encoding scheme for preprocessing/circuit commitment
    let encoding_scheme_address = 
        RandomFoldableCode::new(addr_poly_log_size, args.inv_log_rate, &mut rng);

    let _guard = tracing_profile::init_tracing().unwrap();

    let _span = tracing::debug_span!("preprocess").entered();

    // Preprocess/commit to circuit
    let mut preprocessed_circuit: PreprocessedPlonkishCircuit<F, K, MT, Basefold<K, MT>> = 
        preprocess_plonkish_circuit_basefold::<F, K, MT, Basefold<K, MT>>(
            circuit.clone(), 
            args.inv_log_rate, 
            args.num_fri_queries, 
            &encoding_scheme_address
        ).unwrap();

    drop(_span);
    
    // encoding scheme for witness commitment
    let encoding_scheme_witness = 
        RandomFoldableCode::new(witness_log_size, args.inv_log_rate, &mut rng);

    let _span = tracing::debug_span!("commit").entered();

    // Commit to witness
    let prover = 
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::commit(
            witness,
            args.inv_log_rate, 
            &encoding_scheme_witness,
            &mut preprocessed_circuit.transcript,
            args.num_fri_queries
        );

    drop(_span);

    let _span = tracing::debug_span!("proof gen").entered();

    // Prove
    let mut verifier_transcript = 
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::prove_non_interactive_plonkish(
            preprocessed_circuit.clone(),
            &circuit.z,
            prover.basefold_witness,
        ).unwrap();

    drop(_span);

    verifier_transcript.save_proof(&args.proof_file).unwrap();

    let _span = tracing::debug_span!("verify").entered();

    // Verify
    SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::verify_non_interactive_plonkish(
        preprocessed_circuit,
        &mut verifier_transcript, 
        args.num_fri_queries, 
        &encoding_scheme_witness,
        &encoding_scheme_address,
    ).unwrap();

    drop(_span);
}