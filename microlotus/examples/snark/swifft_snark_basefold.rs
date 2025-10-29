use rand::{rngs::StdRng, SeedableRng};
use clap::Parser;
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak,},
    snark::{
        speedy_spartan::SpeedySpartanProver, 
        speedy_spartan_basefold::SpeedySpartanBasefold, 
        preprocessor::{preprocess_circuit_basefold, PreprocessedCircuit}, 
    },
    compiler::circuit::Circuit,
    pcs::{basefold::Basefold, ring_switching::lift_unpacked_mle_coeffs},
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
    #[arg(long, default_value = "swifft_snark_basefold_proof.bin")]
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
    
    // swifft msg, output, and parameters to prove
    let (message, fixed_multipliers, expected_output) = setup_swifft();

    // compile circuit to prove. Arithmetization is over Z_257
    let mut swifft_gadget = SWIFFT::new(
        message, expected_output, fixed_multipliers, N, M, OMEGA_N, OMEGA_2N);

    let compiled_circuit: Circuit<F, K> = swifft_gadget.compile();

    // lift witness to the extension field for the proof
    let lifted_witness: Vec<K> = lift_unpacked_mle_coeffs(&compiled_circuit.z);

    let witness_log_size = lifted_witness.len().ilog2() as usize;
    let addr_poly_log_size = 
        (compiled_circuit.A.len().ilog2() as usize) + 
        compiled_circuit.A[0].len().ilog2() as usize;

    // encoding scheme for preprocessing/circuit commitment
    let encoding_scheme_address: RandomFoldableCode<K> = 
        RandomFoldableCode::new(addr_poly_log_size, args.inv_log_rate, RFC_SEED);

    // Preprocess/commit to circuit
    let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, Basefold<K, MT>> = 
        preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(
            compiled_circuit.clone(), 
            args.inv_log_rate, 
            args.num_fri_queries, 
            &encoding_scheme_address
        ).unwrap();

    // encoding scheme for witness commitment
    let encoding_scheme_witness = 
        RandomFoldableCode::new(witness_log_size, args.inv_log_rate, RFC_SEED);

    let _span = tracing::debug_span!("commit").entered();

    // Commit to witness
    let prover = 
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::commit(
            lifted_witness.clone(),
            args.inv_log_rate, 
            &encoding_scheme_witness,
            &mut preprocessed_circuit.transcript,
            args.num_fri_queries
        );

    drop(_span);

    let _span = tracing::debug_span!("proof gen").entered();

    // Prove
    let mut verifier_transcript = 
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::prove_non_interactive(
            preprocessed_circuit.clone(),
            &lifted_witness,
            prover.basefold_witness,
        ).unwrap();

    drop(_span);

    verifier_transcript.save_proof(&args.proof_file).unwrap();

    let _span = tracing::debug_span!("verify").entered();

    // Verify
    SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::verify_non_interactive(
        preprocessed_circuit,
        &mut verifier_transcript, 
        args.num_fri_queries, 
        &encoding_scheme_witness,
        &encoding_scheme_address,
    ).unwrap();

    drop(_span);
}
