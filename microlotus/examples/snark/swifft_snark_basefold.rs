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
    compiler::{circuit::Circuit, gate::Gate},
    pcs::basefold::Basefold,
    circuits::{
        swifft::SWIFFT,
        swifft_reference::{M, N, OMEGA_2N, OMEGA_N, swifft},
    }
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

    println!("proving swifft compression function");
    
    // swifft msg, output, and parameters to prove
    let (message, fixed_multipliers, expected_output) = setup_swifft();


    // compile circuit to prove. Arithmetization is over Z_257
    let mut swifft_gadget = SWIFFT::new(
        message, expected_output, fixed_multipliers, N, M, OMEGA_N, OMEGA_2N);

    // let compiled_circuit: Circuit<F> = swifft_gadget.compile();


    


    // let circuit = Circuit::new(gates);
    // let witness = circuit.z.clone();

    // let witness_log_size = witness.len().ilog2() as usize;
    // let addr_poly_log_size = (circuit.A.len().ilog2() as usize) + circuit.A[0].len().ilog2() as usize;

    // // encoding scheme for preprocessing/circuit commitment
    // let encoding_scheme_address = 
    //     RandomFoldableCode::new(addr_poly_log_size, args.inv_log_rate, &mut rng);

    // let _guard = tracing_profile::init_tracing().unwrap();

    // let _span = tracing::debug_span!("preprocess").entered();

    // Preprocess/commit to circuit
    // let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, Basefold<K, MT>> = 
    //     preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(
    //         circuit.clone(), 
    //         args.inv_log_rate, 
    //         args.num_fri_queries, 
    //         &encoding_scheme_address
    //     ).unwrap();

    // drop(_span);
    
    // // encoding scheme for witness commitment
    // let encoding_scheme_witness = 
    //     RandomFoldableCode::new(witness_log_size, args.inv_log_rate, &mut rng);

    // let _span = tracing::debug_span!("commit").entered();

    // // Commit to witness
    // let prover = 
    //     SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::commit(
    //         witness,
    //         args.inv_log_rate, 
    //         &encoding_scheme_witness,
    //         &mut preprocessed_circuit.transcript,
    //         args.num_fri_queries
    //     );

    // drop(_span);

    // let _span = tracing::debug_span!("proof gen").entered();

    // // Prove
    // let mut verifier_transcript = 
    //     SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::prove_non_interactive(
    //         preprocessed_circuit.clone(),
    //         &circuit.z,
    //         prover.basefold_witness,
    //     ).unwrap();

    // drop(_span);

    // verifier_transcript.save_proof(&args.proof_file).unwrap();

    // let _span = tracing::debug_span!("verify").entered();

    // // Verify
    // SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::verify_non_interactive(
    //     preprocessed_circuit,
    //     &mut verifier_transcript, 
    //     args.num_fri_queries, 
    //     &encoding_scheme_witness,
    //     &encoding_scheme_address,
    // ).unwrap();

    // drop(_span);
}
