use clap::Parser;
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, extension_field::ExtensionField, field::Field},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak,},
    snark::{
        speedy_spartan::SpeedySpartanProver, 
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
    #[arg(long, default_value = "snark_proof.bin")]
    proof_file: String,
    #[arg(long, default_value_t = 3)]
    shout_d: usize,
    #[arg(long, default_value_t = 9)]
    log_n_gates: usize,
    #[arg(long, default_value = "fri_binius")] // or "basefold"
    pcs_backend: String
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

fn prove_and_verify_fri_binius(args: Args) {
    let _guard = tracing_profile::init_tracing().unwrap();

    println!("speedy spartan w/ fri-binius pcs, shout_d={}, log_n_gates={}", args.shout_d, args.log_n_gates);

    let compiled_circuit: Circuit<F, K> = example_circuit_log_k_valid::<F, K>(args.log_n_gates);

    // // Calculate the packed dimensions for address poly
    // let addr_flattened_len = compiled_circuit.A.len() * compiled_circuit.A[0].len(); 
    // let addr_packed_len = addr_flattened_len / (1 << K::LOG_DEGREE); 
    // let addr_packed_log_n = addr_packed_len.ilog2() as usize; 

    // let witness_lifted = lift_unpacked_mle_coeffs(&compiled_circuit.z);
    // let witness_packed = pack_mle(&compiled_circuit.z);

    // let witness_fri_folding_arities = None;
    // let address_fri_folding_arities = None;

    // let encoding_scheme = RandomFoldableCode::new(addr_packed_log_n, args.inv_log_rate, RFC_SEED);

    // let _span = tracing::debug_span!("preprocess").entered();
    // let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>> = 
    //     preprocess_circuit_fri_binius::<F, K, MT, FRIBinius<F, K, MT>>(
    //         compiled_circuit.clone(), 
    //         args.inv_log_rate, 
    //         args.num_fri_queries, 
    //         address_fri_folding_arities.clone(),
    //         args.shout_d,
    //         &encoding_scheme
    //     ).unwrap();
    // drop(_span);

    // // Commit to witness
    // let _span = tracing::debug_span!("commit").entered();
    // let prover = 
    // SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::commit(
    //         witness_packed,
    //         args.inv_log_rate, 
    //         &encoding_scheme,
    //         &mut preprocessed_circuit.transcript,
    //         args.num_fri_queries,
    //         witness_fri_folding_arities.clone()
    //     );
    // drop(_span);

    // // Prove
    // let _span = tracing::debug_span!("proof gen").entered();
    // let mut verifier_transcript = 
    //     SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::prove(
    //         preprocessed_circuit.clone(),
    //         &witness_lifted,
    //         prover.fri_binius_witness,
    //     ).unwrap();
    // drop(_span);

    // // save proof to file
    // let proof_fname = format!(
    //     "snark_shout_d_{}_log_n_gates_{}_fri_binius_proof.bin", 
    //     args.shout_d, args.log_n_gates
    // );
    // verifier_transcript.save_proof(&proof_fname).unwrap();

    // // Verify
    // let _span = tracing::debug_span!("verify").entered();
    // SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::verify(
    //     preprocessed_circuit,
    //     &mut verifier_transcript, 
    //     args.num_fri_queries, 
    //     witness_fri_folding_arities,
    //     &encoding_scheme,
    // ).unwrap();
    // drop(_span);
}

fn prove_and_verify_basefold(args: Args) {
    // let _guard = tracing_profile::init_tracing().unwrap();

    // println!("speedy spartan w/ basefold pcs, shout_d={}, log_n_gates={}", args.shout_d, args.log_n_gates);

    // let compiled_circuit: Circuit<F, K> = example_circuit_log_k_valid::<F, K>(args.log_n_gates);

    // // Calculate the packed dimensions for address poly
    // let addr_log_n = (compiled_circuit.A.len() * compiled_circuit.A[0].len()).ilog2() as usize; 

    // let witness_lifted = lift_unpacked_mle_coeffs(&compiled_circuit.z);

    // let witness_fri_folding_arities = None;
    // let address_fri_folding_arities = None;

    // let encoding_scheme = RandomFoldableCode::new(addr_log_n, args.inv_log_rate, RFC_SEED);

    // let _span = tracing::debug_span!("preprocess").entered();
    // let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>> = 
    //     preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(
    //         compiled_circuit.clone(), 
    //         args.inv_log_rate, 
    //         args.num_fri_queries, 
    //         address_fri_folding_arities.clone(),
    //         args.shout_d,
    //         &encoding_scheme
    //     ).unwrap();
    // drop(_span);

    // // Commit to witness
    // let _span = tracing::debug_span!("commit").entered();
    // let prover = 
    //     SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::commit(
    //         witness_lifted.clone(),
    //         args.inv_log_rate, 
    //         &encoding_scheme,
    //         &mut preprocessed_circuit.transcript,
    //         args.num_fri_queries,
    //         witness_fri_folding_arities.clone()
    //     );
    // drop(_span);

    // // Prove
    // let _span = tracing::debug_span!("proof gen").entered();
    // let mut verifier_transcript = 
    //     SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
    //         preprocessed_circuit.clone(),
    //         &witness_lifted,
    //         prover.basefold_witness,
    //     ).unwrap();
    // drop(_span);

    // // save proof to file
    // let proof_fname = format!(
    //     "snark_shout_d_{}_log_n_gates_{}_basefold_proof.bin", 
    //     args.shout_d, args.log_n_gates
    // );
    // verifier_transcript.save_proof(&proof_fname).unwrap();

    // // Verify
    // let _span = tracing::debug_span!("verify").entered();
    // SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::verify(
    //     preprocessed_circuit,
    //     &mut verifier_transcript, 
    //     args.num_fri_queries, 
    //     witness_fri_folding_arities,
    //     &encoding_scheme,
    // ).unwrap();
    // drop(_span);
}

fn main() {
    let args = Args::parse();
    let pcs_backend: &str = &args.pcs_backend;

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
    println!("swifft circuit num gates: {}", compiled_circuit.z.len());
    
    drop(_span);

    // Calculate the packed dimensions for address poly
    let addr_flattened_len = compiled_circuit.A.len() * compiled_circuit.A[0].len(); 
    let addr_packed_len = addr_flattened_len / (1 << K::LOG_DEGREE); 
    // Round up to next power of two to ensure it's a valid size for RandomFoldableCode
    let addr_packed_len_padded = addr_packed_len.next_power_of_two();
    let addr_packed_log_n = addr_packed_len_padded.ilog2() as usize; 

    let encoding_scheme = RandomFoldableCode::new(addr_packed_log_n, args.inv_log_rate, RFC_SEED);

    let d = 5;

    let _span = tracing::debug_span!("preprocess").entered();
    let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>> = 
        preprocess_circuit_fri_binius::<F, K, MT, FRIBinius<F, K, MT>>(
            compiled_circuit.clone(), 
            args.inv_log_rate, 
            args.num_fri_queries, 
            None,
            d,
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
            None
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
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    // Verify
    let _span = tracing::debug_span!("verify").entered();
    SpeedySpartanFRIBinius::<F, K, MT, FRIBinius<F, K, MT>, BatchedFRIBinius<F, K, MT>>::verify(
        preprocessed_circuit,
        &mut verifier_transcript, 
        args.num_fri_queries, 
        None,
        &encoding_scheme,
    ).unwrap();
    drop(_span);

    // match pcs_backend {
    //     "fri_binius" => prove_and_verify_fri_binius(args),
    //     "basefold" => prove_and_verify_basefold(args),
    //     _ => panic!(),
    // }
}