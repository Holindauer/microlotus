use clap::Parser;
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, extension_field::ExtensionField},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak,},
    snark::{
        speedy_spartan::SpeedySpartanProver, 
        speedy_spartan_ring_switched_basefold::SpeedySpartanRingSwitchedBasefold, 
        preprocessor::{preprocess_circuit_ring_switched_basefold, PreprocessedCircuit}, 
    },
    compiler::circuit::{Circuit, example_circuit_log_k_valid},
    pcs::{
        ring_switching::{lift_unpacked_mle_coeffs, pack_mle}, 
        ring_switched_basefold::RingSwitchedBasefold, 
        batched_ring_switched_basefold::BatchedRingSwitchedBasefold,
    }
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

fn main() {
    let args = Args::parse();

    let d = 3;

    let _guard = tracing_profile::init_tracing().unwrap();

    let compiled_circuit: Circuit<F, K> = example_circuit_log_k_valid::<F, K>(9);

    // Calculate the packed dimensions for address poly
    let addr_flattened_len = compiled_circuit.A.len() * compiled_circuit.A[0].len(); 
    let addr_packed_len = addr_flattened_len / (1 << K::LOG_DEGREE); 
    let addr_packed_log_n = addr_packed_len.ilog2() as usize; 

    let witness_lifted = lift_unpacked_mle_coeffs(&compiled_circuit.z);
    let witness_packed = pack_mle(&compiled_circuit.z);

    let witness_fri_folding_arities = None;
    let address_fri_folding_arities = None;

    let encoding_scheme = RandomFoldableCode::new(addr_packed_log_n, args.inv_log_rate, RFC_SEED);

    let _span = tracing::debug_span!("preprocess").entered();
    let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, RingSwitchedBasefold<F, K, MT>, BatchedRingSwitchedBasefold<F, K, MT>> = 
        preprocess_circuit_ring_switched_basefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>>(
            compiled_circuit.clone(), 
            args.inv_log_rate, 
            args.num_fri_queries, 
            address_fri_folding_arities.clone(),
            d,
            &encoding_scheme
        ).unwrap();
    drop(_span);

    // Commit to witness
    let _span = tracing::debug_span!("commit").entered();
    let prover = 
    SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>, BatchedRingSwitchedBasefold<F, K, MT>>::commit(
            witness_packed,
            args.inv_log_rate, 
            &encoding_scheme,
            &mut preprocessed_circuit.transcript,
            args.num_fri_queries,
            witness_fri_folding_arities.clone()
        );
    drop(_span);

    // Prove
    let _span = tracing::debug_span!("proof gen").entered();
    let mut verifier_transcript = 
    SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>, BatchedRingSwitchedBasefold<F, K, MT>>::prove_non_interactive(
            preprocessed_circuit.clone(),
            &witness_lifted,
            prover.rs_basefold_witness,
        ).unwrap();
    drop(_span);

    // save proof to file
    verifier_transcript.save_proof(&args.proof_file).unwrap();

    // Verify
    let _span = tracing::debug_span!("verify").entered();
    SpeedySpartanRingSwitchedBasefold::<F, K, MT, RingSwitchedBasefold<F, K, MT>, BatchedRingSwitchedBasefold<F, K, MT>>::verify_non_interactive(
        preprocessed_circuit,
        &mut verifier_transcript, 
        args.num_fri_queries, 
        witness_fri_folding_arities,
        &encoding_scheme,
    ).unwrap();
    drop(_span);
}
