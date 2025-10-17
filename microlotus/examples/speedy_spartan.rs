use rand::{rngs::StdRng, SeedableRng};
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
    iopp::{
        random_foldable_code::RandomFoldableCode,
        merkle_tree::MerkleTreeKeccak,
    },
    core::transcript::ProverTranscript,
    snark::{
        speedy_spartan::{SpeedySpartan, SpeedySpartanProver},
        circuit::{Circuit, Gate, plonkish_satisfiability_check},
    },
    pcs::basefold::Basefold,
};

type F = FermatTower<FermatPrimeField>;
type MT = MerkleTreeKeccak;

const INV_LOG_RATE: usize = 1;
const NUM_FRI_QUERIES: usize = 10;
const LOG_CIRCUIT_SIZE: usize = 6;
const NUM_IO_GATES: usize = 2;

fn main() {
    // let mut rng = StdRng::seed_from_u64(0u64);

    // let _guard = tracing_profile::init_tracing().unwrap();

    // let _span = tracing::debug_span!("build circuit").entered();

    // let circuit_size = 1 << LOG_CIRCUIT_SIZE;
    // let num_io_gates = NUM_IO_GATES;
    // let circuit_size_excluding_io = circuit_size - num_io_gates;

    // let mut gates = vec![
    //     Gate::<F>::constant(F::random(&mut rng)),
    //     Gate::<F>::constant(F::random(&mut rng)),
    // ];
    // for i in 0..circuit_size_excluding_io {
    //     if i % 2 == 0 { gates.push(Gate::<F>::mul(i, i)); } 
    //     else { gates.push(Gate::<F>::add(i, i)); }
    // }
    // let circuit = Circuit::new(gates);

    // drop(_span);

    // let _span = tracing::debug_span!("check plonkish circuit satisfiability").entered();
    // assert!(plonkish_satisfiability_check(
    //     &circuit.A, 
    //     &circuit.B, 
    //     &circuit.C, 
    //     &circuit.z, 
    //     &circuit.q_m, 
    //     &circuit.q_l, 
    //     &circuit.q_r, 
    //     &circuit.q_o, 
    //     &circuit.q_c
    // ));
    // drop(_span);

    // let _span = tracing::debug_span!("init encoding schemes").entered();

    // let mut prover_transcript = ProverTranscript::<F>::new(0u64);

    // let fri_log_size_address = (circuit.A.len().ilog2() as usize) * 2; 
    // let fri_log_size_witness = circuit.A.len().ilog2() as usize;

    // let encoding_scheme_address = RandomFoldableCode::new(fri_log_size_address, INV_LOG_RATE, &mut rng);
    // let encoding_scheme_witness = RandomFoldableCode::new(fri_log_size_witness, INV_LOG_RATE, &mut rng);

    // drop(_span);

    // let _span = tracing::debug_span!("commit").entered();

    // let prover = SpeedySpartan::<F, MerkleTreeKeccak, Basefold<F, MerkleTreeKeccak>>::commit(
    //     circuit.clone(),
    //     INV_LOG_RATE, 
    //     &encoding_scheme_witness,
    //     &encoding_scheme_address,
    //     &mut prover_transcript,
    //     NUM_FRI_QUERIES
    // );

    // drop(_span);

    // let _span = tracing::debug_span!("prove").entered();

    // SpeedySpartan::<F, MT, Basefold<F, MT>>::prove_non_interactive(
    //     circuit.clone(),
    //     &circuit.z,
    //     &mut prover_transcript,
    //     prover.basefold_witness,
    //     prover.basefold_A,
    //     prover.basefold_B,
    //     prover.basefold_C,
    // ).unwrap();
    
    // drop(_span);

    // let _span = tracing::debug_span!("verify").entered();

    // let mut verifier_transcript = prover_transcript.to_verifier();
    // SpeedySpartan::<F, MT, Basefold<F, MT>>::verify_non_interactive(
    //     &circuit,
    //     &mut verifier_transcript, 
    //     NUM_FRI_QUERIES, 
    //     &encoding_scheme_witness,
    //     &encoding_scheme_address,
    // ).unwrap();

    // drop(_span);
}