use rand::{rngs::StdRng, SeedableRng};
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak,},
    snark::{speedy_spartan::SpeedySpartanProver, speedy_spartan_basefold::SpeedySpartanBasefold, plonkish_circuit::PlonkishCircuit, preprocessor::{preprocess_plonkish_circuit_basefold, PreprocessedPlonkishCircuit}, gate::Gate},
    pcs::basefold::Basefold,
};

type F = FermatPrimeField;
type K = FermatTower<F>;
type MT = MerkleTreeKeccak;

// FRI parameters
const INV_LOG_RATE: usize = 1;
const NUM_FRI_QUERIES: usize = 10;

// Circuit parameters
const LOG_N_GATES: usize = 6;
const N_GATES: usize = 1 << LOG_N_GATES;
const NUM_IO_GATES: usize = 2;
const N_GATES_EXCLUDING_IO: usize = N_GATES - NUM_IO_GATES;

fn main() {
    // let mut rng = StdRng::seed_from_u64(0u64);

    // // IO gates
    // let (input_a, input_b) = (K::random(&mut rng), K::random(&mut rng));
    // let mut gates = vec![Gate::<K>::io(input_a), Gate::<K>::io(input_b)];

    // // Add/Mul Gates
    // for i in 0..N_GATES_EXCLUDING_IO {
    //     if i % 2 == 0 { gates.push(Gate::<K>::mul(i, i)); } 
    //     else { gates.push(Gate::<K>::add(i, i)); }
    // }

    // let circuit = PlonkishCircuit::new(gates);
    // let witness = circuit.z.clone();

    // let witness_log_size = witness.len().ilog2() as usize;
    // let addr_poly_log_size = (circuit.A.len().ilog2() as usize) + circuit.A[0].len().ilog2() as usize;

    // // encoding scheme for preprocessing/circuit commitment
    // let encoding_scheme_address = 
    //     RandomFoldableCode::new(addr_poly_log_size, INV_LOG_RATE, &mut rng);

    // // Preprocess/commit to circuit
    // let mut preprocessed_circuit: PreprocessedCircuit<F, K, MT, Basefold<K, MT>> = 
    //     preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(
    //         circuit.clone(), 
    //         INV_LOG_RATE, 
    //         NUM_FRI_QUERIES, 
    //         &encoding_scheme_address
    //     ).unwrap();
    
    // // encoding scheme for witness commitment
    // let encoding_scheme_witness = 
    //     RandomFoldableCode::new(witness_log_size, INV_LOG_RATE, &mut rng);

    // // Commit to witness
    // let prover = 
    //     SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::commit(
    //         witness,
    //         INV_LOG_RATE, 
    //         &encoding_scheme_witness,
    //         &mut preprocessed_circuit.transcript,
    //         NUM_FRI_QUERIES
    //     );

    // // Prove
    // let mut verifier_transcript = 
    //     SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::prove_non_interactive(
    //         preprocessed_circuit.clone(),
    //         &circuit.z,
    //         prover.basefold_witness,
    //     ).unwrap();

    // // Verify
    // SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::verify_non_interactive(
    //     preprocessed_circuit,
    //     &mut verifier_transcript, 
    //     NUM_FRI_QUERIES, 
    //     &encoding_scheme_witness,
    //     &encoding_scheme_address,
    // ).unwrap();

    // println!("Proof Verification successful");
}