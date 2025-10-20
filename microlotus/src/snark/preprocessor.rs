use crate::{
    field::{Field, extension_field::ExtensionField},
    core::{transcript::ProverTranscript, utils::{flatten_matrix, Error}},
    iopp::{merkle_tree::MerkleTree, random_foldable_code::RandomFoldableCode},
    snark::{plonkish_circuit::PlonkishCircuit, arithmetic_circuit::ArithmeticCircuit},
    pcs::{basefold::Basefold, ring_switched_basefold::RingSwitchedBasefold, pcs::PCSProver, ring_switching::{pack_mle, lift_unpacked_mle_coeffs, lift_subfield_matrix_elements}},
};
use std::{marker::PhantomData, usize};

/// The SpeedySpartan preprocessing phase happens prior to online proof generation and
/// is responsible for making commitments to the arithmetized circuit polynomials.
/// The preprocessor is a trusted party in the context of speedy spartan proof generation.
/// Commitments made by the preprocessor are assumed to be correct for a given circuit.
#[derive(Clone)]
#[allow(non_snake_case)]
pub struct PreprocessedPlonkishCircuit<'a, F, K, MT, PCS>
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    pub transcript: ProverTranscript<K>,
    pub pcs_addr_A: PCS,
    pub pcs_addr_B: PCS,
    pub pcs_addr_C: PCS,
    pub addr_A: Vec<K>,
    pub addr_B: Vec<K>,
    pub addr_C: Vec<K>,
    pub A: Vec<Vec<K>>,
    pub B: Vec<Vec<K>>,
    pub C: Vec<Vec<K>>,
    pub q_l: Vec<K>,
    pub q_r: Vec<K>,
    pub q_o: Vec<K>,
    pub q_m: Vec<K>,
    pub q_c: Vec<K>,
    _phantom: PhantomData<&'a (F, MT)>,
}

/// The SpeedySpartan preprocessing phase happens prior to online proof generation and
/// is responsible for making commitments to the arithmetized circuit polynomials.
/// The preprocessor is a trusted party in the context of speedy spartan proof generation.
/// Commitments made by the preprocessor are assumed to be correct for a given circuit.
#[derive(Clone)]
#[allow(non_snake_case)]
pub struct PreprocessedArithmeticCircuit<'a, F, K, MT, PCS>
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    pub transcript: ProverTranscript<K>,
    pub pcs_addr_A: PCS,
    pub pcs_addr_B: PCS,
    pub pcs_addr_C: PCS,
    pub addr_A: Vec<K>,
    pub addr_B: Vec<K>,
    pub addr_C: Vec<K>,
    pub A: Vec<Vec<K>>,
    pub B: Vec<Vec<K>>,
    pub C: Vec<Vec<K>>,
    pub q_m: Vec<K>,
    _phantom: PhantomData<&'a (F, MT)>,
}

// TODO can this function be made generic?

/// Makes commitments to the the arithmetized circuit polynomials. Returns a prover
/// transcript containing the serialized commitments, along with the pcs instances that
/// generated the commitments. The prover recieves the transcript and pcs provers at the
/// start of the online proof generation phase.
#[allow(non_snake_case)]
pub fn preprocess_plonkish_circuit_basefold<'a, F, K, MT, PCS>(
    circuit: PlonkishCircuit<K>,
    inv_log_rate: usize,
    num_fri_queries: usize,
    random_foldable_code: &'a RandomFoldableCode<K>
) -> Result<PreprocessedPlonkishCircuit<'a, F, K, MT, Basefold<'a, K, MT>>, Error> 
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    let mut transcript = ProverTranscript::<K>::new(0u64);

    let (A, B, C) = (circuit.A, circuit.B, circuit.C); 
    let (q_l, q_r, q_o, q_m, q_c) = (circuit.q_l, circuit.q_r, circuit.q_o, circuit.q_m, circuit.q_c);

    // TODO, unnecessary clone, an algorithm change can eliminate the need to store M and addr_M
    let (addr_A, addr_B, addr_C) = (flatten_matrix(&A), flatten_matrix(&B), flatten_matrix(&C)); 
    let log_n = addr_A.len().ilog2() as usize;

    let mut pcs_addr_A = Basefold::<'_, K, MT>::new(log_n, inv_log_rate, num_fri_queries);
    let mut pcs_addr_B = Basefold::<'_, K, MT>::new(log_n, inv_log_rate, num_fri_queries);
    let mut pcs_addr_C = Basefold::<'_, K, MT>::new(log_n, inv_log_rate, num_fri_queries);

    pcs_addr_A.commit(&addr_A, &random_foldable_code, &mut transcript)?;
    pcs_addr_B.commit(&addr_B, &random_foldable_code, &mut transcript)?;
    pcs_addr_C.commit(&addr_C, &random_foldable_code, &mut transcript)?;

    Ok(PreprocessedPlonkishCircuit { 
        transcript, 
        pcs_addr_A, pcs_addr_B, pcs_addr_C, 
        addr_A, addr_B, addr_C,
        A, B, C,
        q_l, q_r, q_o, q_m, q_c,
        _phantom: PhantomData 
    })
}

/// Accepts a circuit over the subfield. Commitments are made to the packed aritmetized 
/// circuit polynomials and are expected to be proven using ring switched basefold.
/// 
/// The arithmetized circuit polynomails are in unpacked lifted representation.
#[allow(non_snake_case)]
pub fn preprocess_plonkish_circuit_ring_switched_basefold<'a, F, K, MT, PCS>(
    circuit: PlonkishCircuit<F>,
    inv_log_rate: usize,
    num_fri_queries: usize,
    random_foldable_code: &'a RandomFoldableCode<K>
) -> Result<PreprocessedPlonkishCircuit<'a, F, K, MT, RingSwitchedBasefold<'a, F, K, MT>>, Error> 
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    let mut transcript = ProverTranscript::<K>::new(0u64);

    // get polynomials/matrices from arithmetized circuit
    let (A, B, C) = (circuit.A, circuit.B, circuit.C); 
    let (q_l, q_r, q_o, q_m, q_c) = (circuit.q_l, circuit.q_r, circuit.q_o, circuit.q_m, circuit.q_c);

    // compute address polynomials d=1
    // TODO this memory allocation is unnecessary, we can compute the address polynomials on the fly
    let (addr_A, addr_B, addr_C) = (flatten_matrix(&A), flatten_matrix(&B), flatten_matrix(&C)); 

    // Commit
    let unpacked_log_n = addr_A.len().ilog2() as usize;
    let mut pcs_addr_A = RingSwitchedBasefold::<'_, F, K, MT>::new(unpacked_log_n, inv_log_rate, num_fri_queries);
    let mut pcs_addr_B = RingSwitchedBasefold::<'_, F, K, MT>::new(unpacked_log_n, inv_log_rate, num_fri_queries);
    let mut pcs_addr_C = RingSwitchedBasefold::<'_, F, K, MT>::new(unpacked_log_n, inv_log_rate, num_fri_queries);

    pcs_addr_A.commit(&pack_mle(&addr_A), &random_foldable_code, &mut transcript)?;
    pcs_addr_B.commit(&pack_mle(&addr_B), &random_foldable_code, &mut transcript)?;
    pcs_addr_C.commit(&pack_mle(&addr_C), &random_foldable_code, &mut transcript)?;

    Ok(PreprocessedPlonkishCircuit { 
        transcript, 
        pcs_addr_A, pcs_addr_B, pcs_addr_C, 
        addr_A: lift_unpacked_mle_coeffs(&addr_A),
        addr_B: lift_unpacked_mle_coeffs(&addr_B), 
        addr_C: lift_unpacked_mle_coeffs(&addr_C),
        A: lift_subfield_matrix_elements(&A), 
        B: lift_subfield_matrix_elements(&B), 
        C: lift_subfield_matrix_elements(&C), 
        q_l: lift_unpacked_mle_coeffs(&q_l), 
        q_r: lift_unpacked_mle_coeffs(&q_r), 
        q_o: lift_unpacked_mle_coeffs(&q_o), 
        q_m: lift_unpacked_mle_coeffs(&q_m), 
        q_c: lift_unpacked_mle_coeffs(&q_c),
        _phantom: PhantomData 
    })
}

/// Makes commitments to the the arithmetized circuit polynomials. Returns a prover
/// transcript containing the serialized commitments, along with the pcs instances that
/// generated the commitments. The prover recieves the transcript and pcs provers at the
/// start of the online proof generation phase.
#[allow(non_snake_case)]
pub fn preprocess_arithmetic_circuit_basefold<'a, F, K, MT, PCS>(
    circuit: ArithmeticCircuit<K>,
    inv_log_rate: usize,
    num_fri_queries: usize,
    random_foldable_code: &'a RandomFoldableCode<K>
) -> Result<PreprocessedArithmeticCircuit<'a, F, K, MT, Basefold<'a, K, MT>>, Error> 
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    let mut transcript = ProverTranscript::<K>::new(0u64);

    let (A, B, C) = (circuit.A, circuit.B, circuit.C); 
    let q_m = circuit.q_m;

    // TODO, unnecessary clone, an algorithm change can eliminate the need to store M and addr_M
    let (addr_A, addr_B, addr_C) = (flatten_matrix(&A), flatten_matrix(&B), flatten_matrix(&C)); 
    let log_n = addr_A.len().ilog2() as usize;

    let mut pcs_addr_A = Basefold::<'_, K, MT>::new(log_n, inv_log_rate, num_fri_queries);
    let mut pcs_addr_B = Basefold::<'_, K, MT>::new(log_n, inv_log_rate, num_fri_queries);
    let mut pcs_addr_C = Basefold::<'_, K, MT>::new(log_n, inv_log_rate, num_fri_queries);

    pcs_addr_A.commit(&addr_A, &random_foldable_code, &mut transcript)?;
    pcs_addr_B.commit(&addr_B, &random_foldable_code, &mut transcript)?;
    pcs_addr_C.commit(&addr_C, &random_foldable_code, &mut transcript)?;

    Ok(PreprocessedArithmeticCircuit { 
        transcript, 
        pcs_addr_A, pcs_addr_B, pcs_addr_C, 
        addr_A, addr_B, addr_C,
        A, B, C,
        q_m,
        _phantom: PhantomData 
    })
}

/// Accepts a circuit over the subfield. Commitments are made to the packed aritmetized 
/// circuit polynomials and are expected to be proven using ring switched basefold.
/// 
/// The arithmetized circuit polynomails are in unpacked lifted representation.
#[allow(non_snake_case)]
pub fn preprocess_arithmetic_circuit_ring_switched_basefold<'a, F, K, MT, PCS>(
    circuit: ArithmeticCircuit<F>,
    inv_log_rate: usize,
    num_fri_queries: usize,
    random_foldable_code: &'a RandomFoldableCode<K>
) -> Result<PreprocessedArithmeticCircuit<'a, F, K, MT, RingSwitchedBasefold<'a, F, K, MT>>, Error> 
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    let mut transcript = ProverTranscript::<K>::new(0u64);

    // get polynomials/matrices from arithmetized circuit
    let (A, B, C) = (circuit.A, circuit.B, circuit.C); 
    let q_m = circuit.q_m;

    // compute address polynomials d=1
    // TODO this memory allocation is unnecessary, we can compute the address polynomials on the fly
    let (addr_A, addr_B, addr_C) = (flatten_matrix(&A), flatten_matrix(&B), flatten_matrix(&C)); 

    // Commit
    let unpacked_log_n = addr_A.len().ilog2() as usize;
    let mut pcs_addr_A = RingSwitchedBasefold::<'_, F, K, MT>::new(unpacked_log_n, inv_log_rate, num_fri_queries);
    let mut pcs_addr_B = RingSwitchedBasefold::<'_, F, K, MT>::new(unpacked_log_n, inv_log_rate, num_fri_queries);
    let mut pcs_addr_C = RingSwitchedBasefold::<'_, F, K, MT>::new(unpacked_log_n, inv_log_rate, num_fri_queries);

    pcs_addr_A.commit(&pack_mle(&addr_A), &random_foldable_code, &mut transcript)?;
    pcs_addr_B.commit(&pack_mle(&addr_B), &random_foldable_code, &mut transcript)?;
    pcs_addr_C.commit(&pack_mle(&addr_C), &random_foldable_code, &mut transcript)?;

    Ok(PreprocessedArithmeticCircuit { 
        transcript, 
        pcs_addr_A, pcs_addr_B, pcs_addr_C, 
        addr_A: lift_unpacked_mle_coeffs(&addr_A),
        addr_B: lift_unpacked_mle_coeffs(&addr_B), 
        addr_C: lift_unpacked_mle_coeffs(&addr_C),
        A: lift_subfield_matrix_elements(&A), 
        B: lift_subfield_matrix_elements(&B), 
        C: lift_subfield_matrix_elements(&C), 
        q_m: lift_unpacked_mle_coeffs(&q_m), 
        _phantom: PhantomData 
    })
}
