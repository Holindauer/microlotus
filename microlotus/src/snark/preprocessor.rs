use crate::{
    field::{Field, extension_field::ExtensionField},
    core::{transcript::ProverTranscript, utils::{flatten_matrix, Error, d_dim_one_hot_matrix}},
    iopp::{merkle_tree::MerkleTree, random_foldable_code::RandomFoldableCode},
    snark::{circuit::Circuit},
    pcs::{basefold::Basefold, ring_switched_basefold::RingSwitchedBasefold, pcs::PCSProver, ring_switching::{pack_mle, lift_unpacked_mle_coeffs, lift_subfield_matrix_elements}},
};
use std::{marker::PhantomData, usize};
use rand::{rngs::StdRng, SeedableRng};

/// The SpeedySpartan preprocessing phase happens prior to online proof generation and
/// is responsible for making commitments to the arithmetized circuit polynomials.
/// The preprocessor is a trusted party in the context of speedy spartan proof generation.
/// Commitments made by the preprocessor are assumed to be correct for a given circuit.
#[derive(Clone)]
#[allow(non_snake_case)]
pub struct PreprocessedCircuit<'a, F, K, MT, PCS>
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    pub transcript: ProverTranscript<K>,
    pub pcs_addr_A_d: Vec<PCS>,
    pub pcs_addr_B_d: Vec<PCS>,
    pub pcs_addr_C_d: Vec<PCS>,

    // TODO rm, these are the same information as the addr_A_d, addr_B_d, addr_C_d fields
    // TODO and can be compute using kronecker product from them
    pub addr_A: Vec<K>,
    pub addr_B: Vec<K>,
    pub addr_C: Vec<K>,

    pub addr_A_d: Vec<Vec<K>>,
    pub addr_B_d: Vec<Vec<K>>,
    pub addr_C_d: Vec<Vec<K>>,
    pub q_m: Vec<K>,
    pub m: usize,
    pub n: usize,
    pub d: usize,
    pub log_witness: usize,            // log of witness MLE arity
    pub log_t: usize,                  // log T (cycle bits)
    pub log_k_per_chunk: usize,        // log K / d (per address chunk)
    _phantom: PhantomData<&'a (F, MT)>,
}

impl<'a, F, K, MT, PCS> PreprocessedCircuit<'a, F, K, MT, PCS> 
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    pub fn log_addr_total(&self) -> usize {
        self.log_t + self.log_k_per_chunk
    }
}

/// Makes commitments to the the arithmetized circuit polynomials. Returns a prover
/// transcript containing the serialized commitments, along with the pcs instances that
/// generated the commitments. The prover recieves the transcript and pcs provers at the
/// start of the online proof generation phase.
#[allow(non_snake_case)]
pub fn preprocess_circuit_basefold<'a, F, K, MT, PCS>(
    circuit: Circuit<K>,
    inv_log_rate: usize,
    num_fri_queries: usize,
    d: usize,
    random_foldable_code: &'a RandomFoldableCode<K>
) -> Result<PreprocessedCircuit<'a, F, K, MT, Basefold<'a, K, MT>>, Error> 
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    let mut transcript = ProverTranscript::<K>::new(0u64);

    let (A, B, C, q_m) = (circuit.A, circuit.B, circuit.C, circuit.q_m); 
    let (m, n) = (A.len(), A[0].len());  // num constraints, num witness elms + io

    let (addr_A, addr_B, addr_C) = (flatten_matrix(&A), flatten_matrix(&B), flatten_matrix(&C)); 
    let _log_n = addr_A.len().ilog2() as usize;

    // Derive PCS arities for general-d
    let log_t = m.ilog2() as usize;  // log T (cycle bits)
    let log_k = n.ilog2() as usize;  // log K (address table size)
    assert!(log_k % d == 0, "log_k must be divisible by d for general-d address chunks");
    let log_k_per_chunk = log_k / d;
    let log_witness = n.ilog2() as usize;  // log of witness MLE arity

    // one hot matrices for each read access pattern in A B C
    let A_d = d_dim_one_hot_matrix::<K>(&circuit.raw_addresses_A, m, d);
    let B_d = d_dim_one_hot_matrix::<K>(&circuit.raw_addresses_B, m, d);
    let C_d = d_dim_one_hot_matrix::<K>(&circuit.raw_addresses_C, m, d);

    // flatten each M_d into d addr_M polynomials
    let addr_A_d = (0..d).map(|i| flatten_matrix(&A_d[i])).collect::<Vec<Vec<K>>>();
    let addr_B_d = (0..d).map(|i| flatten_matrix(&B_d[i])).collect::<Vec<Vec<K>>>();
    let addr_C_d = (0..d).map(|i| flatten_matrix(&C_d[i])).collect::<Vec<Vec<K>>>();

    let (mut pcs_addr_A_d, mut pcs_addr_B_d, mut pcs_addr_C_d) = 
        (Vec::with_capacity(d), Vec::with_capacity(d), Vec::with_capacity(d));

    for (addr_M_d, pcs_M_d) in [(&addr_A_d, &mut pcs_addr_A_d), (&addr_B_d, &mut pcs_addr_B_d), (&addr_C_d, &mut pcs_addr_C_d)] {
        // instanitate and commit to each of the d addr_M_i polynomials
        pcs_M_d.extend(
            (0..d).map(|i| {
                println!("addr_M_d[i].len(): {:?}", addr_M_d[i].len().ilog2());
                let mut pcs = Basefold::<'_, K, MT>::new(addr_A_d[0].len().ilog2() as usize, inv_log_rate, num_fri_queries);
                pcs.commit(&addr_M_d[i], &random_foldable_code, &mut transcript).unwrap();
                pcs
            }).collect::<Vec<Basefold<'_, K, MT>>>()
        );
    }

    Ok(PreprocessedCircuit { 
        transcript, 
        pcs_addr_A_d, pcs_addr_B_d, pcs_addr_C_d,
        addr_A, addr_B, addr_C, 
        addr_A_d, addr_B_d, addr_C_d,
        q_m,
        m, 
        n, 
        d,
        log_witness,
        log_t,
        log_k_per_chunk,
        _phantom: PhantomData 
    })
}

/// Accepts a circuit over the subfield. Commitments are made to the packed aritmetized 
/// circuit polynomials and are expected to be proven using ring switched basefold.
/// 
/// The arithmetized circuit polynomails are in unpacked lifted representation.
#[allow(non_snake_case)]
pub fn preprocess_circuit_ring_switched_basefold<'a, F, K, MT, PCS>(
    circuit: Circuit<F>,
    inv_log_rate: usize,
    num_fri_queries: usize,
    d: usize,
    random_foldable_code: &'a RandomFoldableCode<K>
) -> Result<PreprocessedCircuit<'a, F, K, MT, RingSwitchedBasefold<'a, F, K, MT>>, Error> 
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    let mut transcript = ProverTranscript::<K>::new(0u64);

    // get polynomials/matrices from arithmetized circuit
    let (A, B, C, q_m) = (circuit.A, circuit.B, circuit.C, circuit.q_m); 
    let (m, n) = (A.len(), A[0].len());  // num constraints, num witness elms + io

    // Derive PCS arities for general-d
    let log_t = m.ilog2() as usize;  // log T (cycle bits)
    let log_k = n.ilog2() as usize;  // log K (address table size)
    assert!(log_k % d == 0, "log_k must be divisible by d for general-d address chunks");
    let log_k_per_chunk = log_k / d;
    let log_witness = n.ilog2() as usize;  // log of witness MLE arity

    // one hot matrices for each read access pattern in A B C
    let A_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_A, m, d);
    let B_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_B, m, d);
    let C_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_C, m, d);

    // flatten each M_d into d addr_M polynomials
    let addr_A_d = (0..d).map(|i| flatten_matrix(&A_d[i])).collect::<Vec<Vec<F>>>();
    let addr_B_d = (0..d).map(|i| flatten_matrix(&B_d[i])).collect::<Vec<Vec<F>>>();
    let addr_C_d = (0..d).map(|i| flatten_matrix(&C_d[i])).collect::<Vec<Vec<F>>>();

    // for each matrix M, commit to each of the d addr_M_i polynomials
    let unpacked_log_n = addr_A_d[0].len().ilog2() as usize;

    let (mut pcs_addr_A_d, mut pcs_addr_B_d, mut pcs_addr_C_d) = 
        (Vec::with_capacity(d), Vec::with_capacity(d), Vec::with_capacity(d));

    for (addr_M_d, pcs_M_d) in [(&addr_A_d, &mut pcs_addr_A_d), (&addr_B_d, &mut pcs_addr_B_d), (&addr_C_d, &mut pcs_addr_C_d)] {
        // instanitate and commit to each of the d addr_M_i polynomials
        pcs_M_d.extend(
            (0..d).map(|i| {
                let mut pcs = RingSwitchedBasefold::<'_, F, K, MT>::new(unpacked_log_n, inv_log_rate, num_fri_queries);
                pcs.commit(&pack_mle(&addr_M_d[i]), &random_foldable_code, &mut transcript).unwrap();
                pcs
            }).collect::<Vec<RingSwitchedBasefold<'_, F, K, MT>>>()
        );
    }

    let (addr_A, addr_B, addr_C) = (flatten_matrix(&A), flatten_matrix(&B), flatten_matrix(&C)); 

    Ok(PreprocessedCircuit { 
        transcript, 
        pcs_addr_A_d, pcs_addr_B_d, pcs_addr_C_d,
        addr_A: lift_unpacked_mle_coeffs(&addr_A),
        addr_B: lift_unpacked_mle_coeffs(&addr_B), 
        addr_C: lift_unpacked_mle_coeffs(&addr_C),
        addr_A_d: lift_subfield_matrix_elements(&addr_A_d),
        addr_B_d: lift_subfield_matrix_elements(&addr_B_d),
        addr_C_d: lift_subfield_matrix_elements(&addr_C_d),
        q_m: lift_unpacked_mle_coeffs(&q_m), 
        m, n, d,
        log_witness,
        log_t,
        log_k_per_chunk,
        _phantom: PhantomData 
    })
}
