use crate::{
    field::{Field, extension_field::ExtensionField},
    core::{transcript::ProverTranscript, utils::{flatten_matrix, Error, d_dim_one_hot_matrix}},
    iopp::{merkle_tree::MerkleTree, random_foldable_code::RandomFoldableCode},
    snark::{circuit::Circuit},
    pcs::{basefold::Basefold, ring_switched_basefold::RingSwitchedBasefold, pcs::PCSProver, ring_switching::{pack_mle, lift_unpacked_mle_coeffs, lift_subfield_matrix_elements}},
};
use std::{marker::PhantomData, usize};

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

    // TODO rm later
    pub pcs_addr_A: PCS,
    pub pcs_addr_B: PCS,
    pub pcs_addr_C: PCS,

    pub pcs_addr_A_d: Vec<PCS>,
    pub pcs_addr_B_d: Vec<PCS>,
    pub pcs_addr_C_d: Vec<PCS>,


    // TODO rm later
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
    _phantom: PhantomData<&'a (F, MT)>,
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
    let log_n = addr_A.len().ilog2() as usize;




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
                let mut pcs = Basefold::<'_, K, MT>::new(log_n, inv_log_rate, num_fri_queries);
                pcs.commit(&addr_M_d[i], &random_foldable_code, &mut transcript).unwrap();
                pcs
            }).collect::<Vec<Basefold<'_, K, MT>>>()
        );
    }


    let mut pcs_addr_A = Basefold::<'_, K, MT>::new(log_n, inv_log_rate, num_fri_queries);
    let mut pcs_addr_B = Basefold::<'_, K, MT>::new(log_n, inv_log_rate, num_fri_queries);
    let mut pcs_addr_C = Basefold::<'_, K, MT>::new(log_n, inv_log_rate, num_fri_queries);

    pcs_addr_A.commit(&addr_A, &random_foldable_code, &mut transcript)?;
    pcs_addr_B.commit(&addr_B, &random_foldable_code, &mut transcript)?;
    pcs_addr_C.commit(&addr_C, &random_foldable_code, &mut transcript)?;

    Ok(PreprocessedCircuit { 
        transcript, 
        pcs_addr_A, pcs_addr_B, pcs_addr_C,  // TODO remove later
        pcs_addr_A_d, pcs_addr_B_d, pcs_addr_C_d,
        addr_A, addr_B, addr_C, 
        addr_A_d, addr_B_d, addr_C_d,
        q_m,
        m, 
        n, 
        d,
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

    // compute address polynomials 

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

    // Commit
    let unpacked_log_n = addr_A.len().ilog2() as usize;
    let mut pcs_addr_A = RingSwitchedBasefold::<'_, F, K, MT>::new(unpacked_log_n, inv_log_rate, num_fri_queries);
    let mut pcs_addr_B = RingSwitchedBasefold::<'_, F, K, MT>::new(unpacked_log_n, inv_log_rate, num_fri_queries);
    let mut pcs_addr_C = RingSwitchedBasefold::<'_, F, K, MT>::new(unpacked_log_n, inv_log_rate, num_fri_queries);

    pcs_addr_A.commit(&pack_mle(&addr_A), &random_foldable_code, &mut transcript)?;
    pcs_addr_B.commit(&pack_mle(&addr_B), &random_foldable_code, &mut transcript)?;
    pcs_addr_C.commit(&pack_mle(&addr_C), &random_foldable_code, &mut transcript)?;

    Ok(PreprocessedCircuit { 
        transcript, 

        pcs_addr_A, pcs_addr_B, pcs_addr_C,  // TODO remove later

        
        pcs_addr_A_d, 
        pcs_addr_B_d, 
        pcs_addr_C_d,


        addr_A: lift_unpacked_mle_coeffs(&addr_A),
        addr_B: lift_unpacked_mle_coeffs(&addr_B), 
        addr_C: lift_unpacked_mle_coeffs(&addr_C),

        addr_A_d: lift_subfield_matrix_elements(&addr_A_d),
        addr_B_d: lift_subfield_matrix_elements(&addr_B_d),
        addr_C_d: lift_subfield_matrix_elements(&addr_C_d),


        q_m: lift_unpacked_mle_coeffs(&q_m), 
        m, n,
        d,
        _phantom: PhantomData 
    })
}
