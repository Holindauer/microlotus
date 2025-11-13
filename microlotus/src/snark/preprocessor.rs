use crate::{
    field::{Field, extension_field::ExtensionField},
    core::{transcript::ProverTranscript, utils::{flatten_matrix, Error, d_dim_one_hot_matrix}},
    iopp::{merkle_tree::MerkleTree, random_foldable_code::RandomFoldableCode},
    compiler::circuit::Circuit,
    pcs::{
        basefold::Basefold, 
        batched_basefold::BatchedBasefold,
        ring_switched_basefold::RingSwitchedBasefold, 
        batched_ring_switched_basefold::BatchedRingSwitchedBasefold,
        pcs::{PCSProver, BatchedPCSProver},
        ring_switching::{pack_mle, lift_unpacked_mle_coeffs, lift_subfield_matrix_elements}
    },
};
use std::{marker::PhantomData, usize};

/// The SpeedySpartan preprocessing phase happens prior to online proof generation and
/// is responsible for making commitments to the arithmetized circuit polynomials.
/// The preprocessor is a trusted party in the context of speedy spartan proof generation.
/// Commitments made by the preprocessor are assumed to be correct for a given circuit.
#[derive(Clone)]
#[allow(non_snake_case)]
pub struct PreprocessedCircuit<'a, F, K, MT, PCS, BatchedPCS>
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
    BatchedPCS: BatchedPCSProver<'a, K, MT>,
{
    pub transcript: ProverTranscript<K>,
    pub pcs_addr_A_d: Vec<PCS>,
    pub pcs_addr_B_d: Vec<PCS>,
    pub pcs_addr_C_d: Vec<PCS>,

    pub batched_pcs_provers: Vec<BatchedPCS>,

    pub addr_A_d: Vec<Vec<K>>,
    pub addr_B_d: Vec<Vec<K>>,
    pub addr_C_d: Vec<Vec<K>>,
    pub q_m: Vec<K>,

    pub raw_addresses_A: Vec<usize>,
    pub raw_addresses_B: Vec<usize>,
    pub raw_addresses_C: Vec<usize>,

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
pub fn preprocess_circuit_basefold<'a, F, K, MT, PCS, BatchedPCS>(
    circuit: Circuit<F, K>,
    inv_log_rate: usize,
    num_fri_queries: usize,
    fri_folding_arities: Option<Vec<usize>>,
    d: usize,
    encoding_scheme: &'a RandomFoldableCode<K>
) -> Result<PreprocessedCircuit<'a, F, K, MT, Basefold<'a, K, MT>, BatchedBasefold<'a, K, MT>>, Error> 
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    let mut transcript = ProverTranscript::<K>::new(0u64);

    let q_m = circuit.q_m; 
    let (m, n) = (circuit.A.len(), circuit.A[0].len());  // num constraints, num witness elms + io

    let q_m_lifted = lift_unpacked_mle_coeffs(&q_m);

    let log_k = n.ilog2() as usize;
    assert!(log_k % d == 0);

    // one hot matrices for each read access pattern in A B C
    let A_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_A, m, d);
    let B_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_B, m, d);
    let C_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_C, m, d);

    // flatten and lift each M_d into d addr_M polynomials
    let addr_A_d: Vec<Vec<K>> = (0..d).map(|i| lift_unpacked_mle_coeffs(&flatten_matrix(&A_d[i]))).collect::<Vec<Vec<K>>>();
    let addr_B_d: Vec<Vec<K>> = (0..d).map(|i| lift_unpacked_mle_coeffs(&flatten_matrix(&B_d[i]))).collect::<Vec<Vec<K>>>();
    let addr_C_d: Vec<Vec<K>> = (0..d).map(|i| lift_unpacked_mle_coeffs(&flatten_matrix(&C_d[i]))).collect::<Vec<Vec<K>>>();

    // let (mut pcs_addr_A_d, mut pcs_addr_B_d, mut pcs_addr_C_d) = 
    //     (Vec::with_capacity(d), Vec::with_capacity(d), Vec::with_capacity(d));

    // for (addr_M_d, pcs_M_d) in [(&addr_A_d, &mut pcs_addr_A_d), (&addr_B_d, &mut pcs_addr_B_d), (&addr_C_d, &mut pcs_addr_C_d)] {
    //     // instanitate and commit to each of the d addr_M_i polynomials
    //     pcs_M_d.extend(
    //         (0..d).map(|i| {
    //             let mut pcs = Basefold::<'_, K, MT>::new(addr_A_d[0].len().ilog2() as usize, inv_log_rate, num_fri_queries, fri_folding_arities.clone());
    //             pcs.commit(&addr_M_d[i], &encoding_scheme, &mut transcript).unwrap();
    //             pcs
    //         }).collect::<Vec<Basefold<'_, K, MT>>>()
    //     );
    // }


    let mut batched_pcs_provers = Vec::with_capacity(d);

    for i in 0..d {

        let mut batched_basefold_prover = BatchedBasefold::<'_, K, MT>::new(
            addr_A_d[0].len().ilog2() as usize, 
            inv_log_rate, 
            num_fri_queries, 
            fri_folding_arities.clone()
        );

        let mles = vec![addr_A_d[i].clone(), addr_B_d[i].clone(), addr_C_d[i].clone()];

        batched_basefold_prover.commit(&mles, &encoding_scheme, &mut transcript).unwrap();

        batched_pcs_provers.push(batched_basefold_prover);
    }


    Ok(PreprocessedCircuit { 
        transcript, 
        pcs_addr_A_d: vec![], pcs_addr_B_d: vec![], pcs_addr_C_d: vec![], // ! remove this
        batched_pcs_provers,
        addr_A_d, addr_B_d, addr_C_d,
        q_m: q_m_lifted,
        raw_addresses_A: circuit.raw_addresses_A,
        raw_addresses_B: circuit.raw_addresses_B,
        raw_addresses_C: circuit.raw_addresses_C,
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
    circuit: Circuit<F, K>,
    inv_log_rate: usize,
    num_fri_queries: usize,
    fri_folding_arities: Option<Vec<usize>>,
    d: usize,
    random_foldable_code: &'a RandomFoldableCode<K>
) -> Result<PreprocessedCircuit<'a, F, K, MT, RingSwitchedBasefold<'a, F, K, MT>, BatchedRingSwitchedBasefold<'a, F, K, MT>>, Error> 
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    let mut transcript = ProverTranscript::<K>::new(0u64);

    // get polynomials/matrices from arithmetized circuit
    let q_m = circuit.q_m; 
    let (m, n) = (circuit.A.len(), circuit.A[0].len());  // num constraints, num witness elms + io

    // Derive PCS arities for general-d
    let log_k = n.ilog2() as usize; 
    assert!(log_k % d == 0);

    // one hot matrices for each read access pattern in A B C
    let A_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_A, m, d);
    let B_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_B, m, d);
    let C_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_C, m, d);

    // flatten each M_d into d addr_M polynomials
    let addr_A_d = (0..d).map(|i| flatten_matrix(&A_d[i])).collect::<Vec<Vec<F>>>();
    let addr_B_d = (0..d).map(|i| flatten_matrix(&B_d[i])).collect::<Vec<Vec<F>>>();
    let addr_C_d = (0..d).map(|i| flatten_matrix(&C_d[i])).collect::<Vec<Vec<F>>>();

    let packed_addr_A_d = (0..d).map(|i| pack_mle(&addr_A_d[i])).collect::<Vec<Vec<K>>>();
    let packed_addr_B_d = (0..d).map(|i| pack_mle(&addr_B_d[i])).collect::<Vec<Vec<K>>>();
    let packed_addr_C_d = (0..d).map(|i| pack_mle(&addr_C_d[i])).collect::<Vec<Vec<K>>>();

    if let Some(fri_folding_arities) = fri_folding_arities.clone() {
        let sum_arities = fri_folding_arities.iter().sum::<usize>();
        assert_eq!(1 << sum_arities, packed_addr_B_d[0].len());
    }

    // for each matrix M, commit to each of the d addr_M_i polynomials
    let unpacked_log_n = addr_A_d[0].len().ilog2() as usize;

    let (mut pcs_addr_A_d, mut pcs_addr_B_d, mut pcs_addr_C_d) = 
        (Vec::with_capacity(d), Vec::with_capacity(d), Vec::with_capacity(d));

    for (packed_addr_M_d, pcs_M_d) in [(&packed_addr_A_d, &mut pcs_addr_A_d), (&packed_addr_B_d, &mut pcs_addr_B_d), (&packed_addr_C_d, &mut pcs_addr_C_d)] {
        // instanitate and commit to each of the d addr_M_i polynomials
        pcs_M_d.extend(
            (0..d).map(|i| {
                let mut pcs = RingSwitchedBasefold::<'_, F, K, MT>::new(unpacked_log_n, inv_log_rate, num_fri_queries, fri_folding_arities.clone());
                pcs.commit(&packed_addr_M_d[i], &random_foldable_code, &mut transcript).unwrap();
                pcs
            }).collect::<Vec<RingSwitchedBasefold<'_, F, K, MT>>>()
        );
    }

    let mut batched_pcs_provers = Vec::with_capacity(d);



    Ok(PreprocessedCircuit { 
        transcript, 
        pcs_addr_A_d, pcs_addr_B_d, pcs_addr_C_d,
        batched_pcs_provers,
        addr_A_d: lift_subfield_matrix_elements(&addr_A_d),
        addr_B_d: lift_subfield_matrix_elements(&addr_B_d),
        addr_C_d: lift_subfield_matrix_elements(&addr_C_d),
        q_m: lift_unpacked_mle_coeffs(&q_m), 
        raw_addresses_A: circuit.raw_addresses_A,
        raw_addresses_B: circuit.raw_addresses_B,
        raw_addresses_C: circuit.raw_addresses_C,
        m, n, d,
        _phantom: PhantomData 
    })
}