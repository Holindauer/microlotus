use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, d_dim_one_hot_matrix, flatten_matrix},
    },
    field::{Field, extension_field::ExtensionField},
    iopp::{fri::build_merkle_tree_from_codeword, merkle_tree::MerkleTree},
    pcs::{
        basefold::Basefold,
        batched_basefold::BatchedBasefold,
        batched_microlotus::BatchedMicrolotus,
        microlotus::Microlotus,
        pcs::{BatchedPCSProver, PCSProver},
        ring_switching::{lift_subfield_matrix_elements, lift_unpacked_mle_coeffs, pack_mle},
    },
    profile,
    speedyspartan::compiler::circuit::Circuit,
    speedyspartan::{PCSBatchingStrategy, SpeedySpartanParams},
};
use std::{marker::PhantomData, usize};

/// The SpeedySpartan preprocessing phase happens prior to online proof generation and
/// is responsible for making commitments to the arithmetized circuit polynomials.
/// The preprocessor is a trusted party in the context of speedy spartan proof generation.
/// Commitments made by the preprocessor are assumed to be correct for a given circuit.
#[derive(Clone)]
#[allow(non_snake_case)]
pub struct PreprocessedCircuit<F, K, MT, PCS, BatchedPCS>
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<K, MT>,
    BatchedPCS: BatchedPCSProver<K, MT>,
{
    pub multi_open_pcs_prover: Option<BatchedPCS>,
    pub batched_pcs_provers: Option<Vec<BatchedPCS>>,
    pub addr_unaggregated_commitments: Vec<MT::Digest>,

    pub addr_A_d: Vec<Vec<K>>,
    pub addr_B_d: Vec<Vec<K>>,
    pub addr_C_d: Vec<Vec<K>>,
    pub q_m: Vec<K>,

    pub raw_addresses_A: Vec<usize>,
    pub raw_addresses_B: Vec<usize>,
    pub raw_addresses_C: Vec<usize>,

    pub m: usize,
    pub n: usize,

    pub params: SpeedySpartanParams<K>,

    _phantom: PhantomData<(F, PCS, MT)>,
}

/// Makes commitments to the the arithmetized circuit polynomials. Returns a prover
/// transcript containing the serialized commitments, along with the pcs instances that
/// generated the commitments. The prover recieves the transcript and pcs provers at the
/// start of the online proof generation phase.
#[allow(non_snake_case)]
pub fn preprocess_circuit_basefold<F, K, MT, PCS>(
    circuit: Circuit<F, K>,
    params: SpeedySpartanParams<K>,
) -> Result<PreprocessedCircuit<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>, Error>
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<K, MT>,
{
    profile!("preprocess_circuit_basefold");

    let q_m = circuit.q_m;
    let (m, n) = (circuit.m, circuit.n); // num constraints, num witness elms + io

    let q_m_lifted = lift_unpacked_mle_coeffs(&q_m);

    let log_k = n.ilog2() as usize;
    assert!(log_k % params.d == 0);

    // one hot matrices for each read access pattern in A B C
    let A_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_A, m, params.d);
    let B_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_B, m, params.d);
    let C_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_C, m, params.d);

    // flatten and lift each M_d into d addr_M polynomials
    let addr_A_d: Vec<Vec<K>> = (0..params.d)
        .map(|i| lift_unpacked_mle_coeffs(&flatten_matrix(&A_d[i])))
        .collect::<Vec<Vec<K>>>();
    let addr_B_d: Vec<Vec<K>> = (0..params.d)
        .map(|i| lift_unpacked_mle_coeffs(&flatten_matrix(&B_d[i])))
        .collect::<Vec<Vec<K>>>();
    let addr_C_d: Vec<Vec<K>> = (0..params.d)
        .map(|i| lift_unpacked_mle_coeffs(&flatten_matrix(&C_d[i])))
        .collect::<Vec<Vec<K>>>();

    let mut addr_unaggregated_commitments = Vec::new();
    let (multi_open_pcs_prover, batched_pcs_provers) = match params.pcs_batching_strategy {
        PCSBatchingStrategy::BatchedOpen => {
            let mut batched_pcs_provers = Vec::with_capacity(params.d);

            // Combine all polynomials into a single list
            let mut addr_M_d: Vec<Vec<K>> = Vec::with_capacity(params.d * 3);
            for i in 0..params.d {
                addr_M_d.push(addr_A_d[i].clone());
                addr_M_d.push(addr_B_d[i].clone());
                addr_M_d.push(addr_C_d[i].clone());
            }

            let all_commits: Vec<(Vec<u8>, Vec<K>, MT)> = {
                addr_M_d
                    .iter()
                    .map(|polynomial| {
                        let codeword = params.encoding_scheme.encode(polynomial);
                        let mut merkle_tree = MT::new();
                        let root_bytes =
                            build_merkle_tree_from_codeword::<K, MT>(&codeword, &mut merkle_tree)
                                .unwrap();
                        (root_bytes, codeword, merkle_tree)
                    })
                    .collect()
            };

            // now accept commitments in groups of 3 for each batch
            for i in 0..params.d {
                let log_n = addr_A_d[0].len().ilog2() as usize;
                let mut batched_basefold_prover = BatchedBasefold::<K, MT>::new(
                    log_n,
                    params.inv_log_rate,
                    params.num_fri_queries,
                    params.target_oracle_skip_arity,
                );

                let mles = vec![
                    addr_M_d[3 * i].clone(),
                    addr_M_d[3 * i + 1].clone(),
                    addr_M_d[3 * i + 2].clone(),
                ];

                let commits_for_i = vec![
                    all_commits[3 * i].clone(),
                    all_commits[3 * i + 1].clone(),
                    all_commits[3 * i + 2].clone(),
                ];

                let mut commit_transcript = ProofTranscript::<K>::new();
                batched_basefold_prover
                    .accept_commitments(
                        &mles,
                        commits_for_i,
                        &params.encoding_scheme,
                        &mut commit_transcript,
                    )
                    .unwrap();
                addr_unaggregated_commitments
                    .extend(batched_basefold_prover.unaggregated_commitments());
                batched_pcs_provers.push(batched_basefold_prover);
            }

            (None, Some(batched_pcs_provers))
        }
        PCSBatchingStrategy::MultiOpen => {
            let log_n = addr_A_d[0].len().ilog2() as usize;
            let mut multi_open_pcs_prover = BatchedBasefold::<K, MT>::new(
                log_n,
                params.inv_log_rate,
                params.num_fri_queries,
                params.target_oracle_skip_arity,
            );

            // collect all mles
            let mut mles = Vec::with_capacity(params.d * 3);
            for i in 0..params.d {
                mles.extend(vec![
                    addr_A_d[i].clone(),
                    addr_B_d[i].clone(),
                    addr_C_d[i].clone(),
                ]);
            }

            // pad mles to power of two if not already
            while !mles.len().is_power_of_two() {
                mles.push(vec![K::ZERO; addr_A_d[0].len()]);
            }

            let mut commit_transcript = ProofTranscript::<K>::new();
            multi_open_pcs_prover
                .commit(&mles, &params.encoding_scheme, &mut commit_transcript)
                .unwrap();
            addr_unaggregated_commitments = multi_open_pcs_prover.unaggregated_commitments();

            (Some(multi_open_pcs_prover), None)
        }
    };

    Ok(PreprocessedCircuit {
        multi_open_pcs_prover,
        batched_pcs_provers,
        addr_unaggregated_commitments,
        addr_A_d,
        addr_B_d,
        addr_C_d,
        q_m: q_m_lifted,
        raw_addresses_A: circuit.raw_addresses_A,
        raw_addresses_B: circuit.raw_addresses_B,
        raw_addresses_C: circuit.raw_addresses_C,
        m,
        n,
        params,
        _phantom: PhantomData,
    })
}

/// Accepts a circuit over the subfield. Commitments are made to the packed aritmetized
/// circuit polynomials and are expected to be proven using microlotus.
///
/// The arithmetized circuit polynomails are in unpacked lifted representation.
#[allow(non_snake_case)]
pub fn preprocess_circuit_microlotus<F, K, MT, PCS>(
    circuit: Circuit<F, K>,
    params: SpeedySpartanParams<K>,
) -> Result<PreprocessedCircuit<F, K, MT, Microlotus<F, K, MT>, BatchedMicrolotus<F, K, MT>>, Error>
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<K, MT>,
{
    profile!("preprocess_circuit_microlotus");

    // get polynomials/matrices from arithmetized circuit
    let q_m = circuit.q_m;
    let (m, n) = (circuit.m, circuit.n); // num constraints, num witness elms + io

    assert!(n.is_power_of_two());
    assert!(m.is_power_of_two());

    // Derive PCS arities for general-d
    let log_k = n.ilog2() as usize;
    assert!(log_k % params.d == 0);

    // one hot matrices for each read access pattern in A B C
    let A_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_A, m, params.d);
    let B_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_B, m, params.d);
    let C_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_C, m, params.d);

    // flatten each M_d into d addr_M polynomials
    let addr_A_d = (0..params.d)
        .map(|i| flatten_matrix(&A_d[i]))
        .collect::<Vec<Vec<F>>>();
    let addr_B_d = (0..params.d)
        .map(|i| flatten_matrix(&B_d[i]))
        .collect::<Vec<Vec<F>>>();
    let addr_C_d = (0..params.d)
        .map(|i| flatten_matrix(&C_d[i]))
        .collect::<Vec<Vec<F>>>();

    let packed_addr_A_d = (0..params.d)
        .map(|i| pack_mle(&addr_A_d[i]))
        .collect::<Vec<Vec<K>>>();
    let packed_addr_B_d = (0..params.d)
        .map(|i| pack_mle(&addr_B_d[i]))
        .collect::<Vec<Vec<K>>>();
    let packed_addr_C_d = (0..params.d)
        .map(|i| pack_mle(&addr_C_d[i]))
        .collect::<Vec<Vec<K>>>();

    let mut packed_addr_M_d: Vec<Vec<K>> = Vec::with_capacity(params.d * 3);
    for i in 0..params.d {
        packed_addr_M_d.push(pack_mle(&addr_A_d[i]));
        packed_addr_M_d.push(pack_mle(&addr_B_d[i]));
        packed_addr_M_d.push(pack_mle(&addr_C_d[i]));
    }

    // for each matrix M, commit to each of the d addr_M_i polynomials
    let unpacked_log_n = addr_A_d[0].len().ilog2() as usize;

    let mut addr_unaggregated_commitments = Vec::new();
    let (multi_open_pcs_prover, batched_pcs_provers) = match params.pcs_batching_strategy {
        PCSBatchingStrategy::BatchedOpen => {
            let mut batched_pcs_provers = Vec::with_capacity(params.d);

            let all_commits: Vec<(Vec<u8>, Vec<K>, MT)> = {
                packed_addr_M_d
                    .iter()
                    .map(|polynomial| {
                        let codeword = params.encoding_scheme.encode(polynomial);
                        let mut merkle_tree = MT::new();
                        let root_bytes =
                            build_merkle_tree_from_codeword::<K, MT>(&codeword, &mut merkle_tree)
                                .unwrap();

                        (root_bytes, codeword, merkle_tree)
                    })
                    .collect()
            };

            // now accept commitments in groups of 3 for each batch
            for i in 0..params.d {
                let mut batched_pcs_prover = BatchedMicrolotus::<F, K, MT>::new(
                    unpacked_log_n,
                    params.inv_log_rate,
                    params.num_fri_queries,
                    params.target_oracle_skip_arity,
                );

                // Extract the 3 polynomials for index i
                let packed_mles = vec![
                    packed_addr_M_d[3 * i].clone(),
                    packed_addr_M_d[3 * i + 1].clone(),
                    packed_addr_M_d[3 * i + 2].clone(),
                ];

                // Extract the 3 commitments for index i
                let commits_for_i = vec![
                    all_commits[3 * i].clone(),
                    all_commits[3 * i + 1].clone(),
                    all_commits[3 * i + 2].clone(),
                ];

                let mut commit_transcript = ProofTranscript::<K>::new();
                batched_pcs_prover
                    .accept_commitments(
                        &packed_mles,
                        commits_for_i,
                        &params.encoding_scheme,
                        &mut commit_transcript,
                    )
                    .unwrap();
                addr_unaggregated_commitments.extend(batched_pcs_prover.unaggregated_commitments());
                batched_pcs_provers.push(batched_pcs_prover);
            }

            (None, Some(batched_pcs_provers))
        }
        PCSBatchingStrategy::MultiOpen => {
            let mut multi_open_pcs_prover = BatchedMicrolotus::<F, K, MT>::new(
                unpacked_log_n,
                params.inv_log_rate,
                params.num_fri_queries,
                params.target_oracle_skip_arity,
            );

            // assemble packed mles
            let mut packed_mles = Vec::with_capacity(params.d * 3);
            for i in 0..params.d {
                packed_mles.extend(vec![
                    packed_addr_A_d[i].clone(),
                    packed_addr_B_d[i].clone(),
                    packed_addr_C_d[i].clone(),
                ]);
            }

            // pad packed mles to power of two if not already
            while !packed_mles.len().is_power_of_two() {
                packed_mles.push(vec![K::ZERO; packed_addr_A_d[0].len()]);
            }

            // commit to packed mles
            let mut commit_transcript = ProofTranscript::<K>::new();
            multi_open_pcs_prover
                .commit(&packed_mles, &params.encoding_scheme, &mut commit_transcript)
                .unwrap();
            addr_unaggregated_commitments = multi_open_pcs_prover.unaggregated_commitments();

            (Some(multi_open_pcs_prover), None)
        }
    };

    Ok(PreprocessedCircuit {
        multi_open_pcs_prover,
        batched_pcs_provers,
        addr_unaggregated_commitments,
        addr_A_d: lift_subfield_matrix_elements(&addr_A_d),
        addr_B_d: lift_subfield_matrix_elements(&addr_B_d),
        addr_C_d: lift_subfield_matrix_elements(&addr_C_d),
        q_m: lift_unpacked_mle_coeffs(&q_m),
        raw_addresses_A: circuit.raw_addresses_A,
        raw_addresses_B: circuit.raw_addresses_B,
        raw_addresses_C: circuit.raw_addresses_C,
        m,
        n,
        params,
        _phantom: PhantomData,
    })
}
