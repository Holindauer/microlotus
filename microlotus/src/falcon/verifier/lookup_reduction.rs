use crate::{
    core::transcript::ProofTranscript,
    falcon::{
        logup_star::{BatchedLogUpStarPairProof, LogUpPoints, LogUpStarProof},
        params::{LOG_N, LOOKUP_TABLE_LOG, LOOKUP_TABLE_ROWS},
        proof::{LookupReductionProof, NormReductionClaims},
    },
    field::tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    iopp::merkle_tree::MerkleTree,
};

pub fn verify<F, K, MT>(
    proof: &LookupReductionProof<K, MT>,
    norm: &NormReductionClaims<K>,
    rho: &[K],
    t_y: &[K],
    transcript: &mut ProofTranscript<K>,
) -> (LogUpPoints<K>, LogUpPoints<K>)
where
    F: OddPrimeTowerSubfield,
    K: OddPrimeTowerExtension<F>,
    MT: MerkleTree,
{
    let table_log = LOOKUP_TABLE_LOG;
    let half = (K::ONE + K::ONE).invert();
    let h_nu = vec![half; LOG_N];
    let h_2 = vec![half; 2];

    transcript.absorb_bytes(MT::digest_to_bytes(&proof.y1_commit).as_slice());
    transcript.absorb_bytes(MT::digest_to_bytes(&proof.y2_commit).as_slice());

    let pair_points = BatchedLogUpStarPairProof::verify::<F>(
        &proof.logup_s1s2,
        norm.v1,
        norm.v2,
        t_y,
        LOOKUP_TABLE_ROWS,
        rho,
        &h_nu,
        table_log,
        transcript,
    );

    transcript.absorb_bytes(MT::digest_to_bytes(&proof.yf_commit).as_slice());

    let f_points = LogUpStarProof::verify::<F>(
        &proof.logup_f,
        norm.vf,
        t_y,
        LOOKUP_TABLE_ROWS,
        rho,
        &h_2,
        table_log,
        transcript,
    );

    (pair_points, f_points)
}
