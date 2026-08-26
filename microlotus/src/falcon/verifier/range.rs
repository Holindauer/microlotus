use crate::{
    core::transcript::ProofTranscript,
    falcon::{
        logup_star::{LogUpPoints, LogUpStarProof},
        params::{CARRY_BOUND, RANGE_TABLE_LOG},
        proof::RangeStageProof,
    },
    field::tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    iopp::merkle_tree::MerkleTree,
};

pub fn verify<F, K, MT>(
    proof: &RangeStageProof<K, MT>,
    rho: &[K],
    y: &[K],
    vc: K,
    transcript: &mut ProofTranscript<K>,
) -> LogUpPoints<K>
where
    F: OddPrimeTowerSubfield,
    K: OddPrimeTowerExtension<F>,
    MT: MerkleTree,
{
    let table_len = CARRY_BOUND as usize;
    let mut t_id = Vec::with_capacity(table_len);
    let mut x = K::ZERO;
    for _ in 0..table_len {
        t_id.push(x);
        x += K::ONE;
    }

    transcript.absorb_bytes(MT::digest_to_bytes(&proof.yc_commit).as_slice());

    LogUpStarProof::verify::<F>(
        &proof.logup,
        vc,
        &t_id,
        CARRY_BOUND as usize,
        y,
        rho,
        RANGE_TABLE_LOG,
        transcript,
    )
}
