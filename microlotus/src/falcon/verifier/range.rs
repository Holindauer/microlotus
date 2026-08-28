use crate::{
    core::transcript::ProofTranscript,
    falcon::{
        logup_star::{LogUpPoints, LogUpStarProof, LogUpTable, identity_table_eval},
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
    // `T̃_id(r) = Σ_b 2^b r_b`, so the verifier never materializes the table.
    let table = LogUpTable::eval_only(identity_table_eval);

    transcript.absorb_bytes(MT::digest_to_bytes(&proof.yc_commit).as_slice());

    LogUpStarProof::verify::<F>(
        &proof.logup,
        vc,
        &table,
        CARRY_BOUND as usize,
        y,
        rho,
        RANGE_TABLE_LOG,
        transcript,
    )
}
