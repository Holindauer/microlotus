use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{inner_product, tensor_expand},
    },
    falcon::{
        logup_star::{
            BatchedLogUpStarPairGkrProof, LogUpStarGkrProof, verify_inner_product_rounds,
        },
        params::{LOG_N, LOOKUP_TABLE_LOG, LOOKUP_TABLE_ROWS},
        proof::{LookupReductionProof, NormReductionClaims},
        prover::lookup_reduction::LookupPoints,
    },
    field::{
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    iopp::merkle_tree::MerkleTree,
};

pub fn verify<F, K, MT>(
    proof: &LookupReductionProof<K, MT>,
    norm: &NormReductionClaims<K>,
    rho: &[K],
    t_y: &[K],
    transcript: &mut ProofTranscript<K>,
) -> LookupPoints<K>
where
    F: OddPrimeTowerSubfield,
    K: Field + OddPrimeTowerExtension<F>,
    MT: MerkleTree,
{
    let table_log = LOOKUP_TABLE_LOG;
    assert_eq!(t_y.len(), 1usize << table_log, "lookup: T_y length");
    let half = (K::ONE + K::ONE).invert();
    let h_nu = vec![half; LOG_N];
    let h_2 = vec![half; 2];

    transcript.absorb_bytes(MT::digest_to_bytes(&proof.y1_commit).as_slice());
    transcript.absorb_bytes(MT::digest_to_bytes(&proof.y2_commit).as_slice());

    let pair_points = BatchedLogUpStarPairGkrProof::verify::<F>(
        &proof.gkr_s1s2,
        LOOKUP_TABLE_ROWS,
        rho,
        &h_nu,
        table_log,
        transcript,
    );

    transcript.absorb_bytes(MT::digest_to_bytes(&proof.yf_commit).as_slice());

    let f_points = LogUpStarGkrProof::verify::<F>(
        &proof.gkr_f,
        LOOKUP_TABLE_ROWS,
        rho,
        &h_2,
        table_log,
        transcript,
    );

    // The three `⟨Y_b, T_y⟩ = v_b` claims share one γ_ip-batched sumcheck.
    let gamma_ip = transcript.squeeze_field_elm();
    let gamma_ip2 = gamma_ip * gamma_ip;
    let claim = norm.v1 + gamma_ip * norm.v2 + gamma_ip2 * norm.vf;

    let (y_ip_point, terminal_claim) =
        verify_inner_product_rounds(&proof.inner_product_sumcheck, claim, table_log, transcript);

    transcript.absorb_field_vec(&[proof.T_eval, proof.y1_ip, proof.y2_ip, proof.yf_ip]);

    let y_comb = proof.y1_ip + gamma_ip * proof.y2_ip + gamma_ip2 * proof.yf_ip;
    assert_eq!(
        proof.T_eval * y_comb,
        terminal_claim,
        "lookup: merged inner-product terminal product mismatch"
    );
    assert_eq!(
        proof.T_eval,
        inner_product(t_y, &tensor_expand(&y_ip_point)),
        "lookup: public T_y evaluation mismatch"
    );

    LookupPoints {
        pair_i: pair_points.i,
        pair_y_logup: pair_points.y_logup,
        f_i: f_points.i,
        f_y_logup: f_points.y_logup,
        y_ip: y_ip_point,
    }
}
