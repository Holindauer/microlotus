use crate::{
    core::{transcript::ProofTranscript, utils::eq_r_eval},
    falcon::{
        params::{FalconParameters, LOOKUP_TABLE_LOG, RANGE_TABLE_LOG},
        proof::OpeningProofs,
        prover::opening::OpeningTargets,
    },
    field::{extension_field::ExtensionField, field::Field},
    iopp::{
        fri::oracle_skip_by_target_increment, merkle_tree::MerkleTree,
        random_foldable_codes::RandomFoldableCode,
    },
    pcs::{
        basefold::{check_fri_sumcheck_consistency, verify_basefold_transparent},
        batched_basefold::{
            aggregate_eval_claim, lambda_powers_from_transcript, verify_batched_basefold_opening,
        },
        microlotus::verify_microlotus,
    },
};

/// Verifies all openings for a Falcon aggregation proof.
pub fn verify<F, K, MT>(
    targets: &OpeningTargets<'_, K>,
    openings: &OpeningProofs<K, MT>,
    s2_commit: &MT::Digest,
    c_commit: &MT::Digest,
    f_commit: &MT::Digest,
    h_crt_commit: &MT::Digest,
    y1_commit: &MT::Digest,
    y2_commit: &MT::Digest,
    yf_commit: &MT::Digest,
    yc_commit: &MT::Digest,
    encoding_scheme: &RandomFoldableCode<K>,
    config: &FalconParameters,
    transcript: &mut ProofTranscript<K>,
) where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    verify_microlotus::<F, K, MT>(
        transcript,
        &openings.c[0],
        c_commit,
        targets.vc,
        &targets.carry_norm_point,
        encoding_scheme,
        config.carry_log_n(),
        config.pcs.inv_log_rate,
        config.pcs.oracle_skip_arity,
        config.pcs.num_fri_queries,
        false,
    );
    verify_microlotus::<F, K, MT>(
        transcript,
        &openings.c[1],
        c_commit,
        targets.range_i_eval,
        targets.range_i,
        encoding_scheme,
        config.carry_log_n(),
        config.pcs.inv_log_rate,
        config.pcs.oracle_skip_arity,
        config.pcs.num_fri_queries,
        false,
    );
    verify_microlotus::<F, K, MT>(
        transcript,
        &openings.f,
        f_commit,
        targets.f_i_eval,
        targets.f_i,
        encoding_scheme,
        config.f_log_n(),
        config.pcs.inv_log_rate,
        config.pcs.oracle_skip_arity,
        config.pcs.num_fri_queries,
        false,
    );
    verify_microlotus::<F, K, MT>(
        transcript,
        &openings.s2,
        s2_commit,
        targets.v_s2,
        targets.s2_point,
        encoding_scheme,
        config.s2_log_n(),
        config.pcs.inv_log_rate,
        config.pcs.oracle_skip_arity,
        config.pcs.num_fri_queries,
        false,
    );
    verify_microlotus::<F, K, MT>(
        transcript,
        &openings.h_crt,
        h_crt_commit,
        targets.v_h,
        targets.h_c_point,
        encoding_scheme,
        config.s2_log_n(),
        config.pcs.inv_log_rate,
        config.pcs.oracle_skip_arity,
        config.pcs.num_fri_queries,
        false,
    );

    let y1_y2_skipping =
        oracle_skip_by_target_increment(LOOKUP_TABLE_LOG, config.pcs.oracle_skip_arity)
            .expect("falcon: invalid Y oracle-skip arity");
    let y1_y2_eta = transcript.squeeze_field_elm();
    let y1_y2_claims = [
        targets.y1_logup + y1_y2_eta * targets.y1_ip,
        targets.y2_logup + y1_y2_eta * targets.y2_ip,
    ];
    let y1_y2_commits = [y1_commit.clone(), y2_commit.clone()];
    let y1_y2_lambda = lambda_powers_from_transcript(transcript, 2);
    let y1_y2_expected = aggregate_eval_claim(&y1_y2_lambda, &y1_y2_claims);
    let y1_y2_aggregate = openings.y1_y2.batched_fri.aggregate_merkle_proofs[0]
        .root()
        .clone();
    transcript.absorb_bytes(MT::digest_to_bytes(&y1_y2_aggregate).as_slice());
    let (y1_y2_running, mut y1_y2_folds) = verify_batched_basefold_opening(
        transcript,
        &openings.y1_y2,
        y1_y2_expected,
        &y1_y2_commits,
        &y1_y2_lambda,
        encoding_scheme,
        LOOKUP_TABLE_LOG,
        config.pcs.inv_log_rate,
        &y1_y2_skipping,
        config.pcs.num_fri_queries,
        2,
    );
    y1_y2_folds.reverse();
    let y1_y2_q = eq_r_eval(targets.y12_logup, &y1_y2_folds)
        + y1_y2_eta * eq_r_eval(targets.y12_ip, &y1_y2_folds);
    check_fri_sumcheck_consistency(
        openings.y1_y2.batched_fri.final_oracle,
        y1_y2_running,
        y1_y2_q,
    );

    let yf_skipping =
        oracle_skip_by_target_increment(LOOKUP_TABLE_LOG, config.pcs.oracle_skip_arity)
            .expect("falcon: invalid Y oracle-skip arity");
    let yf_eta = transcript.squeeze_field_elm();
    verify_basefold_transparent::<K, MT>(
        transcript,
        &openings.yf,
        yf_commit,
        targets.yf_logup + yf_eta * targets.yf_ip,
        |r| eq_r_eval(targets.yf_logup_pt, r) + yf_eta * eq_r_eval(targets.yf_ip_pt, r),
        encoding_scheme,
        LOOKUP_TABLE_LOG,
        config.pcs.inv_log_rate,
        &yf_skipping,
        config.pcs.num_fri_queries,
        false,
    );

    let yc_skipping =
        oracle_skip_by_target_increment(RANGE_TABLE_LOG, config.pcs.oracle_skip_arity)
            .expect("falcon: invalid Y oracle-skip arity");
    let yc_eta = transcript.squeeze_field_elm();
    verify_basefold_transparent::<K, MT>(
        transcript,
        &openings.yc,
        yc_commit,
        targets.yc_logup + yc_eta * targets.yc_ip,
        |r| eq_r_eval(targets.yc_logup_pt, r) + yc_eta * eq_r_eval(targets.yc_ip_pt, r),
        encoding_scheme,
        RANGE_TABLE_LOG,
        config.pcs.inv_log_rate,
        &yc_skipping,
        config.pcs.num_fri_queries,
        false,
    );
}
