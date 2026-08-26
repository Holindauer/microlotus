use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, tensor_expand},
    },
    falcon::params::{FalconParameters, LOOKUP_TABLE_LOG, PcsParameters},
    field::{extension_field::ExtensionField, field::Field},
    iopp::{merkle_tree::MerkleTree, random_foldable_codes::RandomFoldableCode},
    pcs::{
        basefold::{Basefold, BasefoldProof},
        batched_basefold::{BatchedBasefold, BatchedBasefoldProof},
        microlotus::{Microlotus, MicrolotusProof},
        pcs::PCSProver,
    },
    profile,
};

/// Committed `Y` pushforward (LogUp*)
/// Must be BaseFold because Y is inherently over the extension field.
pub(crate) struct PushforwardPolyEval<K: Field, MT: MerkleTree> {
    pub pcs: Basefold<K, MT>,
    pub poly: Vec<K>,
}

pub(crate) struct OpeningTargets<'a, K: Field> {
    pub s2_point: &'a [K],
    pub v_s2: K,
    pub h_c_point: &'a [K],
    pub v_h: K,
    pub carry_norm_point: Vec<K>,
    pub vc: K,
    pub range_i: &'a [K],
    pub range_i_eval: K,
    pub f_i: &'a [K],
    pub f_i_eval: K,
    pub y12_logup: &'a [K],
    pub y12_ip: &'a [K],
    pub y1_logup: K,
    pub y1_ip: K,
    pub y2_logup: K,
    pub y2_ip: K,
    pub yf_logup_pt: &'a [K],
    pub yf_ip_pt: &'a [K],
    pub yf_logup: K,
    pub yf_ip: K,
    pub yc_logup_pt: &'a [K],
    pub yc_ip_pt: &'a [K],
    pub yc_logup: K,
    pub yc_ip: K,
}

#[allow(clippy::too_many_arguments)]
pub fn prove<F, K, MT>(
    targets: &OpeningTargets<'_, K>,
    s2_pcs: Microlotus<F, K, MT>,
    c_pcs: Microlotus<F, K, MT>,
    f_pcs: Microlotus<F, K, MT>,
    h_crt_pcs: Microlotus<F, K, MT>,
    y1: PushforwardPolyEval<K, MT>,
    y2: PushforwardPolyEval<K, MT>,
    yf: PushforwardPolyEval<K, MT>,
    yc: PushforwardPolyEval<K, MT>,
    encoding_scheme: &RandomFoldableCode<K>,
    config: &FalconParameters,
    transcript: &mut ProofTranscript<K>,
) -> Result<crate::falcon::proof::OpeningProofs<K, MT>, Error>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    profile!("opening::prove");

    let c = [
        prove_microlotus(
            c_pcs.clone(),
            targets.carry_norm_point.clone(),
            targets.vc,
            encoding_scheme,
            transcript,
        )?,
        prove_microlotus(
            c_pcs,
            targets.range_i.to_vec(),
            targets.range_i_eval,
            encoding_scheme,
            transcript,
        )?,
    ];
    let f = prove_microlotus(
        f_pcs,
        targets.f_i.to_vec(),
        targets.f_i_eval,
        encoding_scheme,
        transcript,
    )?;
    let s2 = prove_microlotus(
        s2_pcs,
        targets.s2_point.to_vec(),
        targets.v_s2,
        encoding_scheme,
        transcript,
    )?;
    let h_crt = prove_microlotus(
        h_crt_pcs,
        targets.h_c_point.to_vec(),
        targets.v_h,
        encoding_scheme,
        transcript,
    )?;

    let y1_y2 = prove_batched_y1_y2_open(
        y1,
        y2,
        targets.y12_logup,
        targets.y12_ip,
        targets.y1_logup,
        targets.y1_ip,
        targets.y2_logup,
        targets.y2_ip,
        encoding_scheme,
        LOOKUP_TABLE_LOG,
        config.pcs,
        transcript,
    )?;
    let yf = prove_two_point_y_open(
        yf.pcs,
        yf.poly,
        targets.yf_logup,
        targets.yf_ip,
        targets.yf_logup_pt,
        targets.yf_ip_pt,
        encoding_scheme,
        transcript,
    )?;
    let yc = prove_two_point_y_open(
        yc.pcs,
        yc.poly,
        targets.yc_logup,
        targets.yc_ip,
        targets.yc_logup_pt,
        targets.yc_ip_pt,
        encoding_scheme,
        transcript,
    )?;

    Ok(crate::falcon::proof::OpeningProofs {
        s2,
        c,
        f,
        h_crt,
        y1_y2,
        yf,
        yc,
    })
}

impl<K: Field, MT: MerkleTree> PushforwardPolyEval<K, MT> {
    pub(crate) fn commit(
        poly: Vec<K>,
        log_n: usize,
        config: &FalconParameters,
        encoding: &RandomFoldableCode<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(Self, MT::Digest), Error> {
        let pcs_params = config.pcs;
        let mut pcs = Basefold::new(
            log_n,
            pcs_params.inv_log_rate,
            pcs_params.num_fri_queries,
            pcs_params.oracle_skip_arity,
        );
        pcs.commit(&poly, encoding, transcript)?;
        let digest = pcs.initial_commitment();
        Ok((Self { pcs, poly }, digest))
    }
}

fn prove_two_point_y_open<K: Field, MT: MerkleTree>(
    mut pcs: Basefold<K, MT>,
    y: Vec<K>,
    y1: K,
    y2: K,
    p1: &[K],
    p2: &[K],
    encoding_scheme: &RandomFoldableCode<K>,
    transcript: &mut ProofTranscript<K>,
) -> Result<BasefoldProof<K, MT>, Error> {
    let eta = transcript.squeeze_field_elm();
    let mut eq = tensor_expand(p1);
    for (eq_i, eq2_i) in eq.iter_mut().zip(tensor_expand(p2)) {
        *eq_i += eta * eq2_i;
    }
    PCSProver::setup_sumcheck(&mut pcs, y1 + eta * y2, y, eq);
    PCSProver::prove(pcs, encoding_scheme, transcript)
}

/// Two-polynomial same-point opening of distinct Y1 and Y2.
///
/// `η` batches each polynomial's two LogUp* points; Basefold `λ` then batches
/// the two polynomials. Roots are not re-absorbed. This is **not** a
/// `Y_{12} = Y_1 + γ Y_2` witness merge.
fn prove_batched_y1_y2_open<K: Field, MT: MerkleTree>(
    y1: PushforwardPolyEval<K, MT>,
    y2: PushforwardPolyEval<K, MT>,
    logup_point: &[K],
    ip_point: &[K],
    y1_logup: K,
    y1_ip: K,
    y2_logup: K,
    y2_ip: K,
    encoding_scheme: &RandomFoldableCode<K>,
    log_n: usize,
    pcs: PcsParameters,
    transcript: &mut ProofTranscript<K>,
) -> Result<BatchedBasefoldProof<K, MT>, Error> {
    let eta = transcript.squeeze_field_elm();

    let mut eq = tensor_expand(logup_point);
    for (eq_i, eq2_i) in eq.iter_mut().zip(tensor_expand(ip_point)) {
        *eq_i += eta * eq2_i;
    }

    let claims = vec![y1_logup + eta * y1_ip, y2_logup + eta * y2_ip];

    let mut y1_pcs = y1.pcs;
    let mut y2_pcs = y2.pcs;
    let prepared = vec![
        y1_pcs.export_initial_commitment(),
        y2_pcs.export_initial_commitment(),
    ];

    let mut batched = BatchedBasefold::<K, MT>::new(
        log_n,
        pcs.inv_log_rate,
        pcs.num_fri_queries,
        pcs.oracle_skip_arity,
    );
    batched.load_unaggregated(prepared)?;
    batched.initialize_batched_opening(
        claims,
        vec![y1.poly, y2.poly],
        eq,
        encoding_scheme,
        transcript,
    )?;
    batched.prove_interleaved(encoding_scheme, transcript)
}

fn prove_microlotus<F, K, MT>(
    mut pcs: Microlotus<F, K, MT>,
    point: Vec<K>,
    value: K,
    encoding_scheme: &RandomFoldableCode<K>,
    transcript: &mut ProofTranscript<K>,
) -> Result<MicrolotusProof<K, MT>, Error>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    pcs.set_eval_point(point);
    pcs.set_eval_claim(value);
    pcs.prove(encoding_scheme, transcript)
}
