use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, inner_product, tensor_expand},
    },
    falcon::{
        logup_star::{BatchedLogUpStarPairGkrProof, LogUpStarGkrProof, prove_inner_product_rounds},
        params::{FalconParameters, LOG_N, LOOKUP_TABLE_LOG, LOOKUP_TABLE_ROWS},
        proof::{LookupReductionProof, NormReductionClaims},
        prover::opening::PushforwardPolyEval,
    },
    field::{
        extension_field::ExtensionField,
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    iopp::{merkle_tree::MerkleTree, random_foldable_codes::RandomFoldableCode},
    profile,
};

/// Evaluation points of the lookup stage.
///
/// `Y1` and `Y2` share `pair_y_logup` (one batched GKR); `Yf` has its own.
/// All three share `y_ip` from the merged inner-product sumcheck.
pub(crate) struct LookupPoints<K> {
    pub pair_i: Vec<K>,
    pub pair_y_logup: Vec<K>,
    pub f_i: Vec<K>,
    pub f_y_logup: Vec<K>,
    pub y_ip: Vec<K>,
}

/// `(proof, evaluation points, committed `Y1, Y2, Yf`)`.
type LookupProveOutput<K, MT> = (
    LookupReductionProof<K, MT>,
    LookupPoints<K>,
    (
        PushforwardPolyEval<K, MT>,
        PushforwardPolyEval<K, MT>,
        PushforwardPolyEval<K, MT>,
    ),
);

/// Proves the lookup reduction.
///
/// `y1, y2, yf` are the pushforwards built in `norm_reduction::prove`, whose
/// weights already define `norm.v1, norm.v2, norm.vf`.
///
/// The two GKRs run first (each binding its own `Y` commitments), then a single
/// `γ_ip`-batched inner-product sumcheck proves all three `⟨Y_b, T_y⟩` claims at
/// once over the shared `2^LOOKUP_TABLE_LOG` domain.
#[allow(non_snake_case)]
#[allow(clippy::too_many_arguments)]
pub fn prove<F, K, MT>(
    s1: &[F],
    s2: &[F],
    f: &[F],
    norm: &NormReductionClaims<K>,
    rho: &[K],
    T_y: &[K],
    y1: Vec<K>,
    y2: Vec<K>,
    yf: Vec<K>,
    config: &FalconParameters,
    encoding_scheme: &RandomFoldableCode<K>,
    transcript: &mut ProofTranscript<K>,
) -> Result<LookupProveOutput<K, MT>, Error>
where
    F: Field + OddPrimeTowerSubfield,
    K: Field + ExtensionField<F> + OddPrimeTowerExtension<F>,
    MT: MerkleTree,
{
    profile!("lookup_reduction::prove");

    let table_log = LOOKUP_TABLE_LOG;
    let table_len = 1usize << table_log;

    let half = (K::ONE + K::ONE).invert();
    let h_nu = vec![half; LOG_N];
    let h_2 = vec![half; 2];

    debug_assert!(y1.len() == table_len && y2.len() == table_len && yf.len() == table_len);
    debug_assert_eq!(T_y.len(), table_len);

    let (y1, y1_commit) =
        PushforwardPolyEval::commit(y1, table_log, config, encoding_scheme, transcript)?;
    let (y2, y2_commit) =
        PushforwardPolyEval::commit(y2, table_log, config, encoding_scheme, transcript)?;

    let (gkr_s1s2, pair_points) = BatchedLogUpStarPairGkrProof::prove(
        s1,
        s2,
        rho,
        &h_nu,
        table_log,
        LOOKUP_TABLE_ROWS,
        &y1.poly,
        &y2.poly,
        transcript,
    );

    let (yf, yf_commit) =
        PushforwardPolyEval::commit(yf, table_log, config, encoding_scheme, transcript)?;

    let (gkr_f, f_points) = LogUpStarGkrProof::prove(
        f,
        rho,
        &h_2,
        table_log,
        LOOKUP_TABLE_ROWS,
        &yf.poly,
        transcript,
    );

    // One `⟨Y1 + γ_ip Y2 + γ_ip² Yf, T_y⟩` sumcheck for all three instances.
    let gamma_ip = transcript.squeeze_field_elm();
    let gamma_ip2 = gamma_ip * gamma_ip;
    let mut y_comb = y1.poly.clone();
    for ((dst, &b), &c) in y_comb.iter_mut().zip(y2.poly.iter()).zip(yf.poly.iter()) {
        *dst += gamma_ip * b + gamma_ip2 * c;
    }
    let claim = norm.v1 + gamma_ip * norm.v2 + gamma_ip2 * norm.vf;

    let (inner_product_sumcheck, y_ip_point, y_comb_eval, T_eval) = {
        profile!("lookup_reduction::merged_inner_product_sumcheck");
        prove_inner_product_rounds(y_comb, T_y.to_vec(), claim, table_log, transcript)
    };

    let eq_ip = tensor_expand(&y_ip_point);
    let y1_ip = inner_product(&y1.poly, &eq_ip);
    let y2_ip = inner_product(&y2.poly, &eq_ip);
    let yf_ip = inner_product(&yf.poly, &eq_ip);
    debug_assert_eq!(y1_ip + gamma_ip * y2_ip + gamma_ip2 * yf_ip, y_comb_eval);

    transcript.absorb_field_vec(&[T_eval, y1_ip, y2_ip, yf_ip]);

    Ok((
        LookupReductionProof {
            gkr_s1s2,
            gkr_f,
            inner_product_sumcheck,
            T_eval,
            y1_ip,
            y2_ip,
            yf_ip,
            y1_commit,
            y2_commit,
            yf_commit,
        },
        LookupPoints {
            pair_i: pair_points.i,
            pair_y_logup: pair_points.y_logup,
            f_i: f_points.i,
            f_y_logup: f_points.y_logup,
            y_ip: y_ip_point,
        },
        (y1, y2, yf),
    ))
}
