#[cfg(feature = "parallel")]
use crate::core::utils::PAR_THRESHOLD;
use crate::{
    core::{transcript::ProofTranscript, utils::Error},
    falcon::{
        logup_star::{BatchedLogUpStarPairProof, LogUpPoints, LogUpStarProof},
        params::{
            FALCON_RING_DEGREE, FalconParameters, LOG_N, LOOKUP_TABLE_LOG, LOOKUP_TABLE_ROWS,
        },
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
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// Proves the lookup reduction. Returns pair points then four-square points.
#[allow(non_snake_case)]
pub fn prove<F, K, MT>(
    s1: &[F],
    s2: &[F],
    f: &[F],
    norm: &NormReductionClaims<K>,
    rho: &[K],
    T_y: &[K],
    eq_rho: &[K],
    config: &FalconParameters,
    encoding_scheme: &RandomFoldableCode<K>,
    transcript: &mut ProofTranscript<K>,
) -> Result<
    (
        LookupReductionProof<K, MT>,
        LogUpPoints<K>,
        LogUpPoints<K>,
        (
            PushforwardPolyEval<K, MT>,
            PushforwardPolyEval<K, MT>,
            PushforwardPolyEval<K, MT>,
        ),
    ),
    Error,
>
where
    F: Field + OddPrimeTowerSubfield,
    K: Field + ExtensionField<F> + OddPrimeTowerExtension<F>,
    MT: MerkleTree,
{
    profile!("lookup_reduction::prove");

    let n = FALCON_RING_DEGREE;
    let table_log = LOOKUP_TABLE_LOG;
    let table_len = 1usize << table_log;

    let half = (K::ONE + K::ONE).invert();
    let h_nu = vec![half; LOG_N];
    let h_2 = vec![half; 2];
    let n_inv = K::lift(F::from_canonical_u64(n as u64)).invert();
    let four_inv = K::lift(F::from_canonical_u64(4)).invert();

    let n_rho = eq_rho.len();
    assert!(s1.len() == n * n_rho && s2.len() == n * n_rho,);
    assert_eq!(f.len(), 4 * n_rho);

    let add_sigma = |sigma: usize, y1: &mut [K], y2: &mut [K]| {
        let w = eq_rho[sigma] * n_inv;
        if w.is_zero() {
            return;
        }
        let base = sigma * n;
        for i in 0..n {
            y1[s1[base + i].to_u64() as usize] += w;
            y2[s2[base + i].to_u64() as usize] += w;
        }
    };
    let (y1, y2) = {
        profile!("lookup_signature_pushforwards");
        #[cfg(feature = "parallel")]
        {
            if n_rho * n >= PAR_THRESHOLD {
                (0..n_rho)
                    .into_par_iter()
                    .fold(
                        || (vec![K::ZERO; table_len], vec![K::ZERO; table_len]),
                        |(mut y1, mut y2), sigma| {
                            add_sigma(sigma, &mut y1, &mut y2);
                            (y1, y2)
                        },
                    )
                    .reduce(
                        || (vec![K::ZERO; table_len], vec![K::ZERO; table_len]),
                        |(mut a1, mut a2), (b1, b2)| {
                            for (dst, src) in a1.iter_mut().zip(b1) {
                                *dst += src;
                            }
                            for (dst, src) in a2.iter_mut().zip(b2) {
                                *dst += src;
                            }
                            (a1, a2)
                        },
                    )
            } else {
                let mut y1 = vec![K::ZERO; table_len];
                let mut y2 = vec![K::ZERO; table_len];
                for sigma in 0..n_rho {
                    add_sigma(sigma, &mut y1, &mut y2);
                }
                (y1, y2)
            }
        }
        #[cfg(not(feature = "parallel"))]
        {
            let mut y1 = vec![K::ZERO; table_len];
            let mut y2 = vec![K::ZERO; table_len];
            for sigma in 0..n_rho {
                add_sigma(sigma, &mut y1, &mut y2);
            }
            (y1, y2)
        }
    };

    let add_f = |hi: usize, y: &mut [K]| {
        let w_hi = eq_rho[hi];
        let base = hi * 4;
        for lo in 0..4 {
            let weight = four_inv * w_hi;
            if weight.is_zero() {
                continue;
            }
            y[f[base + lo].to_u64() as usize] += weight;
        }
    };
    let yf = {
        #[cfg(feature = "parallel")]
        {
            if n_rho * 4 >= PAR_THRESHOLD {
                (0..n_rho)
                    .into_par_iter()
                    .fold(
                        || vec![K::ZERO; table_len],
                        |mut y, hi| {
                            add_f(hi, &mut y);
                            y
                        },
                    )
                    .reduce(
                        || vec![K::ZERO; table_len],
                        |mut a, b| {
                            for (dst, src) in a.iter_mut().zip(b) {
                                *dst += src;
                            }
                            a
                        },
                    )
            } else {
                let mut y = vec![K::ZERO; table_len];
                for hi in 0..n_rho {
                    add_f(hi, &mut y);
                }
                y
            }
        }
        #[cfg(not(feature = "parallel"))]
        {
            let mut y = vec![K::ZERO; table_len];
            for hi in 0..n_rho {
                add_f(hi, &mut y);
            }
            y
        }
    };

    let (y1, y1_commit) =
        PushforwardPolyEval::commit(y1, table_log, config, encoding_scheme, transcript)?;
    let (y2, y2_commit) =
        PushforwardPolyEval::commit(y2, table_log, config, encoding_scheme, transcript)?;

    let (logup_s1s2, pair_points) = BatchedLogUpStarPairProof::prove(
        s1,
        s2,
        rho,
        &h_nu,
        T_y,
        LOOKUP_TABLE_ROWS,
        norm.v1,
        norm.v2,
        &y1.poly,
        &y2.poly,
        transcript,
    );

    let (yf, yf_commit) =
        PushforwardPolyEval::commit(yf, table_log, config, encoding_scheme, transcript)?;

    let (logup_f, f_points) = LogUpStarProof::prove(
        f,
        rho,
        &h_2,
        T_y,
        LOOKUP_TABLE_ROWS,
        norm.vf,
        &yf.poly,
        transcript,
    );

    Ok((
        LookupReductionProof {
            logup_s1s2,
            logup_f,
            y1_commit,
            y2_commit,
            yf_commit,
        },
        pair_points,
        f_points,
        (y1, y2, yf),
    ))
}
