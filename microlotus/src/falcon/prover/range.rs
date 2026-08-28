//! Section 5 range check (`Π_range`): `0 ≤ rep(c_{σ,k}) < 2^{10}`.

#[cfg(feature = "parallel")]
use crate::core::utils::PAR_THRESHOLD;
use crate::{
    core::{transcript::ProofTranscript, utils::Error, utils::tensor_expand},
    falcon::{
        logup_star::{LogUpStarProof, LogUpTable, identity_table_eval},
        params::{CARRY_BOUND, FalconParameters, L, RANGE_TABLE_LOG},
        proof::RangeStageProof,
        prover::opening::PushforwardPolyEval,
    },
    field::{
        extension_field::ExtensionField,
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    iopp::{merkle_tree::MerkleTree, random_foldable_codes::RandomFoldableCode},
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// `(proof, LogUp* points, committed `Y_c`)`.
type RangeProveOutput<K, MT> = (
    RangeStageProof<K, MT>,
    crate::falcon::logup_star::LogUpPoints<K>,
    PushforwardPolyEval<K, MT>,
);

#[allow(clippy::too_many_arguments)]
pub fn prove<F, K, MT>(
    c: &[F],
    rho: &[K],
    y: &[K],
    vc: K,
    eq_rho: &[K],
    config: &FalconParameters,
    encoding_scheme: &RandomFoldableCode<K>,
    transcript: &mut ProofTranscript<K>,
) -> Result<RangeProveOutput<K, MT>, Error>
where
    F: OddPrimeTowerSubfield,
    K: Field + ExtensionField<F> + OddPrimeTowerExtension<F>,
    MT: MerkleTree,
{
    let num_signatures = 1usize << rho.len();
    debug_assert_eq!(c.len(), L * num_signatures);
    let eq_y = tensor_expand(y);
    let table_len = CARRY_BOUND as usize;
    let n_gamma = eq_rho.len();
    let n_rho = eq_y.len();
    assert_eq!(c.len(), n_gamma * n_rho);
    for &val in c {
        let row = val.to_u64() as usize;
        assert!(
            row < table_len,
            "range: carry {} exceeds table",
            val.to_u64()
        );
    }

    let add_hi = |hi: usize, y: &mut [K]| {
        let w_hi = eq_y[hi];
        let base = hi * n_gamma;
        for lo in 0..n_gamma {
            let weight = eq_rho[lo] * w_hi;
            if weight.is_zero() {
                continue;
            }
            y[c[base + lo].to_u64() as usize] += weight;
        }
    };
    let yc = {
        #[cfg(feature = "parallel")]
        {
            if n_rho * n_gamma >= PAR_THRESHOLD {
                (0..n_rho)
                    .into_par_iter()
                    .fold(
                        || vec![K::ZERO; table_len],
                        |mut y, hi| {
                            add_hi(hi, &mut y);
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
                    add_hi(hi, &mut y);
                }
                y
            }
        }
        #[cfg(not(feature = "parallel"))]
        {
            let mut y = vec![K::ZERO; table_len];
            for hi in 0..n_rho {
                add_hi(hi, &mut y);
            }
            y
        }
    };

    // The prover still folds the identity table in the ip-sumcheck; only the
    // verifier's `T̃_id` evaluation uses the closed form.
    let mut t_id = Vec::with_capacity(table_len);
    let mut x = K::ZERO;
    for _ in 0..table_len {
        t_id.push(x);
        x += K::ONE;
    }
    let table = LogUpTable::with_eval(&t_id, identity_table_eval);

    let (yc, yc_commit) =
        PushforwardPolyEval::commit(yc, RANGE_TABLE_LOG, config, encoding_scheme, transcript)?;
    let (logup, points) = LogUpStarProof::prove(
        c,
        y,
        rho,
        &table,
        CARRY_BOUND as usize,
        vc,
        &yc.poly,
        transcript,
    );
    Ok((RangeStageProof { logup, yc_commit }, points, yc))
}
