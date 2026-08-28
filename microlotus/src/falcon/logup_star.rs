#![allow(non_snake_case)]

#[cfg(feature = "parallel")]
use crate::core::utils::PAR_THRESHOLD;
use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{eq_r_eval, inner_product, tensor_expand},
    },
    falcon::{
        algebra::scale_subfield_sum,
        fractional_gkr::{
            BatchedFractionalGkrProof, FractionalGkrClaims, FractionalGkrProof,
            active_prefix_weight,
        },
    },
    field::{
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    profile,
    sumcheck::{
        evaluation_sumcheck::EvalSumcheckProver,
        sumcheck::{FoldDirection, SumcheckProver, check_round_msg_quadratic},
    },
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// LogUp* reduces a pullback claim `pullback_eval` to openings of `Y`.
///
/// `I` is the index MLE on `{0,1}^{|γ|+|ρ|}` (low bits = `γ`, high bits = `ρ`).
/// Table row labels are `0, 1, …, table_rows-1`.
///
/// Caller must commit to `Y` before `prove`/`verify`.
///
/// Fiat–Shamir evaluation points produced by LogUp*. Terminal values live on the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogUpPoints<K: Field> {
    pub i: Vec<K>,
    pub y_logup: Vec<K>,
    pub y_ip: Vec<K>,
}

/// A public LogUp* table, split into what each party actually needs.
///
/// The prover folds `values` in the inner-product sumcheck; the verifier only
/// ever needs `T̃` at the sumcheck's terminal point. Keeping the evaluation as a
/// closure lets tables with a closed form (the range stage's identity table)
/// skip materializing `2^log_table` entries on the verifier side, while tables
/// without one (`T_y`) fall back to `⟨values, eq(r)⟩`.
pub struct LogUpTable<'a, K: Field> {
    values: &'a [K],
    eval_at: TableEval<'a, K>,
}

/// A table's multilinear extension as a callable, `T̃(r)`.
type TableEval<'a, K> = Box<dyn Fn(&[K]) -> K + 'a>;

impl<'a, K: Field> LogUpTable<'a, K> {
    /// Table backed only by its vector; evaluation costs `O(2^log_table)`.
    pub fn from_values(values: &'a [K]) -> Self {
        Self {
            values,
            eval_at: Box::new(move |r| inner_product(values, &tensor_expand(r))),
        }
    }

    /// Table with a closed-form multilinear extension, plus the prover's vector.
    pub fn with_eval(values: &'a [K], eval_at: impl Fn(&[K]) -> K + 'a) -> Self {
        Self {
            values,
            eval_at: Box::new(eval_at),
        }
    }

    /// Verifier-side view: a closed form with no vector behind it.
    pub fn eval_only(eval_at: impl Fn(&[K]) -> K + 'a) -> Self {
        Self {
            values: &[],
            eval_at: Box::new(eval_at),
        }
    }

    /// The padded table vector. Empty for [`LogUpTable::eval_only`].
    pub fn values(&self) -> &[K] {
        self.values
    }

    /// `T̃(r)`.
    pub fn eval_at(&self, r: &[K]) -> K {
        (self.eval_at)(r)
    }
}

/// `T̃_id(r) = Σ_b 2^b r_b` — the MLE of the identity table `T_id[i] = i`.
///
/// LSB-first, matching `tensor_expand`.
pub fn identity_table_eval<K: Field>(r: &[K]) -> K {
    let mut acc = K::ZERO;
    let mut pow = K::ONE;
    for &rb in r {
        acc += pow * rb;
        pow = pow + pow;
    }
    acc
}

/// Round messages of a `<T_y, Y>` inner-product sumcheck.
///
/// Each message is the three evaluations of a degree-2 univariate. Terminals
/// live on the enclosing LogUp* proof (`T_eval`, instance `Y_inner_product_eval`).
/// The batched path reconstructs `y₁ + γ y₂` from those terminals.
#[derive(Clone, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct InnerProductSumcheckProof<K: Field> {
    pub round_msgs: Vec<[K; 3]>,
}

/// Terminals linking one LogUp* instance's fractional-GKR leaves to its
/// committed oracles: the source MLE at the GKR source point and `Y` at the
/// LogUp* point. These are **not** batched across instances — the CRT bridge
/// consumes each `I_eval` separately.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct LogUpStarGkrTerminals<K: Field> {
    pub I_eval: K,
    pub Y_logup_eval: K,
}

/// Fiat–Shamir points produced by the GKR half of a LogUp* instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogUpGkrPoints<K: Field> {
    pub i: Vec<K>,
    pub y_logup: Vec<K>,
}

/// The GKR half of a LogUp* instance, with no `⟨Y, T⟩` inner-product sumcheck.
///
/// Splitting it out lets several instances over a shared table domain batch
/// their inner-product claims into one sumcheck (see `lookup_reduction`), while
/// a lone instance can pair it with its own (see [`LogUpStarProof`]).
///
/// Caller must commit to `Y` before `prove`/`verify`.
#[derive(Clone, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct LogUpStarGkrProof<K: Field> {
    pub fractional_gkr: FractionalGkrProof<K>,
    pub terminals: LogUpStarGkrTerminals<K>,
}

impl<K: Field> LogUpStarGkrProof<K> {
    #[allow(clippy::too_many_arguments)]
    pub fn prove<F>(
        I: &[F],
        rho: &[K],
        gamma: &[K],
        log_table: usize,
        table_rows: usize,
        Y: &[K],
        transcript: &mut ProofTranscript<K>,
    ) -> (Self, LogUpGkrPoints<K>)
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("LogUpStarGkrProof::prove");

        let dims = instance_dims(I, Y, gamma, rho);
        assert_eq!(dims.log_table, log_table, "LogUp*: log_table mismatch");

        let c = transcript.squeeze_field_elm();
        let eq_gamma = tensor_expand(gamma);
        let eq_rho = tensor_expand(rho);
        let (p_bottom, q_bottom) =
            build_gkr_leaves(I, Y, &eq_gamma, &eq_rho, c, table_rows, dims.common_len);

        let (fractional_gkr, claims) =
            FractionalGkrProof::prove(transcript, p_bottom, q_bottom, dims.common_log);

        let (i_point, y_logup_point) = points_from_gkr(&claims, dims.log_table, dims.log_witness);
        let I_eval = eval_index(I, &i_point);
        let Y_logup_eval = inner_product(Y, &tensor_expand(&y_logup_point));

        transcript.absorb_field_elm(I_eval);
        transcript.absorb_field_elm(Y_logup_eval);

        check_leaf_link::<F, K>(
            gamma,
            rho,
            c,
            table_rows,
            dims.log_table,
            dims.log_witness,
            I_eval,
            Y_logup_eval,
            &claims,
        );

        (
            Self {
                fractional_gkr,
                terminals: LogUpStarGkrTerminals {
                    I_eval,
                    Y_logup_eval,
                },
            },
            LogUpGkrPoints {
                i: i_point,
                y_logup: y_logup_point,
            },
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn verify<F>(
        proof: &Self,
        table_rows: usize,
        rho: &[K],
        gamma: &[K],
        log_table: usize,
        transcript: &mut ProofTranscript<K>,
    ) -> LogUpGkrPoints<K>
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("LogUpStarGkrProof::verify");

        let log_witness = gamma.len() + rho.len();
        let common_log = log_witness.max(log_table);

        let c = transcript.squeeze_field_elm();
        let claims = FractionalGkrProof::verify(transcript, &proof.fractional_gkr, common_log);

        transcript.absorb_field_elm(proof.terminals.I_eval);
        transcript.absorb_field_elm(proof.terminals.Y_logup_eval);

        let (i_point, y_logup_point) = points_from_gkr(&claims, log_table, log_witness);
        check_leaf_link::<F, K>(
            gamma,
            rho,
            c,
            table_rows,
            log_table,
            log_witness,
            proof.terminals.I_eval,
            proof.terminals.Y_logup_eval,
            &claims,
        );

        LogUpGkrPoints {
            i: i_point,
            y_logup: y_logup_point,
        }
    }
}

/// The GKR halves of two LogUp* instances proved in lockstep.
///
/// See `lookup_reduction` for Falcon's mapping `first = s1/Y1`,
/// `second = s2/Y2`: distinct `Y` polynomials, shared challenges, RLC round
/// messages, separate source terminals. Soundness of the RLC step is the
/// standard degree-1 batching lemma.
#[derive(Clone, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct BatchedLogUpStarPairGkrProof<K: Field> {
    pub batched_gkr: BatchedFractionalGkrProof<K>,
    pub first: LogUpStarGkrTerminals<K>,
    pub second: LogUpStarGkrTerminals<K>,
}

impl<K: Field> BatchedLogUpStarPairGkrProof<K> {
    /// Caller must absorb `[[Y1]]` then `[[Y2]]` immediately before this call.
    /// `γ` is squeezed here, then one shared `c`.
    #[allow(clippy::too_many_arguments)]
    pub fn prove<F>(
        I1: &[F],
        I2: &[F],
        rho: &[K],
        gamma: &[K],
        log_table: usize,
        table_rows: usize,
        Y1: &[K],
        Y2: &[K],
        transcript: &mut ProofTranscript<K>,
    ) -> (Self, LogUpGkrPoints<K>)
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("BatchedLogUpStarPairGkrProof::prove");

        let dims = instance_dims(I1, Y1, gamma, rho);
        assert_eq!(dims.log_table, log_table, "LogUp*: log_table mismatch");
        assert_eq!(I2.len(), I1.len());
        assert_eq!(Y1.len(), Y2.len());

        let batching_gamma = transcript.squeeze_field_elm();
        let c = transcript.squeeze_field_elm();

        let eq_gamma = tensor_expand(gamma);
        let eq_rho = tensor_expand(rho);
        let (p1, q1) = build_gkr_leaves(I1, Y1, &eq_gamma, &eq_rho, c, table_rows, dims.common_len);
        let (p2, q2) = build_gkr_leaves(I2, Y2, &eq_gamma, &eq_rho, c, table_rows, dims.common_len);

        let (batched_gkr, gkr1, gkr2) = BatchedFractionalGkrProof::prove(
            transcript,
            p1,
            q1,
            p2,
            q2,
            dims.common_log,
            batching_gamma,
        );
        assert_eq!(
            gkr1.input_point, gkr2.input_point,
            "batched LogUp*: GKR source points drifted"
        );

        let (i_point, y_logup_point) = points_from_gkr(&gkr1, dims.log_table, dims.log_witness);
        let I1_eval = eval_index(I1, &i_point);
        let I2_eval = eval_index(I2, &i_point);
        let eq_logup = tensor_expand(&y_logup_point);
        let Y1_logup_eval = inner_product(Y1, &eq_logup);
        let Y2_logup_eval = inner_product(Y2, &eq_logup);

        transcript.absorb_field_elm(I1_eval);
        transcript.absorb_field_elm(Y1_logup_eval);
        transcript.absorb_field_elm(I2_eval);
        transcript.absorb_field_elm(Y2_logup_eval);

        check_leaf_link::<F, K>(
            gamma,
            rho,
            c,
            table_rows,
            dims.log_table,
            dims.log_witness,
            I1_eval,
            Y1_logup_eval,
            &gkr1,
        );
        check_leaf_link::<F, K>(
            gamma,
            rho,
            c,
            table_rows,
            dims.log_table,
            dims.log_witness,
            I2_eval,
            Y2_logup_eval,
            &gkr2,
        );

        (
            Self {
                batched_gkr,
                first: LogUpStarGkrTerminals {
                    I_eval: I1_eval,
                    Y_logup_eval: Y1_logup_eval,
                },
                second: LogUpStarGkrTerminals {
                    I_eval: I2_eval,
                    Y_logup_eval: Y2_logup_eval,
                },
            },
            LogUpGkrPoints {
                i: i_point,
                y_logup: y_logup_point,
            },
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn verify<F>(
        proof: &Self,
        table_rows: usize,
        rho: &[K],
        gamma: &[K],
        log_table: usize,
        transcript: &mut ProofTranscript<K>,
    ) -> LogUpGkrPoints<K>
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("BatchedLogUpStarPairGkrProof::verify");

        let log_witness = gamma.len() + rho.len();
        let common_log = log_witness.max(log_table);

        let batching_gamma = transcript.squeeze_field_elm();
        let c = transcript.squeeze_field_elm();

        let (gkr1, gkr2) = BatchedFractionalGkrProof::verify(
            transcript,
            &proof.batched_gkr,
            common_log,
            batching_gamma,
        );
        assert_eq!(
            gkr1.input_point, gkr2.input_point,
            "batched LogUp*: GKR source points drifted"
        );

        transcript.absorb_field_elm(proof.first.I_eval);
        transcript.absorb_field_elm(proof.first.Y_logup_eval);
        transcript.absorb_field_elm(proof.second.I_eval);
        transcript.absorb_field_elm(proof.second.Y_logup_eval);

        let (i_point, y_logup_point) = points_from_gkr(&gkr1, log_table, log_witness);
        check_leaf_link::<F, K>(
            gamma,
            rho,
            c,
            table_rows,
            log_table,
            log_witness,
            proof.first.I_eval,
            proof.first.Y_logup_eval,
            &gkr1,
        );
        check_leaf_link::<F, K>(
            gamma,
            rho,
            c,
            table_rows,
            log_table,
            log_witness,
            proof.second.I_eval,
            proof.second.Y_logup_eval,
            &gkr2,
        );

        LogUpGkrPoints {
            i: i_point,
            y_logup: y_logup_point,
        }
    }
}

/// Caller must commit to `Y` first. Prove/verify return the Fiat–Shamir points.
///
/// One LogUp* instance carrying its own `⟨Y, T⟩` inner-product sumcheck. Used
/// by the range stage; the lookup stage batches its three instances' sumchecks
/// and drives [`LogUpStarGkrProof`] directly instead.
#[derive(Clone, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct LogUpStarProof<K: Field> {
    pub gkr: LogUpStarGkrProof<K>,
    pub inner_product_sumcheck: InnerProductSumcheckProof<K>,
    pub Y_inner_product_eval: K,
    pub T_eval: K,
}

struct LogUpShape {
    log_table: usize,
    log_witness: usize,
    common_log: usize,
    common_len: usize,
}

fn instance_dims<F, K>(i: &[F], y: &[K], gamma: &[K], rho: &[K]) -> LogUpShape
where
    F: OddPrimeTowerSubfield,
    K: OddPrimeTowerExtension<F>,
{
    let witness_len = (1usize << gamma.len()) * (1usize << rho.len());
    assert_eq!(
        i.len(),
        witness_len,
        "LogUp*: I length must be 2^{{|gamma|+|rho|}}"
    );
    assert!(
        y.len().is_power_of_two(),
        "LogUp*: Y length must be a power of two"
    );
    let log_table = y.len().ilog2() as usize;
    let log_witness = witness_len.ilog2() as usize;
    let common_log = log_witness.max(log_table);
    LogUpShape {
        log_table,
        log_witness,
        common_log,
        common_len: 1usize << common_log,
    }
}

fn build_gkr_leaves<F, K>(
    I: &[F],
    Y: &[K],
    eq_gamma: &[K],
    eq_rho: &[K],
    c: K,
    table_rows: usize,
    common_len: usize,
) -> (Vec<K>, Vec<K>)
where
    F: OddPrimeTowerSubfield,
    K: OddPrimeTowerExtension<F>,
{
    let n_gamma = eq_gamma.len();
    let n_rho = eq_rho.len();
    let mut p_bottom = vec![K::ZERO; 2 * common_len];
    let mut q_bottom = vec![K::ONE; 2 * common_len];
    // `check_leaf_link` defines the table half of P as −Ỹ over *all* of Y's
    // domain, so the leaves must carry every Y entry, not just the labelled
    // rows. Only the denominators are restricted to `[0, table_rows)`; padding
    // rows keep `q = 1`, matching the verifier's `d̃`.
    debug_assert!(Y.len() <= common_len);
    for (p, &y) in p_bottom.iter_mut().zip(Y.iter()) {
        *p = -y;
    }
    for (j, slot) in q_bottom
        .iter_mut()
        .enumerate()
        .take(table_rows.min(common_len))
    {
        let label = K::lift(F::from_canonical_u64(j as u64));
        let denom = c - label;
        assert!(
            !denom.is_zero(),
            "LogUp*: denominator challenge collides with table label"
        );
        *slot = denom;
    }
    for (hi, &w_hi) in eq_rho.iter().enumerate().take(n_rho) {
        for (lo, &eq_lo) in eq_gamma.iter().enumerate().take(n_gamma) {
            let z = hi * n_gamma + lo;
            let weight = eq_lo * w_hi;
            let i_val = K::lift(I[z]);
            let denom = c - i_val;
            assert!(
                !denom.is_zero(),
                "LogUp*: witness denominator c-I[z] is zero at z={z}"
            );
            p_bottom[common_len + z] = weight;
            q_bottom[common_len + z] = denom;
        }
    }
    (p_bottom, q_bottom)
}

fn points_from_gkr<K: Field>(
    gkr: &FractionalGkrClaims<K>,
    log_table: usize,
    log_witness: usize,
) -> (Vec<K>, Vec<K>) {
    let common_log = log_witness.max(log_table);
    assert_eq!(
        gkr.input_point.len(),
        common_log + 1,
        "LogUp*: GKR input point length mismatch"
    );
    let r_inner = &gkr.input_point[..common_log];
    (
        r_inner[..log_witness].to_vec(),
        r_inner[..log_table].to_vec(),
    )
}

fn eval_index<F, K>(I: &[F], point: &[K]) -> K
where
    F: OddPrimeTowerSubfield,
    K: OddPrimeTowerExtension<F>,
{
    let eq_I = tensor_expand(point);
    scale_subfield_sum(eq_I.into_iter().zip(I.iter().copied()))
}

#[allow(clippy::too_many_arguments)]
fn check_leaf_link<F, K>(
    gamma: &[K],
    rho: &[K],
    c: K,
    table_rows: usize,
    log_table: usize,
    log_witness: usize,
    I_eval: K,
    Y_logup_eval: K,
    gkr: &FractionalGkrClaims<K>,
) where
    F: OddPrimeTowerSubfield,
    K: OddPrimeTowerExtension<F>,
{
    let common_log = log_witness.max(log_table);
    let combined_input_point = &gkr.input_point;
    let r_side = combined_input_point[common_log];
    let Y_logup_point = &combined_input_point[..log_table];
    let I_point = &combined_input_point[..log_witness];

    let mut r_virtual = gamma.to_vec();
    r_virtual.extend_from_slice(rho);

    let chi_witness = active_prefix_weight(&combined_input_point[..common_log], log_witness);
    let chi_table = active_prefix_weight(&combined_input_point[..common_log], log_table);

    let eq_r_w = eq_r_eval(&r_virtual, I_point);
    let p_witness_eval = chi_witness * eq_r_w;
    let q_witness_eval = chi_witness * (c - I_eval) + (K::ONE - chi_witness);

    let d_eval = table_denominator_eval(c, table_rows, Y_logup_point);

    let p_table_eval = -chi_table * Y_logup_eval;
    let q_table_eval = chi_table * d_eval + (K::ONE - chi_table);

    let expected_p = (K::ONE - r_side) * p_table_eval + r_side * p_witness_eval;
    let expected_q = (K::ONE - r_side) * q_table_eval + r_side * q_witness_eval;

    assert!(
        expected_p == gkr.input_p_claim && expected_q == gkr.input_q_claim,
        "LogUp*: fractional GKR terminal link mismatch"
    );
}

/// `d̃(r)` for the GKR table half, where `d[j] = c − j` on `j < rows` and `1` on
/// the padding rows, in `O(log_table)` instead of `O(2^log_table)`.
///
/// `[0, rows)` decomposes into aligned dyadic blocks, one per set bit of `rows`
/// taken MSB first: for set bit `b` with high prefix `P` (the bits of `rows`
/// strictly above `b`), the block is `[P, P + 2^b)`. Over such a block the bits
/// above `b` are pinned to `P`, bit `b` is `0`, and the bits below `b` are free,
/// so with `w_blk = Π_{i>b} eqfac(r_i, bit_i(P)) · (1 − r_b)`:
///
/// ```text
/// Σ_{j∈blk} eq(r,j)     = w_blk
/// Σ_{j∈blk} j · eq(r,j) = w_blk · (P + Σ_{i<b} 2^i r_i)
/// ```
///
/// Then `χ = Σ_blk w_blk`, `S = Σ_blk w_blk (P + Σ_{i<b} 2^i r_i)`, and, since
/// `Σ_j eq(r,j) = 1`, `d̃(r) = c·χ − S + (1 − χ)`.
///
/// The label-collision assertion the vector build used to make is not repeated
/// here: `build_gkr_leaves` still rejects `c = j` prover-side, and a zero
/// denominator would surface as a zero GKR denominator product.
fn table_denominator_eval<K: Field>(c: K, rows: usize, r: &[K]) -> K {
    let log_table = r.len();
    debug_assert!(rows <= 1usize << log_table);

    // low[b] = Σ_{i<b} 2^i r_i, and pow2[b] = 2^b.
    let mut low = Vec::with_capacity(log_table + 1);
    let mut pow2 = Vec::with_capacity(log_table + 1);
    low.push(K::ZERO);
    pow2.push(K::ONE);
    for b in 0..log_table {
        low.push(low[b] + pow2[b] * r[b]);
        pow2.push(pow2[b] + pow2[b]);
    }

    let (chi, s) = if rows == 1usize << log_table {
        // One block covering the whole domain.
        (K::ONE, low[log_table])
    } else {
        let mut chi = K::ZERO;
        let mut s = K::ZERO;
        let mut prefix = K::ONE; // Π_{i>b} eqfac(r_i, bit_i(rows))
        let mut p_val = K::ZERO; // P = Σ_{i>b} 2^i bit_i(rows)
        for b in (0..log_table).rev() {
            if (rows >> b) & 1 == 1 {
                let w_blk = prefix * (K::ONE - r[b]);
                chi += w_blk;
                s += w_blk * (p_val + low[b]);
                prefix *= r[b];
                p_val += pow2[b];
            } else {
                prefix *= K::ONE - r[b];
            }
        }
        (chi, s)
    };

    c * chi - s + (K::ONE - chi)
}

pub(crate) fn prove_inner_product_rounds<K: Field>(
    lhs: Vec<K>,
    rhs: Vec<K>,
    claim: K,
    log_n: usize,
    transcript: &mut ProofTranscript<K>,
) -> (InnerProductSumcheckProof<K>, Vec<K>, K, K) {
    profile!("LogUpStar::inner_product_sumcheck");
    let mut sc = EvalSumcheckProver::new(lhs, rhs, claim, FoldDirection::LowToHigh);
    let mut running_claim = claim;
    let mut round_msgs = Vec::with_capacity(log_n);
    let mut point = Vec::with_capacity(log_n);
    for _ in 0..log_n {
        let msg: [K; 3] = sc
            .round_msg()
            .expect("LogUp*: inner-product round message")
            .try_into()
            .expect("LogUp*: quadratic round message must have length 3");
        transcript.absorb_field_vec(&msg);
        let challenge = transcript.squeeze_field_elm();
        running_claim = check_round_msg_quadratic(&msg, running_claim, challenge);
        sc.bind_variable(challenge).expect("LogUp*: bind_variable");
        round_msgs.push(msg);
        point.push(challenge);
    }
    let evals = sc.eval_claims().expect("LogUp*: eval_claims");
    let rhs_terminal = evals[0];
    let lhs_terminal = evals[1];
    debug_assert_eq!(rhs_terminal * lhs_terminal, running_claim);
    (
        InnerProductSumcheckProof { round_msgs },
        point,
        lhs_terminal,
        rhs_terminal,
    )
}

pub(crate) fn verify_inner_product_rounds<K: Field>(
    proof: &InnerProductSumcheckProof<K>,
    claim: K,
    log_n: usize,
    transcript: &mut ProofTranscript<K>,
) -> (Vec<K>, K) {
    assert_eq!(
        proof.round_msgs.len(),
        log_n,
        "LogUp*: inner-product round count mismatch"
    );
    assert_eq!(
        claim,
        proof.round_msgs[0][0] + proof.round_msgs[0][1],
        "LogUp*: inner-product sumcheck claim mismatch"
    );
    let mut running_claim = claim;
    let mut point = Vec::with_capacity(log_n);
    for msg in &proof.round_msgs {
        transcript.absorb_field_vec(msg);
        let challenge = transcript.squeeze_field_elm();
        running_claim = check_round_msg_quadratic(msg, running_claim, challenge);
        point.push(challenge);
    }
    (point, running_claim)
}

impl<K: Field> LogUpStarProof<K> {
    /// Proves the LogUp identity via fractional GKR and `<T, Y> = pullback_eval`.
    ///
    /// `table` carries the already-compressed public table, padded to `Y.len()`.
    #[allow(clippy::too_many_arguments)]
    pub fn prove<F>(
        I: &[F],
        rho: &[K],
        gamma: &[K],
        table: &LogUpTable<'_, K>,
        table_rows: usize,
        pullback_eval: K,
        Y: &[K],
        transcript: &mut ProofTranscript<K>,
    ) -> (Self, LogUpPoints<K>)
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("LogUpStarProof::prove");

        let t_y = table.values();
        assert_eq!(t_y.len(), Y.len(), "LogUp*: table length must equal |Y|");
        let log_table = Y.len().ilog2() as usize;

        let (gkr, gkr_points) =
            LogUpStarGkrProof::prove(I, rho, gamma, log_table, table_rows, Y, transcript);

        let (inner_product_sumcheck, Y_ip_point, Y_inner_product_eval, t_claim) =
            prove_inner_product_rounds(
                Y.to_vec(),
                t_y.to_vec(),
                pullback_eval,
                log_table,
                transcript,
            );
        transcript.absorb_field_vec(&[t_claim, Y_inner_product_eval]);

        (
            Self {
                gkr,
                inner_product_sumcheck,
                Y_inner_product_eval,
                T_eval: t_claim,
            },
            LogUpPoints {
                i: gkr_points.i,
                y_logup: gkr_points.y_logup,
                y_ip: Y_ip_point,
            },
        )
    }

    /// Verify one LogUp* instance against a public compressed table.
    #[allow(clippy::too_many_arguments)]
    pub fn verify<F>(
        proof: &Self,
        pullback_eval: K,
        table: &LogUpTable<'_, K>,
        table_rows: usize,
        rho: &[K],
        gamma: &[K],
        log_table: usize,
        transcript: &mut ProofTranscript<K>,
    ) -> LogUpPoints<K>
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("LogUpStarProof::verify");

        let gkr_points = LogUpStarGkrProof::verify::<F>(
            &proof.gkr, table_rows, rho, gamma, log_table, transcript,
        );

        let (Y_ip_point, terminal_claim) = verify_inner_product_rounds(
            &proof.inner_product_sumcheck,
            pullback_eval,
            log_table,
            transcript,
        );

        let t_claim = proof.T_eval;
        let y_claim = proof.Y_inner_product_eval;
        transcript.absorb_field_vec(&[t_claim, y_claim]);

        assert_eq!(
            t_claim * y_claim,
            terminal_claim,
            "LogUp*: inner-product terminal product mismatch"
        );
        // public table opening at the inner-product point
        assert_eq!(
            t_claim,
            table.eval_at(&Y_ip_point),
            "LogUp*: public table evaluation mismatch"
        );

        LogUpPoints {
            i: gkr_points.i,
            y_logup: gkr_points.y_logup,
            y_ip: Y_ip_point,
        }
    }
}

/// Build pushforward `Y[j] = sum_{z: I[z]=j} eq(γ,ρ)[z]`.
pub fn build_weighted_pushforward<F, K>(I: &[F], gamma: &[K], rho: &[K], table_len: usize) -> Vec<K>
where
    F: OddPrimeTowerSubfield,
    K: OddPrimeTowerExtension<F>,
{
    profile!("logup_star_build_pushforward");

    let n_gamma = 1usize << gamma.len();
    let n_rho = 1usize << rho.len();
    assert_eq!(
        I.len(),
        n_gamma * n_rho,
        "LogUp*: I length must be 2^{{|gamma|+|rho|}}"
    );
    for &val in I {
        let row = val.to_u64() as usize;
        assert!(
            row < table_len,
            "LogUp*: I row {} exceeds table_len {table_len}",
            val.to_u64()
        );
    }

    let eq_gamma = tensor_expand(gamma);
    let eq_rho = tensor_expand(rho);

    let add_hi = |hi: usize, y: &mut [K]| {
        let w_hi = eq_rho[hi];
        let base = hi * n_gamma;
        for lo in 0..n_gamma {
            let weight = eq_gamma[lo] * w_hi;
            if weight.is_zero() {
                continue;
            }
            y[I[base + lo].to_u64() as usize] += weight;
        }
    };

    #[cfg(feature = "parallel")]
    {
        if n_rho * n_gamma >= PAR_THRESHOLD {
            return (0..n_rho)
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
                );
        }
    }

    let mut y = vec![K::ZERO; table_len];
    for hi in 0..n_rho {
        add_hi(hi, &mut y);
    }
    y
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        falcon::{
            algebra::certificate::digits_t,
            params::{FALCON_RING_DEGREE, FalconParameters, LOOKUP_TABLE_LOG, LOOKUP_TABLE_ROWS},
            test_vectors::load_from_test_vectors,
        },
        field::{
            FalconOddPrimeTower8, extension_field::ExtensionField, falcon::Fp12289, field::Field,
            tower::odd_prime::OddPrimeTowerSubfield,
        },
    };
    use rand::{Rng, SeedableRng, rngs::StdRng};

    type F = Fp12289;
    type K = FalconOddPrimeTower8;

    fn compressed_ty(eta: K) -> Vec<K> {
        let eta2 = eta * eta;
        let eta4 = eta2 * eta2;
        let lambda_inv = ((K::ONE + eta) * (K::ONE + eta2) * (K::ONE + eta4)).invert();
        let mut table = vec![K::ZERO; 1 << LOOKUP_TABLE_LOG];
        for a in 0..LOOKUP_TABLE_ROWS {
            let digits = digits_t(F::from_canonical_u64(a as u64));
            let mut value = K::ZERO;
            let mut eta_pow = K::ONE;
            for digit in digits {
                value += eta_pow * K::lift(F::from_canonical_u64(digit as u64));
                eta_pow *= eta;
            }
            table[a] = value * lambda_inv;
        }
        table
    }

    /// dubious prover lie technique for testing
    enum LogUpMutate {
        None,
        YLogupEval,
        YInnerProductEval,
        IEval,
        PullbackEval,
        TableEntry,
        FractionalGkrRound,
        FractionalGkrTerminal,
        InnerProductRound,
    }

    fn run_logup_star(n_rho: usize, mutate: LogUpMutate) {
        let config = FalconParameters::new(n_rho);

        let witness = load_from_test_vectors(config.num_signatures);

        let s0: Vec<F> = witness.s0.clone();
        let s1: Vec<F> = witness.s1.clone();
        let n = FALCON_RING_DEGREE;
        let mut I = Vec::with_capacity(n_rho * 2 * n);
        for hi in 0..n_rho {
            I.extend_from_slice(&s0[hi * n..(hi + 1) * n]);
            I.extend_from_slice(&s1[hi * n..(hi + 1) * n]);
        }

        let mut rng = StdRng::seed_from_u64(42);
        let rho: Vec<K> = (0..n_rho.ilog2() as usize)
            .map(|_| K::lift(F::from_canonical_u64(rng.random_range(0..1000))))
            .collect();
        let gamma: Vec<K> = (0..(2 * n).ilog2() as usize)
            .map(|_| K::lift(F::from_canonical_u64(rng.random_range(0..1000))))
            .collect();
        let eta = K::lift(F::from_canonical_u64(rng.random_range(1..1000)));

        let table_len = 1usize << LOOKUP_TABLE_LOG;
        let Y = build_weighted_pushforward(&I, &gamma, &rho, table_len);
        let mut t_y = compressed_ty(eta);

        let eq_gamma = tensor_expand(&gamma);
        let eq_rho = tensor_expand(&rho);
        let mut pullback_eval = K::ZERO;
        for hi in 0..n_rho {
            let w_hi = eq_rho[hi];
            for lo in 0..(2 * n) {
                let weight = eq_gamma[lo] * w_hi;
                if weight.is_zero() {
                    continue;
                }
                let row = I[hi * 2 * n + lo].to_u64() as usize;
                pullback_eval += weight * t_y[row];
            }
        }

        assert_eq!(pullback_eval, inner_product(&t_y, &Y));

        let mut transcript = ProofTranscript::new();
        transcript.absorb_bytes(b"y-commitment");
        let (mut proof, claims) = LogUpStarProof::prove(
            &I,
            &rho,
            &gamma,
            &LogUpTable::from_values(&t_y),
            LOOKUP_TABLE_ROWS,
            pullback_eval,
            &Y,
            &mut transcript,
        );

        let mut verifier_transcript = ProofTranscript::new();
        verifier_transcript.absorb_bytes(b"y-commitment");
        let mut verifier_pullback_eval = pullback_eval;

        match mutate {
            LogUpMutate::None => {}
            LogUpMutate::YLogupEval => proof.gkr.terminals.Y_logup_eval += K::ONE,
            LogUpMutate::YInnerProductEval => proof.Y_inner_product_eval += K::ONE,
            LogUpMutate::IEval => proof.gkr.terminals.I_eval += K::ONE,
            LogUpMutate::PullbackEval => verifier_pullback_eval += K::ONE,
            LogUpMutate::TableEntry => t_y[0] += K::ONE,
            LogUpMutate::FractionalGkrRound => {
                if let Some(layer) = proof.gkr.fractional_gkr.local_layers.last_mut() {
                    if let Some(round) = layer.round_msgs.last_mut() {
                        round[0] += K::ONE;
                    }
                }
            }
            LogUpMutate::FractionalGkrTerminal => {
                if let Some(layer) = proof.gkr.fractional_gkr.local_layers.last_mut() {
                    layer.p_left += K::ONE;
                }
            }
            LogUpMutate::InnerProductRound => {
                proof.inner_product_sumcheck.round_msgs[0][0] += K::ONE;
            }
        }

        let verifier_claims = LogUpStarProof::verify::<F>(
            &proof,
            verifier_pullback_eval,
            &LogUpTable::from_values(&t_y),
            LOOKUP_TABLE_ROWS,
            &rho,
            &gamma,
            LOOKUP_TABLE_LOG,
            &mut verifier_transcript,
        );

        assert_eq!(claims.i, verifier_claims.i);
        assert_eq!(claims.y_logup, verifier_claims.y_logup);
        assert_eq!(claims.y_ip, verifier_claims.y_ip);

        assert_eq!(
            proof.gkr.terminals.Y_logup_eval,
            inner_product(&Y, &tensor_expand(&claims.y_logup))
        );
        assert_eq!(
            proof.Y_inner_product_eval,
            inner_product(&Y, &tensor_expand(&claims.y_ip))
        );

        let eq_I = tensor_expand(&verifier_claims.i);
        let mut expected_I = K::ZERO;
        for (z, &val) in I.iter().enumerate() {
            expected_I += eq_I[z] * K::lift(val);
        }
        assert_eq!(proof.gkr.terminals.I_eval, expected_I);
    }

    /// The pre-Step-4 vector build of the GKR table-half denominators.
    ///
    /// Labels are reduced mod the subfield modulus, which is what the field
    /// element `Σ_b 2^b bit_b(j)` in `build_gkr_leaves` denotes. Falcon's real
    /// instances use `rows ≤ 12289`, so no reduction happens there.
    fn table_denominator_vector(c: K, rows: usize, log_table: usize) -> Vec<K> {
        let mut d = vec![K::ONE; 1usize << log_table];
        for (j, slot) in d.iter_mut().enumerate().take(rows) {
            *slot = c - K::lift(F::from_canonical_u64(j as u64 % F::MODULUS_U64));
        }
        d
    }

    #[test]
    fn test_table_denominator_eval_matches_vector() {
        let mut rng = StdRng::seed_from_u64(23);
        for (rows, log_table) in [
            (12289usize, 14usize),
            (1024, 10),
            (1024, 14),
            (5, 3),
            (5, 14),
            (1 << 14, 14),
        ] {
            for _ in 0..4 {
                let c = K::random(&mut rng);
                let r: Vec<K> = (0..log_table).map(|_| K::random(&mut rng)).collect();
                let d = table_denominator_vector(c, rows, log_table);
                assert_eq!(
                    super::table_denominator_eval(c, rows, &r),
                    inner_product(&d, &tensor_expand(&r)),
                    "rows={rows} log_table={log_table}"
                );
            }
        }
    }

    #[test]
    fn test_identity_table_eval_matches_vector() {
        let mut rng = StdRng::seed_from_u64(31);
        for log_table in 1..=12usize {
            let t_id: Vec<K> = (0..1usize << log_table)
                .map(|i| K::lift(F::from_canonical_u64(i as u64)))
                .collect();
            let r: Vec<K> = (0..log_table).map(|_| K::random(&mut rng)).collect();
            assert_eq!(
                identity_table_eval(&r),
                inner_product(&t_id, &tensor_expand(&r))
            );
        }
    }

    #[test]
    fn test_logup_star_prove_verify_valid() {
        run_logup_star(8, LogUpMutate::None);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_Y_logup_eval() {
        run_logup_star(8, LogUpMutate::YLogupEval);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_Y_inner_product_eval() {
        run_logup_star(8, LogUpMutate::YInnerProductEval);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_I_eval() {
        run_logup_star(8, LogUpMutate::IEval);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_pullback_eval() {
        run_logup_star(8, LogUpMutate::PullbackEval);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_table_entry() {
        run_logup_star(8, LogUpMutate::TableEntry);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_fractional_gkr_round() {
        run_logup_star(8, LogUpMutate::FractionalGkrRound);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_fractional_gkr_terminal() {
        run_logup_star(8, LogUpMutate::FractionalGkrTerminal);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_inner_product_round() {
        run_logup_star(8, LogUpMutate::InnerProductRound);
    }

    struct PairFixture {
        s1: Vec<F>,
        s2: Vec<F>,
        rho: Vec<K>,
        gamma: Vec<K>,
        t_y: Vec<K>,
        Y1: Vec<K>,
        Y2: Vec<K>,
        v1: K,
        v2: K,
        table_rows: usize,
        table_log: usize,
    }

    fn pair_fixture() -> PairFixture {
        let num_signatures = 8;
        let witness = load_from_test_vectors(num_signatures);
        let s1: Vec<F> = witness.s0.clone();
        let s2: Vec<F> = witness.s1.clone();
        let n = FALCON_RING_DEGREE;
        let mut rng = StdRng::seed_from_u64(7);
        let rho: Vec<K> = (0..num_signatures.ilog2() as usize)
            .map(|_| K::lift(F::from_canonical_u64(rng.random_range(1..500))))
            .collect();
        let gamma: Vec<K> = (0..n.ilog2() as usize)
            .map(|_| K::lift(F::from_canonical_u64(rng.random_range(1..500))))
            .collect();
        let eta = K::lift(F::from_canonical_u64(9));
        let table_len = 1usize << LOOKUP_TABLE_LOG;
        let t_y = compressed_ty(eta);
        let Y1 = build_weighted_pushforward(&s1, &gamma, &rho, table_len);
        let Y2 = build_weighted_pushforward(&s2, &gamma, &rho, table_len);
        let v1 = inner_product(&t_y, &Y1);
        let v2 = inner_product(&t_y, &Y2);
        PairFixture {
            s1,
            s2,
            rho,
            gamma,
            t_y,
            Y1,
            Y2,
            v1,
            v2,
            table_rows: LOOKUP_TABLE_ROWS,
            table_log: LOOKUP_TABLE_LOG,
        }
    }

    /// The lookup stage's shape in miniature: a batched pair GKR followed by a
    /// single `γ_ip`-batched `⟨·, T_y⟩` sumcheck covering both instances.
    struct PairProof {
        gkr: BatchedLogUpStarPairGkrProof<K>,
        ip: InnerProductSumcheckProof<K>,
        T_eval: K,
        y1_ip: K,
        y2_ip: K,
    }

    fn prove_pair_on(
        f: &PairFixture,
        transcript: &mut ProofTranscript<K>,
    ) -> (PairProof, LogUpPoints<K>) {
        transcript.absorb_bytes(b"Y1");
        transcript.absorb_bytes(b"Y2");
        let (gkr, pts) = BatchedLogUpStarPairGkrProof::prove(
            &f.s1,
            &f.s2,
            &f.rho,
            &f.gamma,
            f.table_log,
            f.table_rows,
            &f.Y1,
            &f.Y2,
            transcript,
        );

        let gamma_ip = transcript.squeeze_field_elm();
        let mut y_comb = f.Y1.clone();
        for (dst, &b) in y_comb.iter_mut().zip(f.Y2.iter()) {
            *dst += gamma_ip * b;
        }
        let (ip, y_ip, y_comb_eval, T_eval) = super::prove_inner_product_rounds(
            y_comb,
            f.t_y.clone(),
            f.v1 + gamma_ip * f.v2,
            f.table_log,
            transcript,
        );
        let eq_ip = tensor_expand(&y_ip);
        let y1_ip = inner_product(&f.Y1, &eq_ip);
        let y2_ip = inner_product(&f.Y2, &eq_ip);
        assert_eq!(y1_ip + gamma_ip * y2_ip, y_comb_eval);
        transcript.absorb_field_vec(&[T_eval, y1_ip, y2_ip]);

        (
            PairProof {
                gkr,
                ip,
                T_eval,
                y1_ip,
                y2_ip,
            },
            LogUpPoints {
                i: pts.i,
                y_logup: pts.y_logup,
                y_ip,
            },
        )
    }

    fn verify_pair_on(
        f: &PairFixture,
        proof: &PairProof,
        v1: K,
        v2: K,
        t_y: &[K],
        transcript: &mut ProofTranscript<K>,
    ) -> LogUpPoints<K> {
        transcript.absorb_bytes(b"Y1");
        transcript.absorb_bytes(b"Y2");
        let pts = BatchedLogUpStarPairGkrProof::verify::<F>(
            &proof.gkr,
            f.table_rows,
            &f.rho,
            &f.gamma,
            f.table_log,
            transcript,
        );

        let gamma_ip = transcript.squeeze_field_elm();
        let (y_ip, terminal) = super::verify_inner_product_rounds(
            &proof.ip,
            v1 + gamma_ip * v2,
            f.table_log,
            transcript,
        );
        transcript.absorb_field_vec(&[proof.T_eval, proof.y1_ip, proof.y2_ip]);
        assert_eq!(
            proof.T_eval * (proof.y1_ip + gamma_ip * proof.y2_ip),
            terminal,
            "batched pair: inner-product terminal product mismatch"
        );
        assert_eq!(
            proof.T_eval,
            inner_product(t_y, &tensor_expand(&y_ip)),
            "batched pair: public T_y evaluation mismatch"
        );

        LogUpPoints {
            i: pts.i,
            y_logup: pts.y_logup,
            y_ip,
        }
    }

    #[test]
    fn test_batched_logup_pair_prove_verify_and_transcript() {
        let f = pair_fixture();
        let mut t = ProofTranscript::new();
        let (proof, points) = prove_pair_on(&f, &mut t);

        let mut tv = ProofTranscript::new();
        let vpoints = verify_pair_on(&f, &proof, f.v1, f.v2, &f.t_y, &mut tv);
        assert_eq!(points, vpoints);

        assert_eq!(proof.gkr.first.I_eval, super::eval_index(&f.s1, &points.i));
        assert_eq!(proof.gkr.second.I_eval, super::eval_index(&f.s2, &points.i));
        assert_eq!(
            proof.gkr.first.Y_logup_eval,
            inner_product(&f.Y1, &tensor_expand(&points.y_logup))
        );
        assert_eq!(
            proof.gkr.second.Y_logup_eval,
            inner_product(&f.Y2, &tensor_expand(&points.y_logup))
        );
        assert_eq!(
            proof.y1_ip,
            inner_product(&f.Y1, &tensor_expand(&points.y_ip))
        );
        assert_eq!(
            proof.y2_ip,
            inner_product(&f.Y2, &tensor_expand(&points.y_ip))
        );
        assert_eq!(
            proof.T_eval,
            inner_product(&f.t_y, &tensor_expand(&points.y_ip))
        );
        assert_eq!(f.v1, inner_product(&f.t_y, &f.Y1));
        assert_eq!(f.v2, inner_product(&f.t_y, &f.Y2));
    }

    #[test]
    fn test_batched_pair_terminals_match_independent_mles() {
        let f = pair_fixture();
        let mut t = ProofTranscript::new();
        let (proof, points) = prove_pair_on(&f, &mut t);

        let mut ti = ProofTranscript::new();
        ti.absorb_bytes(b"indep-Y1");
        let (p1, i1) = LogUpStarProof::prove(
            &f.s1,
            &f.rho,
            &f.gamma,
            &LogUpTable::from_values(&f.t_y),
            f.table_rows,
            f.v1,
            &f.Y1,
            &mut ti,
        );
        ti.absorb_bytes(b"indep-Y2");
        let (p2, i2) = LogUpStarProof::prove(
            &f.s2,
            &f.rho,
            &f.gamma,
            &LogUpTable::from_values(&f.t_y),
            f.table_rows,
            f.v2,
            &f.Y2,
            &mut ti,
        );

        assert_ne!(i1.i, i2.i);
        assert_ne!(points.i, i1.i);

        assert_eq!(p1.gkr.terminals.I_eval, super::eval_index(&f.s1, &i1.i));
        assert_eq!(p2.gkr.terminals.I_eval, super::eval_index(&f.s2, &i2.i));
        assert_eq!(proof.gkr.first.I_eval, super::eval_index(&f.s1, &points.i));
        assert_eq!(proof.gkr.second.I_eval, super::eval_index(&f.s2, &points.i));
        assert_eq!(
            p1.gkr.terminals.Y_logup_eval,
            inner_product(&f.Y1, &tensor_expand(&i1.y_logup))
        );
        assert_eq!(
            p2.gkr.terminals.Y_logup_eval,
            inner_product(&f.Y2, &tensor_expand(&i2.y_logup))
        );
        assert_eq!(inner_product(&f.t_y, &f.Y1), f.v1);
        assert_eq!(inner_product(&f.t_y, &f.Y2), f.v2);
    }

    enum PairProofMutate {
        S1IEval,
        S2IEval,
        Y1Logup,
        Y2Logup,
        Y1Ip,
        Y2Ip,
        TEval,
        SwapIEvals,
        GkrS1,
        GkrS2,
        GkrRound,
        IpRound,
        Pullback,
    }

    fn mutate_pair(proof: &mut PairProof, kind: PairProofMutate) {
        match kind {
            PairProofMutate::S1IEval => proof.gkr.first.I_eval += K::ONE,
            PairProofMutate::S2IEval => proof.gkr.second.I_eval += K::ONE,
            PairProofMutate::Y1Logup => proof.gkr.first.Y_logup_eval += K::ONE,
            PairProofMutate::Y2Logup => proof.gkr.second.Y_logup_eval += K::ONE,
            PairProofMutate::Y1Ip => proof.y1_ip += K::ONE,
            PairProofMutate::Y2Ip => proof.y2_ip += K::ONE,
            PairProofMutate::TEval => proof.T_eval += K::ONE,
            PairProofMutate::SwapIEvals => {
                std::mem::swap(&mut proof.gkr.first.I_eval, &mut proof.gkr.second.I_eval)
            }
            PairProofMutate::GkrS1 => proof.gkr.batched_gkr.local_layers[0].first.p_left += K::ONE,
            PairProofMutate::GkrS2 => proof.gkr.batched_gkr.local_layers[0].second.q_left += K::ONE,
            PairProofMutate::GkrRound => {
                proof.gkr.batched_gkr.local_layers[0].round_msgs[0][0] += K::ONE;
            }
            PairProofMutate::IpRound => {
                proof.ip.round_msgs[0][0] += K::ONE;
            }
            PairProofMutate::Pullback => {}
        }
    }

    fn assert_pair_rejects(kind: PairProofMutate) {
        let f = pair_fixture();
        let mut t = ProofTranscript::new();
        let (mut proof, _) = prove_pair_on(&f, &mut t);
        let mut v1 = f.v1;
        let v2 = f.v2;
        if matches!(kind, PairProofMutate::Pullback) {
            v1 += K::ONE;
        } else {
            mutate_pair(&mut proof, kind);
        }
        let mut tv = ProofTranscript::new();
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            verify_pair_on(&f, &proof, v1, v2, &f.t_y, &mut tv);
        }));
        assert!(panicked.is_err());
    }

    #[test]
    fn test_batched_pair_rejects_corrupt_s1_source() {
        assert_pair_rejects(PairProofMutate::S1IEval);
    }
    #[test]
    fn test_batched_pair_rejects_corrupt_s2_source() {
        assert_pair_rejects(PairProofMutate::S2IEval);
    }
    #[test]
    fn test_batched_pair_rejects_corrupt_y1_logup() {
        assert_pair_rejects(PairProofMutate::Y1Logup);
    }
    #[test]
    fn test_batched_pair_rejects_corrupt_y2_logup() {
        assert_pair_rejects(PairProofMutate::Y2Logup);
    }
    #[test]
    fn test_batched_pair_rejects_corrupt_y1_ip() {
        assert_pair_rejects(PairProofMutate::Y1Ip);
    }
    #[test]
    fn test_batched_pair_rejects_corrupt_y2_ip() {
        assert_pair_rejects(PairProofMutate::Y2Ip);
    }
    #[test]
    fn test_batched_pair_rejects_corrupt_table_eval() {
        assert_pair_rejects(PairProofMutate::TEval);
    }
    #[test]
    fn test_batched_pair_rejects_swapped_source_terminals() {
        assert_pair_rejects(PairProofMutate::SwapIEvals);
    }
    #[test]
    fn test_batched_pair_rejects_corrupt_gkr_s1() {
        assert_pair_rejects(PairProofMutate::GkrS1);
    }
    #[test]
    fn test_batched_pair_rejects_corrupt_gkr_s2() {
        assert_pair_rejects(PairProofMutate::GkrS2);
    }
    #[test]
    fn test_batched_pair_rejects_corrupt_gkr_round() {
        assert_pair_rejects(PairProofMutate::GkrRound);
    }
    #[test]
    fn test_batched_pair_rejects_corrupt_ip_round() {
        assert_pair_rejects(PairProofMutate::IpRound);
    }
    #[test]
    fn test_batched_pair_rejects_wrong_pullback() {
        assert_pair_rejects(PairProofMutate::Pullback);
    }

    /// A verifier whose transcript diverged before the batching challenge must
    /// reject: `γ` and `c` are then different field elements.
    #[test]
    fn test_batched_pair_rejects_transcript_divergence() {
        let f = pair_fixture();
        let mut t = ProofTranscript::new();
        let (proof, _) = prove_pair_on(&f, &mut t);
        let mut tv = ProofTranscript::new();
        tv.absorb_bytes(b"divergence");
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            verify_pair_on(&f, &proof, f.v1, f.v2, &f.t_y, &mut tv);
        }));
        assert!(panicked.is_err());
    }

    #[cfg(feature = "parallel")]
    #[test]
    fn test_serial_pushforward_matches_parallel() {
        use crate::falcon::params::FALCON_Q;
        let mut rng = StdRng::seed_from_u64(19);
        for (n_gamma_log, n_rho_log, table_len) in
            [(9usize, 3usize, 1 << 14), (9, 5, 1 << 14), (2, 4, 1 << 10)]
        {
            let n_gamma = 1usize << n_gamma_log;
            let n_rho = 1usize << n_rho_log;
            let gamma: Vec<K> = (0..n_gamma_log)
                .map(|_| K::lift(F::from_canonical_u64(rng.random_range(1..200))))
                .collect();
            let rho: Vec<K> = (0..n_rho_log)
                .map(|_| K::lift(F::from_canonical_u64(rng.random_range(1..200))))
                .collect();
            let I: Vec<F> = (0..n_gamma * n_rho)
                .map(|_| {
                    F::from_canonical_u64(
                        rng.random_range(0..table_len.min(FALCON_Q as usize) as u64),
                    )
                })
                .collect();
            let eq_gamma = tensor_expand(&gamma);
            let eq_rho = tensor_expand(&rho);
            let mut serial = vec![K::ZERO; table_len];
            for hi in 0..n_rho {
                let w_hi = eq_rho[hi];
                let base = hi * n_gamma;
                for lo in 0..n_gamma {
                    let weight = eq_gamma[lo] * w_hi;
                    if weight.is_zero() {
                        continue;
                    }
                    serial[I[base + lo].to_u64() as usize] += weight;
                }
            }
            let via_api = build_weighted_pushforward(&I, &gamma, &rho, table_len);
            assert_eq!(serial, via_api);
        }
    }
}
