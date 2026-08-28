//! Section 5.6: CRT bridge (`Π_CRT`).
//!
//! Incoming LogUp* source terminals (shared for s1 and s2):
//!
//! ```text
//! v1' = s1̃(ψ_σ, ψ_i)     (virtual paper-s1)
//! v2' = s2̃(ψ_σ, ψ_i)     (committed paper-s2)
//! ```
//!
//! Batched identity (degree ≤ 3 in `(σ, k)`), Eq. (39):
//!
//! ```text
//! v2' + τ (t̃(ψ_i) − v1')
//!   = Σ_{σ,k} eq_{ψ_σ}(σ) w_ψ(k) (1 + τ h^C(σ,k)) C(s2_σ)(k)
//! ```
//!
//! First sumcheck → `v_h`, `v_C`. Second (degree 2 in `j`) → `v_s2`.

#![allow(non_snake_case)]

use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{fold_mle_low_to_high, inner_product, tensor_expand},
    },
    falcon::{
        algebra::crt::{s2_at_r_sigma_mixed, u_r_k_structured, w_psi_structured},
        params::{FALCON_RING_DEGREE, FalconParameters},
        proof::CrtBridgeProof,
        ring_ops::ntt::NttPlan,
    },
    field::{
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    pcs::ring_switching::lift_unpacked_mle_coeffs,
    profile,
    sumcheck::sumcheck::{check_round_msg_cubic, check_round_msg_quadratic, deg3_inv6},
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// Returns `(proof, s2_point, h_c_point)` with `s2_point = r_j || r_σ`.
#[allow(clippy::too_many_arguments)]
pub fn prove<F, K>(
    t: &[F],
    s2: &[F],
    h_crt: &[F],
    psi_sigma: &[K],
    psi_i: &[K],
    v1_prime: K,
    v2_prime: K,
    transcript: &mut ProofTranscript<K>,
) -> (CrtBridgeProof<K>, Vec<K>, Vec<K>)
where
    F: Field + OddPrimeTowerSubfield,
    K: Field + OddPrimeTowerExtension<F>,
{
    profile!("crt_bridge::prove");

    let n = FALCON_RING_DEGREE;
    let omega_2n = K::lift(FalconParameters::omega_2n());
    let omega_n = K::lift(FalconParameters::omega_n());
    let plan = NttPlan::new(n, FalconParameters::omega_2n(), FalconParameters::omega_n());
    let mut s2_crt = lift_unpacked_mle_coeffs::<F, K>(&plan.forward_crt_rows(s2));
    let mut h_c = lift_unpacked_mle_coeffs::<F, K>(h_crt);

    let (nu, mu) = (psi_i.len(), psi_sigma.len());
    debug_assert_eq!(n, 1usize << nu);
    let tau = transcript.squeeze_field_elm();

    let t_at_psi_i = inner_product(&tensor_expand(psi_i), &lift_unpacked_mle_coeffs(t));
    let mut running_claim = v2_prime + tau * (t_at_psi_i - v1_prime);

    let mut eq_psi_sigma = tensor_expand(psi_sigma);
    let mut w = w_psi_structured(psi_i, omega_2n, n);

    // storage
    let mut r_k = Vec::with_capacity(nu);
    let mut r_sigma = Vec::with_capacity(mu);
    let mut r_j = Vec::with_capacity(nu);
    let mut k_rounds = Vec::with_capacity(nu);
    let mut sigma_rounds = Vec::with_capacity(mu);
    let mut j_rounds = Vec::with_capacity(nu);
    let inv6 = deg3_inv6::<K>();

    for _ in 0..nu {
        // compute and absorb round msg
        let g = k_variables_round_msg_deg_3::<F, K>(
            w.len(),
            1 << mu,
            &eq_psi_sigma,
            &w,
            &h_c,
            &s2_crt,
            tau,
        );
        transcript.absorb_field_vec(&g);

        // squeeze challenge
        let r = transcript.squeeze_field_elm();

        // compute + check next round claim
        running_claim = check_round_msg_cubic(&g, running_claim, r, inv6);

        // save challenge and round msg for later
        r_k.push(r);
        k_rounds.push(g);

        // variable bindings
        fold_mle_low_to_high(&mut w, r);
        fold_mle_low_to_high(&mut h_c, r);
        fold_mle_low_to_high(&mut s2_crt, r);
    }

    let w_scalar = w[0];

    for _ in 0..mu {
        // compute and absorb round msg
        let g = sigma_variables_round_msg_deg_3(
            eq_psi_sigma.len(),
            w_scalar,
            &eq_psi_sigma,
            &h_c,
            &s2_crt,
            tau,
        );
        transcript.absorb_field_vec(&g);

        // squeeze challenge
        let r = transcript.squeeze_field_elm();

        // compute + check next round claim
        running_claim = check_round_msg_cubic(&g, running_claim, r, inv6);

        // save challenge and round msg for later
        r_sigma.push(r);
        sigma_rounds.push(g);

        // variable bindings
        fold_mle_low_to_high(&mut eq_psi_sigma, r);
        fold_mle_low_to_high(&mut h_c, r);
        fold_mle_low_to_high(&mut s2_crt, r);
    }

    let v_h = h_c[0];
    let eq = eq_psi_sigma[0];
    let one_plus_tau_h = K::ONE + tau * v_h;
    let v_C = s2_crt[0];
    assert_eq!(running_claim, eq * w_scalar * one_plus_tau_h * v_C,);

    // absorb eval claims
    transcript.absorb_field_elm(v_h);
    transcript.absorb_field_elm(v_C);

    let mut c_i = u_r_k_structured(&r_k, omega_2n, omega_n, n);
    let mut s2_i = s2_at_r_sigma_mixed(s2, &r_sigma, n);

    running_claim = v_C;
    for _ in 0..nu {
        let g = j_variables_round_msg_deg_2(&c_i, &s2_i);
        transcript.absorb_field_vec(&g);
        let r = transcript.squeeze_field_elm();
        running_claim = check_round_msg_quadratic(&g, running_claim, r);

        // save challenge and round msg for later
        r_j.push(r);
        j_rounds.push(g);
        fold_mle_low_to_high(&mut c_i, r);
        fold_mle_low_to_high(&mut s2_i, r);
    }

    let v_s2 = s2_i[0];
    assert_eq!(running_claim, c_i[0] * v_s2,);

    let mut s2_point = r_j.clone();
    s2_point.extend(r_sigma.iter().copied());
    let mut h_c_point = r_k.to_vec();
    h_c_point.extend(r_sigma.iter().copied());

    transcript.absorb_field_elm(v_s2);

    (
        CrtBridgeProof {
            k_rounds,
            sigma_rounds,
            j_rounds,
            v_h,
            v_s2,
            v_crt: v_C,
        },
        s2_point,
        h_c_point,
    )
}

#[inline(always)]
fn j_variables_round_msg_deg_2<F: Field>(c_i: &[F], s2_i: &[F]) -> [F; 3] {
    let i_half = c_i.len() >> 1;
    let two = F::ONE + F::ONE;
    let (mut g_at_0, mut g_at_1, mut g_at_2) = (F::ZERO, F::ZERO, F::ZERO);
    for j in 0..i_half {
        let i_lo = j << 1;
        let i_hi = (j << 1) | 1;
        let c_lo = c_i[i_lo];
        let c_hi = c_i[i_hi];
        let d_c = c_hi - c_lo;
        let s_lo = s2_i[i_lo];
        let s_hi = s2_i[i_hi];
        let d_s = s_hi - s_lo;
        g_at_0 += c_lo * s_lo;
        g_at_1 += c_hi * s_hi;
        g_at_2 += (c_lo + two * d_c) * (s_lo + two * d_s);
    }
    [g_at_0, g_at_1, g_at_2]
}

/// Degree-3 `k`-round message.
///
/// `w` does not depend on `σ`, so its four interpolated values per `k`-pair are
/// hoisted out of the `σ` loop. Within the loop, `1 + τ·h(t)` is built from two
/// multiplications (`τ·h_lo`, `τ·d_h`) plus adds, `s(t)` walks by its own delta,
/// and `eq[σ]` is applied once per `σ` after the `k` sum. Products accumulate
/// into the tower's delayed-reduction accumulator.
///
/// Mathematically identical to the straightforward form, so round messages are
/// unchanged (see `test_k_round_msg_matches_reference`).
#[inline(always)]
fn k_variables_round_msg_deg_3<SF, F>(
    k_len: usize,
    sigma_len: usize,
    eq_psi_sigma: &[F],
    w: &[F],
    h_c: &[F],
    s2_crt: &[F],
    tau: F,
) -> [F; 4]
where
    SF: OddPrimeTowerSubfield,
    F: Field + OddPrimeTowerExtension<SF>,
{
    let k_half = k_len >> 1;

    // Per k-pair, the four w-interpolations: w(0), w(1), w(2), w(3).
    let mut w_t = Vec::with_capacity(k_half);
    for j in 0..k_half {
        let w_lo = w[j << 1];
        let d_w = w[(j << 1) | 1] - w_lo;
        let w1 = w_lo + d_w;
        let w2 = w1 + d_w;
        let w3 = w2 + d_w;
        w_t.push([w_lo, w1, w2, w3]);
    }

    let eval_sigma = |sigma: usize| {
        let mut acc = [F::zero_acc(); 4];
        let mut pending = 0usize;
        let mut totals = [F::ZERO; 4];
        let base = sigma * k_len;
        for (j, wj) in w_t.iter().enumerate() {
            let idx_lo = base + (j << 1);
            let idx_hi = idx_lo + 1;

            let h_lo = h_c[idx_lo];
            let d_th = tau * (h_c[idx_hi] - h_lo);
            let th_0 = F::ONE + tau * h_lo;
            let th_1 = th_0 + d_th;
            let th_2 = th_1 + d_th;
            let th_3 = th_2 + d_th;

            let s_0 = s2_crt[idx_lo];
            let d_s = s2_crt[idx_hi] - s_0;
            let s_1 = s_0 + d_s;
            let s_2 = s_1 + d_s;
            let s_3 = s_2 + d_s;

            for (t, ((wt, tht), st)) in wj
                .iter()
                .zip([th_0, th_1, th_2, th_3])
                .zip([s_0, s_1, s_2, s_3])
                .enumerate()
            {
                F::mul_lazy_acc(&(*wt * tht), &st, &mut acc[t]);
            }
            pending += 1;
            if pending == F::ACC_MUL_CAP {
                for t in 0..4 {
                    totals[t] += F::reduce_acc(&acc[t]);
                    acc[t] = F::zero_acc();
                }
                pending = 0;
            }
        }
        if pending > 0 {
            for t in 0..4 {
                totals[t] += F::reduce_acc(&acc[t]);
            }
        }
        let eq = eq_psi_sigma[sigma];
        (
            eq * totals[0],
            eq * totals[1],
            eq * totals[2],
            eq * totals[3],
        )
    };
    let combine = |x: (F, F, F, F), y: (F, F, F, F)| (x.0 + y.0, x.1 + y.1, x.2 + y.2, x.3 + y.3);
    #[cfg(feature = "parallel")]
    let (g_at_0, g_at_1, g_at_2, g_at_3) = (0..sigma_len)
        .into_par_iter()
        .with_min_len(8)
        .map(eval_sigma)
        .reduce(|| (F::ZERO, F::ZERO, F::ZERO, F::ZERO), combine);
    #[cfg(not(feature = "parallel"))]
    let (g_at_0, g_at_1, g_at_2, g_at_3) = (0..sigma_len)
        .map(eval_sigma)
        .fold((F::ZERO, F::ZERO, F::ZERO, F::ZERO), combine);
    [g_at_0, g_at_1, g_at_2, g_at_3]
}

#[inline(always)]
fn sigma_variables_round_msg_deg_3<F: Field>(
    sigma_len: usize,
    w_scalar: F,
    eq_psi_sigma: &[F],
    h_c: &[F],
    s2_crt: &[F],
    tau: F,
) -> [F; 4] {
    let sigma_half = sigma_len >> 1;
    let two = F::ONE + F::ONE;
    let three = two + F::ONE;
    let eval_pair = |j: usize| {
        let sigma_lo = j << 1;
        let sigma_hi = (j << 1) | 1;
        let eq_lo = eq_psi_sigma[sigma_lo];
        let eq_hi = eq_psi_sigma[sigma_hi];
        let d_eq = eq_hi - eq_lo;
        let h_lo = h_c[sigma_lo];
        let h_hi = h_c[sigma_hi];
        let d_h = h_hi - h_lo;
        let th_0 = F::ONE + tau * h_lo;
        let th_1 = F::ONE + tau * h_hi;
        let th_2 = F::ONE + tau * (h_lo + two * d_h);
        let th_3 = F::ONE + tau * (h_lo + three * d_h);
        let s_lo = s2_crt[sigma_lo];
        let s_hi = s2_crt[sigma_hi];
        let d_s = s_hi - s_lo;
        (
            w_scalar * eq_lo * th_0 * s_lo,
            w_scalar * eq_hi * th_1 * s_hi,
            w_scalar * (eq_lo + two * d_eq) * th_2 * (s_lo + two * d_s),
            w_scalar * (eq_lo + three * d_eq) * th_3 * (s_lo + three * d_s),
        )
    };
    let combine = |x: (F, F, F, F), y: (F, F, F, F)| (x.0 + y.0, x.1 + y.1, x.2 + y.2, x.3 + y.3);
    #[cfg(feature = "parallel")]
    let (g_at_0, g_at_1, g_at_2, g_at_3) = (0..sigma_half)
        .into_par_iter()
        .with_min_len(64)
        .map(eval_pair)
        .reduce(|| (F::ZERO, F::ZERO, F::ZERO, F::ZERO), combine);
    #[cfg(not(feature = "parallel"))]
    let (g_at_0, g_at_1, g_at_2, g_at_3) = (0..sigma_half)
        .map(eval_pair)
        .fold((F::ZERO, F::ZERO, F::ZERO, F::ZERO), combine);
    [g_at_0, g_at_1, g_at_2, g_at_3]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            transcript::ProofTranscript,
            utils::{inner_product, tensor_expand},
        },
        falcon::{
            params::{FALCON_OMEGA_2N, FALCON_OMEGA_N},
            ring_ops::ntt::NttPlan,
            test_vectors::load_from_test_vectors,
            verifier::crt_bridge as verify_crt,
        },
        field::{
            FalconOddPrimeTower16, extension_field::ExtensionField, falcon::Fp12289, field::Field,
        },
        pcs::ring_switching::lift_unpacked_mle_coeffs,
    };
    use rand::{SeedableRng, rngs::StdRng};

    type F = Fp12289;
    type K = FalconOddPrimeTower16;

    fn run(num_signatures: usize, valid: bool) {
        let mut rng = StdRng::seed_from_u64(2);
        let witness = load_from_test_vectors(num_signatures);
        let n = FALCON_RING_DEGREE;
        let mu = num_signatures.ilog2() as usize;
        let nu = n.ilog2() as usize;
        let t = witness.t;
        let s0 = lift_unpacked_mle_coeffs(&witness.s0);
        let mut s2_f = witness.s1;
        let s2 = lift_unpacked_mle_coeffs(&s2_f);
        let plan = NttPlan::new(n, FALCON_OMEGA_2N, FALCON_OMEGA_N);
        let h_crt = plan.forward_crt_rows(&witness.h);
        let omega_2n = K::lift(FALCON_OMEGA_2N);
        let omega_n = K::lift(FALCON_OMEGA_N);
        let psi_sigma: Vec<K> = (0..mu).map(|_| K::random(&mut rng)).collect();
        let psi_i: Vec<K> = (0..nu).map(|_| K::random(&mut rng)).collect();
        let mut eval_point = psi_i.clone();
        eval_point.extend_from_slice(&psi_sigma);
        let eq = tensor_expand(&eval_point);
        let v1_prime = inner_product(&eq, &s0);
        let v2_prime = inner_product(&eq, &s2);
        if !valid {
            s2_f[0] += F::ONE;
        }
        let mut prover_t = ProofTranscript::new();
        let (proof, _, _) = prove(
            &t,
            &s2_f,
            &h_crt,
            &psi_sigma,
            &psi_i,
            v1_prime,
            v2_prime,
            &mut prover_t,
        );
        let mut verifier_t = ProofTranscript::new();
        verify_crt::verify(
            &t,
            &psi_sigma,
            &psi_i,
            v1_prime,
            v2_prime,
            omega_2n,
            omega_n,
            &proof,
            &mut verifier_t,
        );
    }

    /// The straightforward degree-3 `k`-round message, as written before the
    /// hoisting/delta/accumulator rewrite. Kept only to pin the optimized form.
    fn k_round_msg_reference<F: Field>(
        k_len: usize,
        sigma_len: usize,
        eq_psi_sigma: &[F],
        w: &[F],
        h_c: &[F],
        s2_crt: &[F],
        tau: F,
    ) -> [F; 4] {
        let k_half = k_len >> 1;
        let two = F::ONE + F::ONE;
        let three = two + F::ONE;
        let (mut g0, mut g1, mut g2, mut g3) = (F::ZERO, F::ZERO, F::ZERO, F::ZERO);
        for sigma in 0..sigma_len {
            let eq = eq_psi_sigma[sigma];
            for j in 0..k_half {
                let k_lo = j << 1;
                let k_hi = (j << 1) | 1;
                let idx_lo = sigma * k_len + k_lo;
                let idx_hi = sigma * k_len + k_hi;
                let w_lo = w[k_lo];
                let w_hi = w[k_hi];
                let d_w = w_hi - w_lo;
                let h_lo = h_c[idx_lo];
                let h_hi = h_c[idx_hi];
                let d_h = h_hi - h_lo;
                let th_0 = F::ONE + tau * h_lo;
                let th_1 = F::ONE + tau * h_hi;
                let th_2 = F::ONE + tau * (h_lo + two * d_h);
                let th_3 = F::ONE + tau * (h_lo + three * d_h);
                let s_lo = s2_crt[idx_lo];
                let s_hi = s2_crt[idx_hi];
                let d_s = s_hi - s_lo;
                g0 += eq * w_lo * th_0 * s_lo;
                g1 += eq * w_hi * th_1 * s_hi;
                g2 += eq * (w_lo + two * d_w) * th_2 * (s_lo + two * d_s);
                g3 += eq * (w_lo + three * d_w) * th_3 * (s_lo + three * d_s);
            }
        }
        [g0, g1, g2, g3]
    }

    #[test]
    fn test_k_round_msg_matches_reference() {
        let mut rng = StdRng::seed_from_u64(101);
        for (k_len, sigma_len) in [(2usize, 1usize), (8, 4), (512, 8), (64, 16)] {
            let eq_psi_sigma: Vec<K> = (0..sigma_len).map(|_| K::random(&mut rng)).collect();
            let w: Vec<K> = (0..k_len).map(|_| K::random(&mut rng)).collect();
            let h_c: Vec<K> = (0..k_len * sigma_len)
                .map(|_| K::random(&mut rng))
                .collect();
            let s2_crt: Vec<K> = (0..k_len * sigma_len)
                .map(|_| K::random(&mut rng))
                .collect();
            let tau = K::random(&mut rng);
            assert_eq!(
                super::k_variables_round_msg_deg_3::<F, K>(
                    k_len,
                    sigma_len,
                    &eq_psi_sigma,
                    &w,
                    &h_c,
                    &s2_crt,
                    tau
                ),
                k_round_msg_reference(k_len, sigma_len, &eq_psi_sigma, &w, &h_c, &s2_crt, tau),
                "k_len={k_len} sigma_len={sigma_len}"
            );
        }
    }

    #[test]
    fn run_valid() {
        run(8, true);
    }

    #[test]
    #[should_panic]
    fn run_invalid() {
        run(8, false);
    }
}
