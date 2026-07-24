use crate::{
    core::{
        proof::{
            Proof, ProofEncodingField, ProofSizeComponent, field_elements_breakdown,
            sumcheck_round_msgs_breakdown,
        },
        proof_bytes::{ProofBytes, ProofReader},
        transcript::ProofTranscript,
        utils::{Error, fold_mle_high_to_low, fold_mle_low_to_high, inner_product, tensor_expand},
    },
    field::{extension_field::ExtensionField, field::Field},
    pcs::ring_switching::lift_unpacked_mle_coeffs,
    profile,
    sumcheck::sumcheck::check_round_msg_deg_generic,
};
use crate::{
    falcon::{
        constants::{FALCON_OMEGA_2N, FALCON_OMEGA_N, FALCON_RING_DEGREE, MAX_NUM_SIGNATURES},
        ring_ops::{
            crt::{crt_matrix, forward_crt, inverse_crt_matrix},
            ring_mul_negacyclic_ntt,
        },
        test_vectors as tv,
    },
    field::falcon::Fp12289,
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// An IOP for proving aggregation of the Falcon algebraic check from l2-norm check terminal claim.
///
/// Let there be N=2^mu signatures, and ring degree n=2^nu. This IOP is intended to be used in the
/// context of a derandomized multi-signature aggregation context, as such there is no salt r included
/// in the message hash t. This means that every signer will have the same target message hash, however
/// they will all have sampled seperate private bases of the lattice (f, g), and thus will have
/// different public keys h = g/f.
///
/// The indexer variables are sigma \in [N] and k \in [n].
///
/// The falcon signature algebraic check is:
///
/// ```text
/// s0 + s1 * h = t
/// ```
///
/// Where t is the shared message hash, (s0, s1) is the signature, and h is the public key.
///
/// The l2 norm check will return sumcheck claims
///
/// ```text
/// rho0 \in K^mu,
/// rho1 \in K^nu
/// v0 = s0(rho0, rho1)
/// v1 = s1(rho0, rho1)
/// ```
///
/// The sumcheck statement below is degree 3 in the k variables, and degree 3 in the sigma variables,
/// degree 2 in the i variables.
///
/// ```text
/// w + tau * v1 = sum_{sigma,k} eq(rho0,sigma) * C_inv(rho1,k) * (tau + h_c[sigma,k]) * s1_c[sigma,k]
///              = sum_{sigma,k,i} eq(rho0,sigma) * C_inv(rho1,k) * (tau + h_c[sigma,k]) * C(k,i) * s1(sigma,i)
/// ```
///
/// where s1_c(sigma,k) = sum_i C(k,i) * s1(sigma,i), and w = t(rho1) - v0.
///
/// The prover provides an oracle for the s1 mle table. At the end of the IOP, the verifier queries the
/// s1 MLE table, and directly queries the t and C polynomials. Note there is only one t.
///
/// Round messages and terminal evaluation claims are stored in the proof. Fiat-Shamir challenge
/// points are recoverable from the transcript and are not stored in the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FalconAlgebraicCheckProof<K> {
    pub round_msgs: Vec<Vec<K>>,
    pub h_c_value: K,
    pub s_eval: K,
}

impl<K: Field> ProofBytes for FalconAlgebraicCheckProof<K> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        crate::core::proof_bytes::write_field_matrix(out, &self.round_msgs);
        crate::core::proof_bytes::write_field(out, self.h_c_value);
        crate::core::proof_bytes::write_field(out, self.s_eval);
    }
}

impl<K: Field + ProofEncodingField> Proof for FalconAlgebraicCheckProof<K> {
    crate::impl_proof_field_encoding!(K);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        Ok(Self {
            round_msgs: reader.read_field_matrix()?,
            h_c_value: reader.read_field()?,
            s_eval: reader.read_field()?,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        vec![
            sumcheck_round_msgs_breakdown::<K>("algebraic-check rounds", &self.round_msgs)
                .with_note("mixed-degree sumcheck over signature indices and ring vars"),
            field_elements_breakdown::<K>("terminal eval claims (h_c, s)", 2),
        ]
    }
}

impl<K: Field> FalconAlgebraicCheckProof<K> {
    pub fn proof_size_bytes(&self) -> usize {
        ProofBytes::proof_size_bytes(self)
    }
}

/// Terminal opening claims returned by prove/verify, including FS-derived points.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FalconAlgebraicCheckClaims<K> {
    pub s_point: Vec<K>,
    pub s_eval: K,
    pub h_c_point: Vec<K>,
    pub h_c_value: K,
}

fn algebraic_derived_points<K: Field>(
    mu: usize,
    nu: usize,
    r_k: &[K],
    r_sigma: &[K],
    r_i: &[K],
) -> (Vec<K>, Vec<K>) {
    let mut s_point = Vec::with_capacity(1 + mu + nu);
    s_point.push(K::ZERO);
    s_point.extend(r_sigma.iter().copied());
    s_point.extend(r_i.iter().copied());

    let mut h_c_point = r_k.to_vec();
    h_c_point.extend(r_sigma);
    (s_point, h_c_point)
}

impl<K: Field> FalconAlgebraicCheckProof<K> {
    /// Recieves l2-norm terminal claims v0 = s0(rho_0, rho_1) and s1(rho_0, rho_1). Proves
    /// the algebraic check for all falcon signatures. Reduces to evaluation claims on s1 and h_c.
    ///
    /// Inputs:
    /// - t           : message hash/target. Hash is the same for all signatures (since all signatures are
    ///                 claimed to be of the same message).
    /// - rho_0       : evaluation point prefix for the sigma variables of ~s0, ~s1 from the l2norm check IOP.
    /// - rho_1       : evaluation point suffix for the i variables of ~s0, ~s1 from the l2norm check IOP.
    /// - v0          : claimed evaluation of ~s0 at (rho_0, rho_1).
    /// - v1          : claimed evaluation of ~s1 at (rho_0, rho_1).
    /// - h_c:        : CRT domain representation of the MLE of h (falcon public key).
    /// - s_c         : CRT domain representation of the MLE of s1 (falcon secret key).
    /// - c_matrix    : MLE of the CRT matrix.
    /// - c_inv       : MLE of the inverse of the CRT matrix.
    /// - s1_original : MLE of the original s1 values from the witness.
    /// - transcript  : prover side transcript (already containing the l2norm proof)
    #[allow(clippy::too_many_arguments)]
    pub fn prove<F: Field>(
        t: &[F],
        rho_0: &[K],
        rho_1: &[K],
        v0: K,
        v1: K,
        h_c: &[K],
        s1_c: &[K],
        c_matrix: &[K],
        c_inv: &[K],
        s1_original: &[K],
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(Self, FalconAlgebraicCheckClaims<K>), Error>
    where
        K: ExtensionField<F>,
    {
        profile!("FalconAlgebraicCheckProof::prove");

        // dimensions
        let (nu, mu) = (rho_1.len(), rho_0.len());

        // sample challenge
        let tau = transcript.squeeze_field_elm();

        // claim = t(rho_1) - v0 + tau * v1
        let mut running_claim =
            inner_product(&tensor_expand(rho_1), &lift_unpacked_mle_coeffs(t)) - v0 + tau * v1;

        // eq(rho_0, ·)
        let mut eq_rho_0 = tensor_expand(rho_0);

        // partial evaluation of C_inv(rho_1, k)
        let mut c_inv_rho_1 = partial_eval_c_inv_rho1(rho_1, c_inv, 1 << nu);
        let (mut h_c, mut s1_c) = (h_c.to_vec(), s1_c.to_vec());

        // init empty challenge vectors
        let mut r_k = Vec::with_capacity(nu);
        let mut r_sigma = Vec::with_capacity(mu);
        let mut r_i = Vec::with_capacity(nu);
        let mut round_msgs = Vec::with_capacity(2 * nu + mu);

        // first nu rounds of the sumcheck (bind k variables)
        for _ in 0..nu {
            // compute round msg
            let g = k_variables_round_msg_deg_3(
                c_inv_rho_1.len(),
                1 << mu,
                &eq_rho_0,
                &c_inv_rho_1,
                &h_c,
                &s1_c,
                tau,
            );
            round_msgs.push(g.to_vec());
            transcript.absorb_field_vec(&round_msgs[round_msgs.len() - 1]);

            // sample challenge
            let r = transcript.squeeze_field_elm();

            // compute next round claim
            running_claim = check_round_msg_deg_generic(&g, running_claim, r, 3);
            r_k.push(r);

            // bind MLE variables
            fold_mle_low_to_high(&mut c_inv_rho_1, r);
            fold_mle_low_to_high(&mut h_c, r);
            fold_mle_low_to_high(&mut s1_c, r);
        }

        let c_inv_scalar = c_inv_rho_1[0];

        // next mu rounds of the sumcheck (bind sigma variables)
        for _ in 0..mu {
            // compute round msg
            let g = sigma_variables_round_msg_deg_3(
                eq_rho_0.len(),
                c_inv_scalar,
                &eq_rho_0,
                &h_c,
                &s1_c,
                tau,
            );
            round_msgs.push(g.to_vec());
            transcript.absorb_field_vec(&round_msgs[round_msgs.len() - 1]);

            // sample challenge
            let r = transcript.squeeze_field_elm();

            // compute next round claim
            running_claim = check_round_msg_deg_generic(&g, running_claim, r, 3);
            r_sigma.push(r);

            // bind MLE variables
            fold_mle_low_to_high(&mut eq_rho_0, r);
            fold_mle_low_to_high(&mut h_c, r);
            fold_mle_low_to_high(&mut s1_c, r);
        }

        // At this point, sigma and k variables have been bound. These MLEs
        // are now constants and do not need to be folded anymore.
        let h_c_value = h_c[0];
        let eq = eq_rho_0[0];
        let tau_plus_h = tau + h_c_value;
        debug_assert_eq!(
            running_claim,
            eq * c_inv_scalar * tau_plus_h * s1_c[0],
            "terminal claim mismatch"
        );

        // Up to this point, we have been folding the CRT domain h MLE table. However,
        // at this point, we need to fold the CRT matrix MLE and the s1 MLE in the i
        // variable. For this, we must build the partially evlualated MLEs of both
        // at the challenge points up to now.
        let (mut c_i, mut s1_i) =
            falcon_crt_rebuild_coeff_tables(c_matrix, s1_original, &r_k, &r_sigma);

        // final nu rounds of the sumcheck (bind j variables)
        for _ in 0..nu {
            let g = j_variables_round_msg_deg_2(&c_i, &s1_i, eq, c_inv_scalar, tau_plus_h);
            round_msgs.push(g.to_vec());
            transcript.absorb_field_vec(&round_msgs[round_msgs.len() - 1]);
            let r = transcript.squeeze_field_elm();
            running_claim = check_round_msg_deg_generic(&g, running_claim, r, 2);
            r_i.push(r);
            fold_mle_low_to_high(&mut c_i, r);
            fold_mle_low_to_high(&mut s1_i, r);
        }

        let s_eval = s1_i[0];
        assert_eq!(
            running_claim,
            eq * c_inv_scalar * tau_plus_h * c_i[0] * s_eval,
            "terminal claim mismatch"
        );

        // write terminal claims to the transcript
        transcript.absorb_field_elm(h_c_value);
        transcript.absorb_field_elm(s_eval);

        let (s_point, h_c_point) = algebraic_derived_points(mu, nu, &r_k, &r_sigma, &r_i);

        let proof = Self {
            round_msgs,
            h_c_value,
            s_eval,
        };
        let claims = FalconAlgebraicCheckClaims {
            s_point,
            s_eval,
            h_c_point,
            h_c_value,
        };
        Ok((proof, claims))
    }

    /// Verify the Falcon algebraic sumcheck (no PCS).
    /// Evaluation claims must be verified independently.
    #[allow(clippy::too_many_arguments)]
    pub fn verify<F: Field>(
        t: &[F],
        rho_0: &[K],
        rho_1: &[K],
        v0: K,
        v1: K,
        c_matrix: &[K],
        c_inv: &[K],
        proof: &Self,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<FalconAlgebraicCheckClaims<K>, Error>
    where
        K: ExtensionField<F>,
    {
        profile!("FalconAlgebraicCheckProof::verify");

        // dimensions
        let (nu, mu) = (rho_1.len(), rho_0.len());

        // sample challenge
        let tau = transcript.squeeze_field_elm();

        // compute initial claim
        let mut running_claim =
            inner_product(&tensor_expand(rho_1), &lift_unpacked_mle_coeffs(t)) - v0 + tau * v1;

        // init empty challenge vectors
        let mut r_k = Vec::with_capacity(nu);
        let mut r_sigma = Vec::with_capacity(mu);
        let mut r_i = Vec::with_capacity(nu);
        let mut round_idx = 0;

        // verify sumcheck rounds
        for _ in 0..nu {
            let g = &proof.round_msgs[round_idx];
            if g.len() != 4 {
                return Err("falcon algebraic check: malformed k-round message".into());
            }
            transcript.absorb_field_vec(g);
            let r = transcript.squeeze_field_elm();
            running_claim = check_round_msg_deg_generic(g, running_claim, r, 3);
            r_k.push(r);
            round_idx += 1;
        }
        for _ in 0..mu {
            let g = &proof.round_msgs[round_idx];
            if g.len() != 4 {
                return Err("falcon algebraic check: malformed sigma-round message".into());
            }
            transcript.absorb_field_vec(g);
            let r = transcript.squeeze_field_elm();
            running_claim = check_round_msg_deg_generic(g, running_claim, r, 3);
            r_sigma.push(r);
            round_idx += 1;
        }
        for _ in 0..nu {
            let g = &proof.round_msgs[round_idx];
            if g.len() != 3 {
                return Err("falcon algebraic check: malformed i-round message".into());
            }
            transcript.absorb_field_vec(g);
            let r = transcript.squeeze_field_elm();
            running_claim = check_round_msg_deg_generic(g, running_claim, r, 2);
            r_i.push(r);
            round_idx += 1;
        }

        // read terminal claims from the proof
        let h_c_value = proof.h_c_value;
        let s_eval = proof.s_eval;
        transcript.absorb_field_elm(h_c_value);
        transcript.absorb_field_elm(s_eval);

        let c_inv_rho_1 = partial_eval_c_inv_rho1(rho_1, c_inv, 1 << nu);
        let c_inv = inner_product(&tensor_expand(&r_k), &c_inv_rho_1);
        let eq = inner_product(&tensor_expand(&r_sigma), &tensor_expand(rho_0));
        let tau_plus_h = tau + h_c_value;

        let c_i = falcon_crt_rebuild_c_i(c_matrix, &r_k);
        let c_eval = inner_product(&tensor_expand(&r_i), &c_i);
        if running_claim != eq * c_inv * tau_plus_h * c_eval * s_eval {
            return Err("falcon algebraic check: final sumcheck claim mismatch".into());
        }

        let (s_point, h_c_point) = algebraic_derived_points(mu, nu, &r_k, &r_sigma, &r_i);

        Ok(FalconAlgebraicCheckClaims {
            s_point,
            s_eval,
            h_c_point,
            h_c_value,
        })
    }
}

/// Round message during the j-rounds of the sumcheck
#[inline(always)]
fn j_variables_round_msg_deg_2<F: Field>(
    c_i: &[F],
    s1_i: &[F],
    eq: F,
    c_inv: F,
    tau_plus_h: F,
) -> [F; 3] {
    let i_half = c_i.len() >> 1;
    let two = F::ONE + F::ONE;

    let (mut g_at_0, mut g_at_1, mut g_at_2) = (F::ZERO, F::ZERO, F::ZERO);

    for j in 0..i_half {
        let i_lo = j << 1;
        let i_hi = (j << 1) | 1;

        let c_lo = c_i[i_lo];
        let c_hi = c_i[i_hi];
        let d_c = c_hi - c_lo;

        let s_lo = s1_i[i_lo];
        let s_hi = s1_i[i_hi];
        let d_s = s_hi - s_lo;

        g_at_0 += eq * c_inv * tau_plus_h * c_lo * s_lo;
        g_at_1 += eq * c_inv * tau_plus_h * c_hi * s_hi;
        g_at_2 += eq * c_inv * tau_plus_h * (c_lo + two * d_c) * (s_lo + two * d_s);
    }

    [g_at_0, g_at_1, g_at_2]
}

/// Round message during the k-rounds of the sumcheck
#[inline(always)]
fn k_variables_round_msg_deg_3<F: Field>(
    k_len: usize,
    sigma_len: usize,
    eq_rho0: &[F],
    c_inv_cur: &[F],
    h_c: &[F],
    s1_c: &[F],
    tau: F,
) -> [F; 4] {
    let k_half = k_len >> 1;
    let two = F::ONE + F::ONE;
    let three = two + F::ONE;

    let eval_sigma = |sigma: usize| {
        let eq = eq_rho0[sigma];
        let (mut p0, mut p1, mut p2, mut p3) = (F::ZERO, F::ZERO, F::ZERO, F::ZERO);

        for j in 0..k_half {
            let k_lo = j << 1;
            let k_hi = (j << 1) | 1;
            let idx_lo = sigma * k_len + k_lo;
            let idx_hi = sigma * k_len + k_hi;

            let c_inv_lo = c_inv_cur[k_lo];
            let c_inv_hi = c_inv_cur[k_hi];
            let d_c_inv = c_inv_hi - c_inv_lo;

            let h_lo = h_c[idx_lo];
            let h_hi = h_c[idx_hi];
            let d_h = h_hi - h_lo;

            let th_0 = tau + h_lo;
            let th_1 = tau + h_hi;
            let th_2 = tau + h_lo + two * d_h;
            let th_3 = tau + h_lo + three * d_h;

            let s_lo = s1_c[idx_lo];
            let s_hi = s1_c[idx_hi];
            let d_s = s_hi - s_lo;

            p0 += eq * c_inv_lo * th_0 * s_lo;
            p1 += eq * c_inv_hi * th_1 * s_hi;
            p2 += eq * (c_inv_lo + two * d_c_inv) * th_2 * (s_lo + two * d_s);
            p3 += eq * (c_inv_lo + three * d_c_inv) * th_3 * (s_lo + three * d_s);
        }
        (p0, p1, p2, p3)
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

/// Round message during the sigma-rounds of the sumcheck
#[inline(always)]
fn sigma_variables_round_msg_deg_3<F: Field>(
    sigma_len: usize,
    c_inv_scalar: F,
    eq_rho0: &[F],
    h_c: &[F],
    s1_c: &[F],
    tau: F,
) -> [F; 4] {
    let sigma_half = sigma_len >> 1;
    let two = F::ONE + F::ONE;
    let three = two + F::ONE;

    let eval_pair = |j: usize| {
        let sigma_lo = j << 1;
        let sigma_hi = (j << 1) | 1;

        let eq_lo = eq_rho0[sigma_lo];
        let eq_hi = eq_rho0[sigma_hi];
        let d_eq = eq_hi - eq_lo;

        let h_lo = h_c[sigma_lo];
        let h_hi = h_c[sigma_hi];
        let d_h = h_hi - h_lo;

        let th_0 = tau + h_lo;
        let th_1 = tau + h_hi;
        let th_2 = tau + h_lo + two * d_h;
        let th_3 = tau + h_lo + three * d_h;

        let s_lo = s1_c[sigma_lo];
        let s_hi = s1_c[sigma_hi];
        let d_s = s_hi - s_lo;

        (
            c_inv_scalar * eq_lo * th_0 * s_lo,
            c_inv_scalar * eq_hi * th_1 * s_hi,
            c_inv_scalar * (eq_lo + two * d_eq) * th_2 * (s_lo + two * d_s),
            c_inv_scalar * (eq_lo + three * d_eq) * th_3 * (s_lo + three * d_s),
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

/// Rebuild `C(r_k, i)` from `C[k * n + i]` (k high, i low).
fn falcon_crt_rebuild_c_i<F: Field>(c_matrix: &[F], r_k: &[F]) -> Vec<F> {
    let mut c_i = c_matrix.to_vec();
    for &r in r_k.iter().rev() {
        fold_mle_high_to_low(&mut c_i, r);
    }
    c_i
}

/// After CRT-domain `k`/`sigma` sumcheck, rebuild length-`n` coefficient tables for `i` rounds.
///
/// `c_matrix` is `C[k * n + i]` (k high, i low); returned `c_i` is `C(r_k, i)`.
/// `s1_flat` is `s1[sigma * n + i]` (sigma high, i low); returned `s1_i` is `s1(r_sigma, i)`.
fn falcon_crt_rebuild_coeff_tables<F: Field>(
    c_matrix: &[F],
    s1_flat: &[F],
    r_k: &[F],
    r_sigma: &[F],
) -> (Vec<F>, Vec<F>) {
    let c_i = falcon_crt_rebuild_c_i(c_matrix, r_k);
    let mut s1_i = s1_flat.to_vec();
    for &r in r_sigma.iter().rev() {
        fold_mle_high_to_low(&mut s1_i, r);
    }
    (c_i, s1_i)
}

/// Partial evaluation `C_inv(rho1, k) = sum_ell eq(rho1, ell) * C_inv(ell, k)`.
fn partial_eval_c_inv_rho1<F: Field>(rho1: &[F], c_inv: &[F], n: usize) -> Vec<F> {
    let eq_rho1 = tensor_expand(rho1);
    let eval_k = |k: usize| {
        let mut acc = F::ZERO;
        for ell in 0..n {
            acc += eq_rho1[ell] * c_inv[ell * n + k];
        }
        acc
    };
    #[cfg(feature = "parallel")]
    {
        (0..n).into_par_iter().with_min_len(8).map(eval_k).collect()
    }
    #[cfg(not(feature = "parallel"))]
    {
        (0..n).map(eval_k).collect()
    }
}

/// Raw Falcon multisignature witness over F_p before extension-field lifting.
pub struct FalconAlgebraicCheckWitness {
    pub ring_degree: usize,
    pub num_signers: usize,
    pub t: Vec<Fp12289>,
    pub h: Vec<Vec<Fp12289>>,
    pub s0: Vec<Vec<Fp12289>>,
    pub s1: Vec<Vec<Fp12289>>,
    pub s1_c: Vec<Vec<Fp12289>>,
    pub c: Vec<Fp12289>,
    pub c_inv: Vec<Fp12289>,
    pub h_c: Vec<Vec<Fp12289>>,
}

fn coeffs_from_row(row: &[u16]) -> Vec<Fp12289> {
    row.iter().map(|&c| Fp12289(c)).collect()
}

/// Load the first num_signatures entries from committed Falcon test vectors.
pub fn load_from_test_vectors(num_signatures: usize) -> FalconAlgebraicCheckWitness {
    assert!(
        num_signatures.is_power_of_two(),
        "num_signatures must be a power of two, got {num_signatures}"
    );

    let n = FALCON_RING_DEGREE;
    let t = coeffs_from_row(tv::t());
    let h: Vec<Vec<Fp12289>> = (0..num_signatures)
        .map(|sigma| coeffs_from_row(tv::h_row(sigma % MAX_NUM_SIGNATURES)))
        .collect();
    let s0: Vec<Vec<Fp12289>> = (0..num_signatures)
        .map(|sigma| coeffs_from_row(tv::s0_row(sigma % MAX_NUM_SIGNATURES)))
        .collect();
    let s1: Vec<Vec<Fp12289>> = (0..num_signatures)
        .map(|sigma| coeffs_from_row(tv::s1_row(sigma % MAX_NUM_SIGNATURES)))
        .collect();

    for sigma in 0..num_signatures {
        let h_times_s1 =
            ring_mul_negacyclic_ntt(&h[sigma], &s1[sigma], FALCON_OMEGA_2N, FALCON_OMEGA_N);
        for j in 0..n {
            debug_assert_eq!(
                s0[sigma][j] + h_times_s1[j],
                t[j],
                "Falcon check s0 + s1*h = t failed at sigma={sigma}, coeff={j}"
            );
        }
    }

    let s1_c: Vec<Vec<Fp12289>> = s1
        .iter()
        .map(|s1_sigma| forward_crt(s1_sigma, FALCON_OMEGA_2N, FALCON_OMEGA_N))
        .collect();
    let c = crt_matrix(n, FALCON_OMEGA_2N);
    let c_inv = inverse_crt_matrix(n, FALCON_OMEGA_2N);
    let h_c: Vec<Vec<Fp12289>> = h
        .iter()
        .map(|hi| forward_crt(hi, FALCON_OMEGA_2N, FALCON_OMEGA_N))
        .collect();

    FalconAlgebraicCheckWitness {
        ring_degree: n,
        num_signers: num_signatures,
        t,
        h,
        s0,
        s1,
        s1_c,
        c,
        c_inv,
        h_c,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            transcript::ProofTranscript,
            utils::{inner_product, tensor_expand},
        },
        field::{FalconOddPrimeTower16, falcon::Fp12289, field::Field},
        pcs::ring_switching::lift_unpacked_mle_coeffs,
    };
    use rand::{SeedableRng, rngs::StdRng};

    const TEST_NUM_SIGNATURES: usize = 128;

    type F = Fp12289;
    type K = FalconOddPrimeTower16;

    #[test]
    fn test_falcon_algebraic_check_iop() {
        let mut rng = StdRng::seed_from_u64(2u64);

        // retrieve falcon signature test vectors
        let witness = load_from_test_vectors(TEST_NUM_SIGNATURES);

        // dimensions
        let n = witness.ring_degree;
        let mu = witness.num_signers.ilog2() as usize;
        let nu = n.ilog2() as usize;

        // witness data

        // message hash/target
        let t = witness.t;

        // signature coefficeints
        let s0 = lift_unpacked_mle_coeffs(&witness.s0.into_iter().flatten().collect::<Vec<F>>());
        let s1 = lift_unpacked_mle_coeffs(&witness.s1.into_iter().flatten().collect::<Vec<F>>());

        // crt domain coeffis
        let s1_c =
            lift_unpacked_mle_coeffs(&witness.s1_c.into_iter().flatten().collect::<Vec<F>>());
        let h_c = lift_unpacked_mle_coeffs(&witness.h_c.into_iter().flatten().collect::<Vec<F>>());

        // crt matrix and inverse
        let c = lift_unpacked_mle_coeffs(&witness.c);
        let c_inv = lift_unpacked_mle_coeffs(&witness.c_inv);

        // generate random eval points for the sumcheck (interpreted as being challegness fromthe)
        let rho_0 = (0..mu).map(|_| K::random(&mut rng)).collect::<Vec<_>>();
        let rho_1 = (0..nu).map(|_| K::random(&mut rng)).collect::<Vec<_>>();

        // evaluate s_0(rho_0, rho_1) and s_1(rho_0, rho_1)
        let mut rho_1_rho_0 = rho_1.clone();
        rho_1_rho_0.extend_from_slice(&rho_0);
        let eq_rho_1_rho_0 = tensor_expand(&rho_1_rho_0);
        let v0 = inner_product(&eq_rho_1_rho_0, &s0);
        let v1 = inner_product(&eq_rho_1_rho_0, &s1);

        // prove
        let mut prover_transcript = ProofTranscript::new();
        let (prover_proof, prover_reduction) = FalconAlgebraicCheckProof::prove(
            &t,
            &rho_0,
            &rho_1,
            v0,
            v1,
            &h_c,
            &s1_c,
            &c,
            &c_inv,
            &s1,
            &mut prover_transcript,
        )
        .unwrap();

        // verify
        let mut verifier_transcript = ProofTranscript::new();
        let verifier_reduction = FalconAlgebraicCheckProof::verify(
            &t,
            &rho_0,
            &rho_1,
            v0,
            v1,
            &c,
            &c_inv,
            &prover_proof,
            &mut verifier_transcript,
        )
        .unwrap();

        // check the provers claims are equal to the verified reduction (pcs not invoked internal to prove() or verify())
        assert_eq!(prover_reduction, verifier_reduction);
        assert_eq!(
            inner_product(&tensor_expand(&prover_reduction.h_c_point), &h_c),
            prover_reduction.h_c_value
        );

        let mut s1_point = prover_reduction.s_point[1 + mu..].to_vec();
        s1_point.extend_from_slice(&prover_reduction.s_point[1..1 + mu]);
        assert_eq!(
            inner_product(&tensor_expand(&s1_point), &s1),
            prover_reduction.s_eval
        );
    }

    #[test]
    fn test_falcon_terminal_claim_check_algebra_new() {
        let mut rng = StdRng::seed_from_u64(0u64);
        let witness = load_from_test_vectors(TEST_NUM_SIGNATURES);
        let n = witness.ring_degree;
        let nu = n.ilog2();
        let mu = witness.num_signers.ilog2();

        let t = witness.t;
        let s0 = lift_unpacked_mle_coeffs(&witness.s0.into_iter().flatten().collect::<Vec<F>>());
        let s1_lift =
            lift_unpacked_mle_coeffs(&witness.s1.into_iter().flatten().collect::<Vec<F>>());
        let s1_c =
            lift_unpacked_mle_coeffs(&witness.s1_c.into_iter().flatten().collect::<Vec<F>>());
        let h_c = lift_unpacked_mle_coeffs(&witness.h_c.into_iter().flatten().collect::<Vec<F>>());
        let c_inv = lift_unpacked_mle_coeffs(&witness.c_inv);

        let rho0 = (0..mu).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let rho1 = (0..nu).map(|_| K::random(&mut rng)).collect::<Vec<K>>();

        let mut eval_point = rho1.clone();
        eval_point.extend(rho0.clone());
        let eq_eval_point = tensor_expand(&eval_point);

        let v0 = inner_product(&eq_eval_point, &s0);
        let v1 = inner_product(&eq_eval_point, &s1_lift);
        let w = inner_product(&tensor_expand(&rho1), &lift_unpacked_mle_coeffs(&t)) - v0;

        let eq_rho0 = tensor_expand(&rho0);
        let c_inv_rho1 = partial_eval_c_inv_rho1(&rho1, &c_inv, n);
        let tau = K::random(&mut rng);

        let mut claim = K::ZERO;
        for sigma in 0..(1 << mu) {
            for k in 0..(1 << nu) {
                claim += eq_rho0[sigma]
                    * c_inv_rho1[k]
                    * (tau + h_c[sigma * n + k])
                    * s1_c[sigma * n + k];
            }
        }
        assert_eq!(claim, w + tau * v1);
    }
}
