#[cfg(feature = "parallel")]
use crate::core::utils::PAR_THRESHOLD;
use crate::{
    core::{
        proof::{
            Proof, ProofEncodingField, ProofSizeComponent, field_elements_breakdown,
            sumcheck_round_msgs_breakdown,
        },
        proof_bytes::{ProofBytes, ProofReader},
        transcript::ProofTranscript,
        utils::{Error, batch_invert, eq_r_eval, fold_mle_low_to_high, tensor_expand},
    },
    falcon::constants::{FALCON_Q, LOGUP_LOG_TABLE_LEN, LOGUP_ROUND_MSG_LEN, LOGUP_TABLE_LEN},
    field::{
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    profile,
    sumcheck::sumcheck::{check_round_msg_cubic, deg3_inv6},
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

// NOTE: currently the h_t and h_s commitments are not made.
// TODO: these should be eliminated by using the LogUp-GKR optimization.

/// LogUp sumcheck proof: round messages and terminal evaluation claims.
/// Fiat-Shamir challenge points are recoverable from the transcript and are
/// not stored in the proof.
#[derive(Clone, Debug)]
pub struct FalconLogUpProof<K: Field> {
    pub round_msgs: Vec<Vec<K>>,
    pub v0_eval: K,
    pub v1_eval: K,
    pub a0_eval: K,
    pub a1_eval: K,
    pub a2_eval: K,
    pub h_s_eval: K,
    pub m_eval: K,
    pub h_t_eval: K,
    pub t_fp_eval: K,
}

impl<K: Field> ProofBytes for FalconLogUpProof<K> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        crate::core::proof_bytes::write_field_matrix(out, &self.round_msgs);
        crate::core::proof_bytes::write_field(out, self.v0_eval);
        crate::core::proof_bytes::write_field(out, self.v1_eval);
        crate::core::proof_bytes::write_field(out, self.a0_eval);
        crate::core::proof_bytes::write_field(out, self.a1_eval);
        crate::core::proof_bytes::write_field(out, self.a2_eval);
        crate::core::proof_bytes::write_field(out, self.h_s_eval);
        crate::core::proof_bytes::write_field(out, self.m_eval);
        crate::core::proof_bytes::write_field(out, self.h_t_eval);
        crate::core::proof_bytes::write_field(out, self.t_fp_eval);
    }
}

impl<K: Field + ProofEncodingField> Proof for FalconLogUpProof<K> {
    crate::impl_proof_field_encoding!(K);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        Ok(Self {
            round_msgs: reader.read_field_matrix()?,
            v0_eval: reader.read_field()?,
            v1_eval: reader.read_field()?,
            a0_eval: reader.read_field()?,
            a1_eval: reader.read_field()?,
            a2_eval: reader.read_field()?,
            h_s_eval: reader.read_field()?,
            m_eval: reader.read_field()?,
            h_t_eval: reader.read_field()?,
            t_fp_eval: reader.read_field()?,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        vec![
            sumcheck_round_msgs_breakdown::<K>("LogUp rounds", &self.round_msgs)
                .with_note("cubic (degree-3) univariates in the LogUp sumcheck"),
            field_elements_breakdown::<K>(
                "terminal eval claims (v0,v1,a0,a1,a2,h_s,m,h_t,t_fp)",
                8,
            ),
        ]
    }
}

impl<K: Field> FalconLogUpProof<K> {
    pub fn proof_size_bytes(&self) -> usize {
        ProofBytes::proof_size_bytes(self)
    }
}

/// helper for the prover, not to be confused w/ the proof object
#[derive(Clone, Debug)]
pub struct FalconLogUpClaims<K: Field> {
    pub s_point: Vec<K>,
    pub v0_eval: K,
    pub v1_eval: K,
    pub witness_point: Vec<K>,
    pub a0_eval: K,
    pub a1_eval: K,
    pub a2_eval: K,
    pub h_s_eval: K,
    pub table_point: Vec<K>,
    pub m_eval: K,
    pub h_t_eval: K,
    pub t_fp_eval: K,
}

fn logup_derived_points<K: Field>(
    log_witness: usize,
    ring_degree: usize,
    r: &[K],
) -> (Vec<K>, Vec<K>, Vec<K>) {
    let nu = ring_degree.ilog2() as usize;
    let log_table = LOGUP_LOG_TABLE_LEN;
    let r_s = &r[..log_witness];
    let mut s_point = Vec::with_capacity(log_witness - 1);
    s_point.extend_from_slice(&r_s[..nu]);
    s_point.extend_from_slice(&r_s[nu + 1..]);
    (
        s_point,
        r_s.to_vec(),
        r[..log_table].to_vec(),
    )
}

/// LogUp sumcheck for limb decomposition of virtual `s = s0 ‖ s1`.
impl<K: Field> FalconLogUpProof<K> {
    pub fn prove<F>(
        s0: &[F],
        s1: &[F],
        ring_degree: usize,
        a0: &[F],
        a1: &[F],
        a2: &[F],
        m: &[F],
        t0: &[F],
        t1: &[F],
        t2: &[F],
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(Self, FalconLogUpClaims<K>), Error>
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("FalconLogUpProof::prove");

        // dimensions and precomputed constants
        let witness_len = 2 * s0.len();
        let log_witness = witness_len.ilog2() as usize;
        let nu = ring_degree.ilog2() as usize;
        let log_table = LOGUP_LOG_TABLE_LEN;
        let num_sc_rounds = log_witness.max(log_table);
        let inv6 = deg3_inv6::<K>();

        // sample fingerprint challenge alpha
        let alpha = transcript.squeeze_field_elm();
        let (alpha2, alpha3) = (alpha * alpha, alpha * alpha * alpha);

        // sample logup challenge gamma
        let gamma = transcript.squeeze_field_elm();

        // Build φ_t = γ + row + α·t0 + α²·t1 + α³·t2 over padded table indices.
        let phi_t: Vec<K> = (0..LOGUP_TABLE_LEN)
            .map(|x| {
                let row = if x < FALCON_Q as usize { x } else { 0 };
                gamma
                    + K::lift(F::from_canonical_u64(row as u64))
                    + alpha.scale_subfield(t0[row])
                    + alpha2.scale_subfield(t1[row])
                    + alpha3.scale_subfield(t2[row])
            })
            .collect();

        // batch invert elements in phi_t
        let inv_phi_t = batch_invert(&phi_t);

        // compute h_t, phi_s, h_s
        let (h_t, phi_s, h_s) = {
            // h_t = inv_phi_t * m (too small to see multi-threading benefit)
            let h_t: Vec<K> = inv_phi_t
                .iter()
                .zip(m.iter())
                .map(|(inv, &mx)| inv.scale_subfield(mx))
                .collect();

            // compute phi_s and h_s (witness side), indexing s0‖s1 virtually
            #[cfg(feature = "parallel")]
            let (phi_s, h_s): (Vec<K>, Vec<K>) = {
                let phi_s = (0..witness_len)
                    .into_par_iter()
                    .with_min_len(PAR_THRESHOLD / 4)
                    .map(|i| phi_t[s_at(s0, s1, ring_degree, i).to_u64() as usize])
                    .collect();
                let h_s = (0..witness_len)
                    .into_par_iter()
                    .with_min_len(PAR_THRESHOLD / 4)
                    .map(|i| inv_phi_t[s_at(s0, s1, ring_degree, i).to_u64() as usize])
                    .collect();
                (phi_s, h_s)
            };
            #[cfg(not(feature = "parallel"))]
            let (phi_s, h_s): (Vec<K>, Vec<K>) = {
                let phi_s = (0..witness_len)
                    .map(|i| phi_t[s_at(s0, s1, ring_degree, i).to_u64() as usize])
                    .collect();
                let h_s = (0..witness_len)
                    .map(|i| inv_phi_t[s_at(s0, s1, ring_degree, i).to_u64() as usize])
                    .collect();
                (phi_s, h_s)
            };
            (h_t, phi_s, h_s)
        };

        // sample challenge for the eq
        let zeta_t = transcript.squeeze_field_vector(log_table);
        let zeta_s = transcript.squeeze_field_vector(log_witness);

        // sample batching scalars
        let lambda_t = transcript.squeeze_field_elm();
        let lambda_s = transcript.squeeze_field_elm();

        // table side claim: Σ h + λ_t · eq · (h·φ − m)
        // witness side claim: Σ −h + λ_s · eq · (h·φ − 1)
        // Honest LogUp ⇒ claim_t + claim_s = 0 (matches verifier's starting claim).
        let mut fold_m: Vec<K> = m.iter().map(|&x| K::lift(x)).collect();
        let mut fold_eq_t = tensor_expand(&zeta_t);
        let mut fold_eq_s = tensor_expand(&zeta_s);
        let mut claim_t = side_total(&h_t, &phi_t, &fold_eq_t, lambda_t, K::ONE, Some(&fold_m));
        let mut claim_s = side_total(&h_s, &phi_s, &fold_eq_s, lambda_s, -K::ONE, None);

        // take mutable ownership for sumcheck variable binding
        let mut fold_h_t = h_t;
        let mut fold_phi_t = phi_t;
        let mut fold_h_s = h_s;
        let mut fold_phi_s = phi_s;

        let mut r = Vec::with_capacity(num_sc_rounds);
        let mut round_msgs = Vec::with_capacity(num_sc_rounds);

        // sumcheck rounds
        for round in 0..num_sc_rounds {
            let (g_t, g_s, g) = logup_round_msg(
                &fold_h_t,
                &fold_phi_t,
                &fold_m,
                &fold_eq_t,
                &fold_h_s,
                &fold_phi_s,
                &fold_eq_s,
                round < log_table,
                round < log_witness,
                lambda_t,
                lambda_s,
                claim_t,
                claim_s,
            );
            debug_assert_eq!(g[0] + g[1], claim_t + claim_s);

            round_msgs.push(g.to_vec());
            transcript.absorb_field_vec(&round_msgs[round]);

            // sample challenge
            let r_j = transcript.squeeze_field_elm();

            // compute next round claim
            claim_t = check_round_msg_cubic(&g_t, claim_t, r_j, inv6);
            claim_s = check_round_msg_cubic(&g_s, claim_s, r_j, inv6);

            r.push(r_j);

            // bind table-side variables if still active
            if round < log_table {
                fold_mle_low_to_high(&mut fold_h_t, r_j);
                fold_mle_low_to_high(&mut fold_phi_t, r_j);
                fold_mle_low_to_high(&mut fold_m, r_j);
                fold_mle_low_to_high(&mut fold_eq_t, r_j);
            }

            // bind witness-side variables if still active
            if round < log_witness {
                fold_mle_low_to_high(&mut fold_h_s, r_j);
                fold_mle_low_to_high(&mut fold_phi_s, r_j);
                fold_mle_low_to_high(&mut fold_eq_s, r_j);
            }
        }

        // Terminal claims:

        // v0, v1 are evaluations of s0, s1
        // a0_eval, a1_eval, a2_eval are evaluations of a0, a1, a2
        debug_assert_eq!(1 << nu, ring_degree);
        let r_s = &r[..log_witness];
        let (r_si, _, _) = logup_derived_points(log_witness, ring_degree, &r);

        let [v0_eval, v1_eval] = eval_subfield_mles::<F, K, 2>([s0, s1], &r_si);
        let [a0_eval, a1_eval, a2_eval] = eval_subfield_mles::<F, K, 3>([a0, a1, a2], r_s);

        // collect mles w/ variables fully bound
        let h_s_eval = fold_h_s[0];
        let h_t_eval = fold_h_t[0];
        let m_eval = fold_m[0];

        // Public table fingerprint at the table point: φ_t = γ + t_fp, and
        // fold_phi_t is already fully bound to the table-side challenges.
        let t_fp_eval = fold_phi_t[0] - gamma;

        // write terminal claims to the transcript
        transcript.absorb_field_elm(v0_eval);
        transcript.absorb_field_elm(v1_eval);
        transcript.absorb_field_elm(a0_eval);
        transcript.absorb_field_elm(a1_eval);
        transcript.absorb_field_elm(a2_eval);
        transcript.absorb_field_elm(h_s_eval);
        transcript.absorb_field_elm(m_eval);
        transcript.absorb_field_elm(h_t_eval);
        transcript.absorb_field_elm(t_fp_eval);

        let (s_point, witness_point, table_point) =
            logup_derived_points(log_witness, ring_degree, &r);

        let proof = Self {
            round_msgs,
            v0_eval,
            v1_eval,
            a0_eval,
            a1_eval,
            a2_eval,
            h_s_eval,
            m_eval,
            h_t_eval,
            t_fp_eval,
        };
        let claims = FalconLogUpClaims {
            s_point,
            v0_eval,
            v1_eval,
            witness_point,
            a0_eval,
            a1_eval,
            a2_eval,
            h_s_eval,
            table_point,
            m_eval,
            h_t_eval,
            t_fp_eval,
        };
        Ok((proof, claims))
    }

    /// Verify the LogUp sumcheck and return opening claims.
    /// Does not invoke the PCS
    pub fn verify(
        log_witness: usize,
        ring_degree: usize,
        proof: &Self,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<FalconLogUpClaims<K>, Error>
    where
        K: Field,
    {
        profile!("FalconLogUpProof::verify");

        let nu = ring_degree.ilog2() as usize;
        let log_table = LOGUP_LOG_TABLE_LEN;
        let num_sc_rounds = log_witness.max(log_table);
        let inv6 = deg3_inv6::<K>();

        // sample fingerprint challenge alpha
        let alpha = transcript.squeeze_field_elm();
        let (alpha2, alpha3) = (alpha * alpha, alpha * alpha * alpha);

        // sample logup challenge gamma
        let gamma = transcript.squeeze_field_elm();

        // sample challenges for the eq
        let zeta_t = transcript.squeeze_field_vector(log_table);
        let zeta_s = transcript.squeeze_field_vector(log_witness);

        // sample batching scalars
        let lambda_t = transcript.squeeze_field_elm();
        let lambda_s = transcript.squeeze_field_elm();

        // init running claim and challenge vector
        let mut claim = K::ZERO;
        let mut r = Vec::with_capacity(num_sc_rounds);

        // sumcheck rounds
        for round in 0..num_sc_rounds {
            let g_vec = &proof.round_msgs[round];
            if g_vec.len() != LOGUP_ROUND_MSG_LEN {
                return Err("falcon LogUp: malformed round message".into());
            }
            let g: [K; LOGUP_ROUND_MSG_LEN] = std::array::from_fn(|i| g_vec[i]);
            transcript.absorb_field_vec(g_vec);
            let r_j = transcript.squeeze_field_elm();
            claim = check_round_msg_cubic(&g, claim, r_j, inv6);
            r.push(r_j);
        }

        // read claimed openings (no polynomial evaluation)
        let v0_eval = proof.v0_eval;
        let v1_eval = proof.v1_eval;
        let a0_eval = proof.a0_eval;
        let a1_eval = proof.a1_eval;
        let a2_eval = proof.a2_eval;
        let h_s_eval = proof.h_s_eval;
        let m_eval = proof.m_eval;
        let h_t_eval = proof.h_t_eval;
        let t_fp_eval = proof.t_fp_eval;

        // Rebuild virtual s opening: layout i ‖ x ‖ σ with x at bit ν.
        let r_x = r[nu];
        let s_eval = (K::ONE - r_x) * v0_eval + r_x * v1_eval;
        let s_fp_eval = s_eval + alpha * a0_eval + alpha2 * a1_eval + alpha3 * a2_eval;

        let r_t = &r[..log_table];
        let r_s = &r[..log_witness];
        let eq_t = eq_r_eval(&zeta_t, r_t);
        let eq_s = eq_r_eval(&zeta_s, r_s);

        let q_t = h_t_eval + lambda_t * eq_t * (h_t_eval * (gamma + t_fp_eval) - m_eval);
        let q_s = -h_s_eval + lambda_s * eq_s * (h_s_eval * (gamma + s_fp_eval) - K::ONE);

        // Evaluate each exhausted side's χ₀ kernel over the later challenges.
        let ext_t = r[log_table..]
            .iter()
            .fold(K::ONE, |acc, ri| acc * (K::ONE - *ri));
        let ext_s = r[log_witness..]
            .iter()
            .fold(K::ONE, |acc, ri| acc * (K::ONE - *ri));

        assert_eq!(
            ext_t * q_t + ext_s * q_s,
            claim,
            "terminal claims inconsistent w/ sumcheck claims"
        );

        transcript.absorb_field_elm(v0_eval);
        transcript.absorb_field_elm(v1_eval);
        transcript.absorb_field_elm(a0_eval);
        transcript.absorb_field_elm(a1_eval);
        transcript.absorb_field_elm(a2_eval);
        transcript.absorb_field_elm(h_s_eval);
        transcript.absorb_field_elm(m_eval);
        transcript.absorb_field_elm(h_t_eval);
        transcript.absorb_field_elm(t_fp_eval);

        let (s_point, witness_point, table_point) =
            logup_derived_points(log_witness, ring_degree, &r);

        Ok(FalconLogUpClaims {
            s_point,
            v0_eval,
            v1_eval,
            witness_point,
            a0_eval,
            a1_eval,
            a2_eval,
            h_s_eval,
            table_point,
            m_eval,
            h_t_eval,
            t_fp_eval,
        })
    }
}

/// Build limb reads `(a0, a1, a2)` and multiplicity table `m` from `s0`, `s1`.
pub fn build_logup_reads<F: OddPrimeTowerSubfield>(
    s0: &[F],
    s1: &[F],
    ring_degree: usize,
    t0: &[F],
    t1: &[F],
    t2: &[F],
) -> Result<(Vec<F>, Vec<F>, Vec<F>, Vec<F>), Error> {
    let n = ring_degree;
    let n_sig = s0.len() / n;
    let mut a0 = Vec::with_capacity(2 * s0.len());
    let mut a1 = Vec::with_capacity(2 * s0.len());
    let mut a2 = Vec::with_capacity(2 * s0.len());
    let mut m = vec![F::ZERO; LOGUP_TABLE_LEN];

    let mut push_coeff = |coeff: F| {
        let row = coeff.to_u64() as usize;
        a0.push(t0[row]);
        a1.push(t1[row]);
        a2.push(t2[row]);
        m[row] += F::ONE;
    };

    for sigma in 0..n_sig {
        let lo = sigma * n;
        let hi = lo + n;
        for &c in &s0[lo..hi] {
            push_coeff(c);
        }
        for &c in &s1[lo..hi] {
            push_coeff(c);
        }
    }

    Ok((a0, a1, a2, m))
}

/// Helper to index virtual witness `s0(σ) ‖ s1(σ)` along the ring-degree axis.
#[inline(always)]
pub(crate) fn s_at<F: Field>(s0: &[F], s1: &[F], ring_degree: usize, idx: usize) -> F {
    let n = ring_degree;
    let per = 2 * n;
    let sigma = idx / per;
    let j = idx % per;
    if j < n {
        s0[sigma * n + j]
    } else {
        s1[sigma * n + (j - n)]
    }
}

/// Computes one batched LogUp sumcheck round message.
///
/// Table side: `h + λ_t · eq · (h·φ − m)`.
/// Witness side: `−h + λ_s · eq · (h·φ − 1)`.
/// An exhausted side contributes the zero-extended `claim · (1 − u)`.
fn logup_round_msg<K: Field>(
    fold_h_t: &[K],
    fold_phi_t: &[K],
    fold_m: &[K],
    fold_eq_t: &[K],
    fold_h_s: &[K],
    fold_phi_s: &[K],
    fold_eq_s: &[K],
    table_active: bool,
    witness_active: bool,
    lambda_t: K,
    lambda_s: K,
    claim_t: K,
    claim_s: K,
) -> (
    [K; LOGUP_ROUND_MSG_LEN],
    [K; LOGUP_ROUND_MSG_LEN],
    [K; LOGUP_ROUND_MSG_LEN],
) {
    let g_t = if table_active {
        profile!("logup_kernel_table");
        side_round_msg(
            fold_h_t,
            fold_phi_t,
            fold_eq_t,
            lambda_t,
            K::ONE,
            Some(fold_m),
        )
    } else {
        zero_extend_round_claim(claim_t)
    };

    let g_s = if witness_active {
        profile!("logup_kernel_witness");
        side_round_msg(fold_h_s, fold_phi_s, fold_eq_s, lambda_s, -K::ONE, None)
    } else {
        zero_extend_round_claim(claim_s)
    };

    let g = std::array::from_fn(|u| g_t[u] + g_s[u]);
    (g_t, g_s, g)
}

/// Zero-extension round polynomial `claim · (1 − u)` at `u ∈ {0,1,2,3}`.
#[inline(always)]
fn zero_extend_round_claim<K: Field>(claim: K) -> [K; LOGUP_ROUND_MSG_LEN] {
    [claim, K::ZERO, -claim, -(claim + claim)]
}

/// Full-domain sum of one LogUp side: `Σ h_sign·h + λ·eq·(h·φ − shift)`.
fn side_total<K: Field>(h: &[K], phi: &[K], eq: &[K], lambda: K, h_sign: K, m: Option<&[K]>) -> K {
    debug_assert_eq!(h.len(), phi.len());
    debug_assert_eq!(h.len(), eq.len());
    let mut acc = K::ZERO;
    for i in 0..h.len() {
        let shift = m.map(|m| m[i]).unwrap_or(K::ONE);
        acc += h_sign * h[i] + lambda * eq[i] * (h[i] * phi[i] - shift);
    }
    acc
}

/// Direct degree-3 round message for one LogUp side.
///
/// For each boolean pair `(lo, hi)`, interpolates `h`, `φ`, `eq`, and the
/// constraint shift (`m` on the table side, `1` on the witness side) in the
/// round variable `u`, then accumulates
/// `h_sign · h(u) + λ · eq(u) · (h(u)·φ(u) − shift(u))` at `u ∈ {0,1,2,3}`.
fn side_round_msg<K: Field>(
    h: &[K],
    phi: &[K],
    eq: &[K],
    lambda: K,
    h_sign: K,
    m: Option<&[K]>,
) -> [K; LOGUP_ROUND_MSG_LEN] {
    debug_assert_eq!(h.len(), phi.len());
    debug_assert_eq!(h.len(), eq.len());
    debug_assert!(h.len() >= 2 && h.len().is_power_of_two());
    if let Some(m) = m {
        debug_assert_eq!(h.len(), m.len());
    }

    #[cfg(feature = "parallel")]
    let half = h.len() >> 1;

    let run = |h: &[K], phi: &[K], eq: &[K], m: Option<&[K]>| -> [K; LOGUP_ROUND_MSG_LEN] {
        let half = h.len() >> 1;
        let mut g = [K::ZERO; LOGUP_ROUND_MSG_LEN];
        for j in 0..half {
            let (lo, hi) = (j << 1, (j << 1) | 1);
            let (h0, h1) = (h[lo], h[hi]);
            let (phi0, phi1) = (phi[lo], phi[hi]);
            let (eq0, eq1) = (eq[lo], eq[hi]);
            let delta_h = h1 - h0;
            let delta_phi = phi1 - phi0;
            let delta_eq = eq1 - eq0;

            let (shift0, delta_shift) = match m {
                Some(m) => {
                    let (m0, m1) = (m[lo], m[hi]);
                    (m0, m1 - m0)
                }
                None => (K::ONE, K::ZERO),
            };

            let mut h_u = h0;
            let mut phi_u = phi0;
            let mut eq_u = eq0;
            let mut shift_u = shift0;
            for slot in g.iter_mut() {
                *slot += h_sign * h_u + lambda * eq_u * (h_u * phi_u - shift_u);
                h_u += delta_h;
                phi_u += delta_phi;
                eq_u += delta_eq;
                shift_u += delta_shift;
            }
        }
        g
    };

    #[cfg(feature = "parallel")]
    {
        if half >= PAR_THRESHOLD {
            let chunk = (1 << 16).min(half);
            let combine = |x: [K; LOGUP_ROUND_MSG_LEN], y: [K; LOGUP_ROUND_MSG_LEN]| {
                std::array::from_fn(|i| x[i] + y[i])
            };
            return match m {
                Some(m) => h
                    .par_chunks(2 * chunk)
                    .zip(phi.par_chunks(2 * chunk))
                    .zip(eq.par_chunks(2 * chunk))
                    .zip(m.par_chunks(2 * chunk))
                    .map(|(((h, p), e), mm)| run(h, p, e, Some(mm)))
                    .reduce(|| [K::ZERO; LOGUP_ROUND_MSG_LEN], combine),
                None => h
                    .par_chunks(2 * chunk)
                    .zip(phi.par_chunks(2 * chunk))
                    .zip(eq.par_chunks(2 * chunk))
                    .map(|((h, p), e)| run(h, p, e, None))
                    .reduce(|| [K::ZERO; LOGUP_ROUND_MSG_LEN], combine),
            };
        }
    }

    run(h, phi, eq, m)
}

/// Evaluate `M` base-field MLEs at the same extension-field point.
///
/// Uses the same low-to-high split (`eq_lo` / `eq_hi`) and subfield accumulator
/// arithmetic as the previous inlined terminal openings.
fn eval_subfield_mles<F, K, const M: usize>(mles: [&[F]; M], point: &[K]) -> [K; M]
where
    F: OddPrimeTowerSubfield,
    K: OddPrimeTowerExtension<F>,
{
    let k = point.len() / 2;
    let eq_lo = tensor_expand(&point[..k]);
    let eq_hi = tensor_expand(&point[k..]);
    let block = eq_lo.len();

    let eval_block = |a: usize| -> [K; M] {
        let base = a * block;
        let mut accs: [K::Acc; M] = std::array::from_fn(|_| K::zero_acc());
        for b in 0..block {
            let e = &eq_lo[b];
            for m in 0..M {
                K::scale_subfield_acc(e, mles[m][base + b], &mut accs[m]);
            }
        }
        let eh = eq_hi[a];
        std::array::from_fn(|m| eh * K::reduce_acc(&accs[m]))
    };

    let combine = |x: [K; M], y: [K; M]| std::array::from_fn(|i| x[i] + y[i]);

    #[cfg(feature = "parallel")]
    let out = (0..eq_hi.len())
        .into_par_iter()
        .map(eval_block)
        .reduce(|| [K::ZERO; M], combine);
    #[cfg(not(feature = "parallel"))]
    let out = (0..eq_hi.len()).map(eval_block).fold([K::ZERO; M], combine);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            test_utils::random_mle,
            utils::{inner_product, tensor_expand},
        },
        falcon::{
            algebraic_check::load_from_test_vectors,
            lookup_table::build_decomp_squared_norm_lookup_tables,
        },
        field::{
            FalconOddPrimeTower8, extension_field::ExtensionField, falcon::Fp12289, field::Field,
        },
    };
    use rand::{SeedableRng, rngs::StdRng};

    type F = Fp12289;
    type K = FalconOddPrimeTower8;

    const TEST_NUM_SIGNATURES: usize = 32;

    fn run_logup_iop(corrupt_multiplicity: bool) {
        let witness = load_from_test_vectors(TEST_NUM_SIGNATURES);
        let s0 = witness
            .s0
            .iter()
            .flat_map(|r| r.iter().copied())
            .collect::<Vec<_>>();
        let s1 = witness
            .s1
            .iter()
            .flat_map(|r| r.iter().copied())
            .collect::<Vec<_>>();
        let (t0, t1, t2) = build_decomp_squared_norm_lookup_tables();
        let (a0, a1, a2, mut m) =
            build_logup_reads(&s0, &s1, witness.ring_degree, &t0, &t1, &t2).unwrap();
        if corrupt_multiplicity {
            m[7] += F::ONE;
        }
        let log_witness = (2 * s0.len()).ilog2() as usize;

        let mut prover_transcript = ProofTranscript::<K>::new();
        let (prover_proof, prover_claims) = FalconLogUpProof::prove(
            &s0,
            &s1,
            witness.ring_degree,
            &a0,
            &a1,
            &a2,
            &m,
            &t0,
            &t1,
            &t2,
            &mut prover_transcript,
        )
        .unwrap();

        let mut verifier_transcript = ProofTranscript::new();
        let verifier_recieved_claims = FalconLogUpProof::verify(
            log_witness,
            witness.ring_degree,
            &prover_proof,
            &mut verifier_transcript,
        )
        .unwrap();

        // Check the prover claims match the verifier side prover claims
        assert_eq!(prover_claims.s_point, verifier_recieved_claims.s_point);
        assert_eq!(
            prover_claims.witness_point,
            verifier_recieved_claims.witness_point
        );
        assert_eq!(
            prover_claims.table_point,
            verifier_recieved_claims.table_point
        );
        assert_eq!(prover_claims.v0_eval, verifier_recieved_claims.v0_eval);
        assert_eq!(prover_claims.v1_eval, verifier_recieved_claims.v1_eval);
        assert_eq!(prover_claims.a0_eval, verifier_recieved_claims.a0_eval);
        assert_eq!(prover_claims.a1_eval, verifier_recieved_claims.a1_eval);
        assert_eq!(prover_claims.a2_eval, verifier_recieved_claims.a2_eval);
        assert_eq!(prover_claims.m_eval, verifier_recieved_claims.m_eval);
        assert_eq!(prover_claims.h_s_eval, verifier_recieved_claims.h_s_eval);
        assert_eq!(prover_claims.h_t_eval, verifier_recieved_claims.h_t_eval);
        assert_eq!(prover_claims.t_fp_eval, verifier_recieved_claims.t_fp_eval);

        // check the evaluation claims are correct
        let [v0_true, v1_true] = eval_subfield_mles::<F, K, 2>([&s0, &s1], &prover_claims.s_point);
        let [a0_true, a1_true, a2_true] =
            eval_subfield_mles::<F, K, 3>([&a0, &a1, &a2], &prover_claims.witness_point);

        assert_eq!(prover_claims.v0_eval, v0_true);
        assert_eq!(prover_claims.v1_eval, v1_true);

        assert_eq!(prover_claims.a0_eval, a0_true);
        assert_eq!(prover_claims.a1_eval, a1_true);
        assert_eq!(prover_claims.a2_eval, a2_true);

        let [m_true] = eval_subfield_mles::<F, K, 1>([&m], &prover_claims.table_point);
        assert_eq!(prover_claims.m_eval, m_true);
    }

    #[test]
    fn test_prove_verify_valid() {
        run_logup_iop(false);
    }

    #[test]
    #[should_panic]
    fn test_prove_verify_invalid() {
        run_logup_iop(true);
    }

    #[test]
    fn test_eval_subfield_mles_matches_inner_product() {
        let mut rng = StdRng::seed_from_u64(7);

        let num_vars = 3usize;
        let mle0 = random_mle::<F>(&mut rng, num_vars);
        let mle1 = random_mle::<F>(&mut rng, num_vars);
        let mle2 = random_mle::<F>(&mut rng, num_vars);
        let point: Vec<K> = (0..num_vars).map(|_| K::random(&mut rng)).collect();
        let eq = tensor_expand(&point);

        let lift = |mle: &[F]| mle.iter().map(|&x| K::lift(x)).collect::<Vec<_>>();
        let lifted0 = lift(&mle0);
        let lifted1 = lift(&mle1);
        let lifted2 = lift(&mle2);

        let [e0, e1] = eval_subfield_mles::<F, K, 2>([&mle0, &mle1], &point);
        assert_eq!(e0, inner_product(&eq, &lifted0));
        assert_eq!(e1, inner_product(&eq, &lifted1));

        let [f0, f1, f2] = eval_subfield_mles::<F, K, 3>([&mle0, &mle1, &mle2], &point);
        assert_eq!(f0, inner_product(&eq, &lifted0));
        assert_eq!(f1, inner_product(&eq, &lifted1));
        assert_eq!(f2, inner_product(&eq, &lifted2));
    }
}
