// ! This is a prototype.... there may be some issues. And the design is definitely not final...
use crate::{
    core::{
        transcript::{ProverTranscript, VerifierTranscript},
        utils::{Error, batch_invert, eq_r_eval, fold_mle_low_to_high, inner_product, tensor_expand},
    },
    field::{FalconOddPrimeTower16, extension_field::ExtensionField, falcon::Fp12289, field::Field},
    sumcheck::sumcheck::check_round_msg_consistency_deg_generic,
};

type K = FalconOddPrimeTower16;

pub const FALCON_Q: u16 = 12289;
pub const CEIL_LOG_Q: usize = 14;
pub const LOG_B: u32 = 9;
pub const N_SIGNATURES: usize = 1024;
pub const RING_DEGREE: usize = 512;
pub const MU: usize = N_SIGNATURES.ilog2() as usize;
pub const NU: usize = RING_DEGREE.ilog2() as usize;
pub const BETA_SQUARED: usize = 34034726;

/// bit selecting between s0 (x=1) and s1 (x=0).
pub const LOG_X: usize = 1;
/// full witness-side hypercube dimension for (x, σ, i): |s| = 2 · N · n = 2^{1+μ+ν}.
pub const LOGUP_LOG_WITNESS_LEN: usize = LOG_X + MU + NU;
pub const LOGUP_WITNESS_LEN: usize = 1 << LOGUP_LOG_WITNESS_LEN;
/// full table-side hypercube dimension for x: |t| = 2^q = 2^{14}.
pub const LOGUP_LOG_TABLE_LEN: usize = CEIL_LOG_Q;
pub const LOGUP_TABLE_LEN: usize = 1 << LOGUP_LOG_TABLE_LEN;
pub const LOGUP_ROUND_MSG_LEN: usize = 4;

/// Committed oracles
pub struct FalconLogUpOracles {

    // evaluations of the MLE of signature coefficients
    pub s: Vec<Fp12289>,

    // evaluations of the MLE of limb-decomposed 
    pub a0: Vec<Fp12289>,
    pub a1: Vec<Fp12289>,
    pub a2: Vec<Fp12289>,

    // evaluations of the MLE of the multiplicity function
    pub m: Vec<Fp12289>,

    // Add h polys here once applicable, maybe as an Option<> since they come after the gamma is sampled?
    // TODO however, I am not entirely sure what I want to do with this struct just yet. It currently contains 
    // TODO witness information but probably its name suggests it should be the commitments. Not sure, but I 
    // TODO feel like it should probably be changed or removed.
}

#[allow(non_snake_case)]
impl FalconLogUpOracles {
    pub fn new(
        s: &[Fp12289],
        T1: &[Fp12289],
        T2: &[Fp12289],
        T3: &[Fp12289],
    ) -> Result<Self, Error> {
        let a0: Vec<Fp12289> = s.iter().map(|s_i| T1[s_i.0 as usize]).collect();
        let a1: Vec<Fp12289> = s.iter().map(|s_i| T2[s_i.0 as usize]).collect();
        let a2: Vec<Fp12289> = s.iter().map(|s_i| T3[s_i.0 as usize]).collect();

        let mut m = vec![Fp12289::ZERO; LOGUP_TABLE_LEN];
        for w in s {
            m[w.0 as usize] += Fp12289::ONE;
        }

        Ok(Self {
            s: s.to_vec(),
            a0,
            a1,
            a2,
            m,
        })
    }
}

/// Flatten s0, s1 into the LogUp witness MLE over (x, σ, i).
///
/// Little-endian layout (LSB folded first by `fold_mle_low_to_high`):
/// `index = x + 2·σ + 2·N·i`, with
/// `s̃(x,σ,i) = x·s0(σ,i) + (1-x)·s1(σ,i)`.
pub fn flatten_s0_s1(s0: &[Vec<Fp12289>], s1: &[Vec<Fp12289>]) -> Vec<Fp12289> {
    assert_eq!(s0.len(), s1.len());
    assert!(!s0.is_empty());
    let n = s0[0].len();
    let n_sig = s0.len();
    debug_assert!(n_sig.is_power_of_two());
    debug_assert!(n.is_power_of_two());

    let mut out = Vec::with_capacity(2 * n_sig * n);
    for i in 0..n {
        for sigma in 0..n_sig {
            debug_assert_eq!(s0[sigma].len(), n);
            debug_assert_eq!(s1[sigma].len(), n);
            out.push(s1[sigma][i]); // x = 0
            out.push(s0[sigma][i]); // x = 1
        }
    }
    out
}

/// Let N = 2^μ, n = 2^ν.
///
/// An IOP for proving the limb decomposition of s = s_0 || s_1 ∈ F_q^{2Nn}
/// where s_0, s_1 ∈ F_q^{Nn} are collections of falcon signature ring
/// coefficient vectors.
///
/// The prover commits to s_0, s_1, a_0, a_1, a_2, (and h_t, h_s), where
/// for each (x, σ, i) ∈ {0,1}^{1+μ+ν}, a_j(x,σ,i) = T_j[s(x,σ,i)].
/// 
/// The verifier sends \gamma, \alpha, for defining... // TODO finish this doc
#[derive(Clone, Debug)]
pub struct FalconLogUp {
    pub round_polys: Vec<Vec<K>>,
    pub s_r: K,
    pub a0_r: K,
    pub a1_r: K,
    pub a2_r: K,
    pub h_s_r: K,
    pub m_r: K,
    pub h_t_r: K,
}

#[allow(non_snake_case)]
impl FalconLogUp {
    pub fn prove(
        oracles: &FalconLogUpOracles,
        T1: &[Fp12289],
        T2: &[Fp12289],
        T3: &[Fp12289],
        transcript: &mut ProverTranscript<K>,
    ) -> Result<Self, Error> {
        // TODO: commit to s, a0, a1, a2, m before sampling alpha, gamma

        let log_witness = oracles.s.len().ilog2() as usize;
        let log_table = LOGUP_LOG_TABLE_LEN;
        let num_sc_rounds = log_witness.max(log_table);

        // sample fingerprint challenge alpha and logup challenge gamma
        let alpha = transcript.sample_field_elm();
        let gamma = transcript.sample_field_elm();

        let (alpha2, alpha3) = (alpha * alpha, alpha * alpha * alpha);

        // build virtual fingerprint polys:
        // s'(x, σ, i) = s(x, σ, i) + α·a0(x, σ, i) + α²·a1(x, σ, i) + α³·a2(x, σ, i)
        // t'(y) = idx(y) + α·T1[y] + α²·T2[y] + α³·T3[y]
        let s_fp: Vec<K> = (0..oracles.s.len())
            .map(|i| {
                K::lift(oracles.s[i])
                    + alpha * K::lift(oracles.a0[i])
                    + alpha2 * K::lift(oracles.a1[i])
                    + alpha3 * K::lift(oracles.a2[i])
            })
            .collect();
        let t_fp: Vec<K> = (0..LOGUP_TABLE_LEN)
            .map(|x| {
                let row = if x < FALCON_Q as usize { x } else { 0 };
                K::lift(Fp12289(row as u16))
                    + alpha * K::lift(T1[row])
                    + alpha2 * K::lift(T2[row])
                    + alpha3 * K::lift(T3[row])
            })
            .collect();

        // build virtual phi polys:
        // phi_s(x, σ, i) = γ + s'(x, σ, i)
        // phi_t(y) = γ + t'(y)
        let phi_s: Vec<K> = s_fp.iter().map(|&x| gamma + x).collect();
        let phi_t: Vec<K> = t_fp.iter().map(|&x| gamma + x).collect();

        // compute h_s and h_t oracles (committed)
        // h_s(x, σ, i) = 1 / phi_s(x, σ, i)
        // h_t(y) = m(y) / phi_t(y)
        let h_s = batch_invert(&phi_s);
        let h_t: Vec<K> = batch_invert(&phi_t)
            .into_iter()
            .zip(oracles.m.iter())
            .map(|(inv, &mx)| K::lift(mx) * inv)
            .collect();

        // TODO: commit h_s, h_t

        // sample eq challenges ζ_t, ζ_s (for Schwartz-Zippel test) and batching scalars λ_t, λ_s
        let zeta_t = transcript.sample_field_vector(log_table);
        let zeta_s = transcript.sample_field_vector(log_witness);
        let lambda_t = transcript.sample_field_elm();
        let lambda_s = transcript.sample_field_elm();

        // take ownership/clone MLEs for variable binding
        let mut fold_h_t = h_t;
        let mut fold_t_fp = t_fp;
        let mut fold_m: Vec<K> = oracles.m.iter().map(|&x| K::lift(x)).collect();
        let mut fold_eq_t = tensor_expand(&zeta_t);
        let mut fold_h_s = h_s.clone();
        let mut fold_s_fp = s_fp;
        let mut fold_eq_s = tensor_expand(&zeta_s);

        // Running claims for a side whose native variables have all been folded.
        let mut table_claim: Option<K> = None;
        let mut witness_claim: Option<K> = None;

        let mut round_polys = Vec::with_capacity(num_sc_rounds);
        let mut claim = K::ZERO;
        let mut r = Vec::with_capacity(num_sc_rounds);

        // The sumcheck has different MLEs over disjoint subsets of the hypercube
        // (The y indices vs the (x, σ, i) indices). Because of this we can just 
        // fold the MLEs over (x, σ, i) indices first, then the y variables after.
        // Because we are seperating the sumcheck into rounds in this way, during 
        // the round-message computaiton, we can interpolate the round message for 
        // the MLEs over each disjoint subdomain independently, then add them 
        // together so long as they are over the same lagrange interpolation basis.
        // Once one subdomain is collapsed, the MLE has been folded to a scalar c, 
        // place c at Boolean index 0 of every remaining variable using the Lagrange 
        // basis χ₀(X) = 1−X. Its round contribution is therefore g(u) = c·χ₀(u), 
        // preserving g(0) + g(1) = c without materializing a padded MLE or scaled MLE.
        for round in 0..num_sc_rounds {
            // table-side sumcheck claim
            let g_t = if round < log_table {
                logup_table_round_msg(
                    &fold_h_t,
                    &fold_t_fp,
                    &fold_m,
                    &fold_eq_t,
                    gamma,
                    lambda_t,
                )
            } else {
                lagrange_zero_extension_round_msg(table_claim.expect("table claim"))
            };

            // witness-side sumcheck claim
            let g_s = if round < log_witness {
                logup_witness_round_msg(&fold_h_s, &fold_s_fp, &fold_eq_s, gamma, lambda_s)
            } else {
                lagrange_zero_extension_round_msg(witness_claim.expect("witness claim"))
            };

            // combined sumcheck claim 
            let g: Vec<K> = (0..LOGUP_ROUND_MSG_LEN).map(|u| g_t[u] + g_s[u]).collect();
            transcript.write_field_vec(&g);

            // sample challenge
            let r_j = transcript.sample_field_elm();
            claim = check_round_msg_consistency_deg_generic(&g, claim, r_j);

            // save round msg and challenge 
            round_polys.push(g);
            r.push(r_j);

            // variable binding for table-side MLEs over (x, σ, i) indices
            if round < log_table {
                fold_mle_low_to_high(&mut fold_h_t, r_j);
                fold_mle_low_to_high(&mut fold_t_fp, r_j);
                fold_mle_low_to_high(&mut fold_m, r_j);
                fold_mle_low_to_high(&mut fold_eq_t, r_j);

                // pre-emptively set the final claim for lagrange zero ext
                if round + 1 == log_table {
                    table_claim = Some(
                        fold_h_t[0]
                            + lambda_t
                                * fold_eq_t[0]
                                * (fold_h_t[0] * (gamma + fold_t_fp[0]) - fold_m[0]),
                    );
                }
            } else {
                table_claim = Some(table_claim.unwrap() * (K::ONE - r_j));
            }

            // variable binding for witness-side over (x, σ, i) indices
            if round < log_witness {
                fold_mle_low_to_high(&mut fold_h_s, r_j);
                fold_mle_low_to_high(&mut fold_s_fp, r_j);
                fold_mle_low_to_high(&mut fold_eq_s, r_j);

                // pre-emptively set the final claim for lagrange zero ext
                if round + 1 == log_witness {
                    witness_claim = Some(
                        -fold_h_s[0]
                            + lambda_s
                                * fold_eq_s[0]
                                * (fold_h_s[0] * (gamma + fold_s_fp[0]) - K::ONE),
                    );
                }
            } else {
                witness_claim = Some(witness_claim.unwrap() * (K::ONE - r_j));
            }
        }

        // check final claim is consistent with disjoint subdomain claims
        let q_t = table_claim.unwrap();
        let q_s = witness_claim.unwrap();
        debug_assert_eq!(claim, q_t + q_s);

        // terminal claims 
        // TODO we can probably avoid this by just folding differently, keeping them independent
        // TODO However, it may be more efficient to do this if we can find a fast way to do this eval
        let r_s = &r[..log_witness];
        let eq_r_s = tensor_expand(r_s);
        let lift_col = |col: &[Fp12289]| col.iter().map(|&c| K::lift(c)).collect::<Vec<_>>();
        let s_r = inner_product(&eq_r_s, &lift_col(&oracles.s));
        let a0_r = inner_product(&eq_r_s, &lift_col(&oracles.a0));
        let a1_r = inner_product(&eq_r_s, &lift_col(&oracles.a1));
        let a2_r = inner_product(&eq_r_s, &lift_col(&oracles.a2));
        let h_s_r = inner_product(&eq_r_s, &h_s);

        // Report the native table openings at ρ_t = r[..log_table]. The Lagrange
        // kernel below accounts separately for any later witness-only rounds.
        let ext_t = r[log_table..]
            .iter()
            .fold(K::ONE, |acc, ri| acc * (K::ONE - *ri));
        let h_t_r = fold_h_t[0];
        let m_r = fold_m[0];
        debug_assert_eq!(
            q_t,
            ext_t
                * (h_t_r
                    + lambda_t
                        * fold_eq_t[0]
                        * (h_t_r * (gamma + fold_t_fp[0]) - m_r))
        );

        transcript.write_field_elm(s_r);
        transcript.write_field_elm(a0_r);
        transcript.write_field_elm(a1_r);
        transcript.write_field_elm(a2_r);
        transcript.write_field_elm(h_s_r);
        transcript.write_field_elm(m_r);
        transcript.write_field_elm(h_t_r);

        Ok(Self {
            round_polys,
            s_r,
            a0_r,
            a1_r,
            a2_r,
            h_s_r,
            m_r,
            h_t_r,
        })
    }

    pub fn verify(log_witness: usize, transcript: &mut VerifierTranscript<K>) -> Result<(), Error> {
        // TODO: PCS logic

        let log_table = LOGUP_LOG_TABLE_LEN;
        let num_sc_rounds = log_witness.max(log_table);

        let alpha = transcript.sample_field_elm();
        let gamma = transcript.sample_field_elm();

        let zeta_t = transcript.sample_field_vector(log_table);
        let zeta_s = transcript.sample_field_vector(log_witness);
        let lambda_t = transcript.sample_field_elm();
        let lambda_s = transcript.sample_field_elm();

        let mut claim = K::ZERO;
        let mut r = Vec::with_capacity(num_sc_rounds);
        for _ in 0..num_sc_rounds {
            let g = transcript.read_field_vec();
            let r_j = transcript.sample_field_elm();
            claim = check_round_msg_consistency_deg_generic(&g, claim, r_j);
            r.push(r_j);
        }

        let s_r = transcript.read_field_elm();
        let a0_r = transcript.read_field_elm();
        let a1_r = transcript.read_field_elm();
        let a2_r = transcript.read_field_elm();
        let h_s_r = transcript.read_field_elm();
        let m_r = transcript.read_field_elm();
        let h_t_r = transcript.read_field_elm();

        let alpha2 = alpha * alpha;
        let alpha3 = alpha2 * alpha;
        let s_fp_r = s_r + alpha * a0_r + alpha2 * a1_r + alpha3 * a2_r;

        // compute t'(r) from public padded tables
        let (T1, T2, T3) = build_decomp_squared_norm_lookup_tables();
        let t_fp: Vec<K> = (0..LOGUP_TABLE_LEN)
            .map(|x| {
                let row = if x < FALCON_Q as usize { x } else { 0 };
                K::lift(Fp12289(row as u16))
                    + alpha * K::lift(T1[row])
                    + alpha2 * K::lift(T2[row])
                    + alpha3 * K::lift(T3[row])
            })
            .collect();
        let r_t = &r[..log_table];
        let r_s = &r[..log_witness];
        let t_fp_r = inner_product(&tensor_expand(r_t), &t_fp);

        let eq_t = eq_r_eval(&zeta_t, r_t);
        let eq_s = eq_r_eval(&zeta_s, r_s);

        let q_t = h_t_r + lambda_t * eq_t * (h_t_r * (gamma + t_fp_r) - m_r);
        let q_s = -h_s_r + lambda_s * eq_s * (h_s_r * (gamma + s_fp_r) - K::ONE);

        // Evaluate each exhausted side's χ₀ kernel over the later challenges.
        let ext_t = r[log_table..]
            .iter()
            .fold(K::ONE, |acc, ri| acc * (K::ONE - *ri));
        let ext_s = r[log_witness..]
            .iter()
            .fold(K::ONE, |acc, ri| acc * (K::ONE - *ri));


        // TODO this is kind of a hack, and totally unsound. But it is unclear how 
        // TODO openings will fit into the IOR chain so I am waiting to do the pcs 
        // TODO component for a bit

        assert_eq!(ext_t * q_t + ext_s * q_s, claim);

        Ok(())
    }
}

/// Table-side round message (degree 3):
/// Q_t(y) = h_t(y) + λ_t·eq(ζ_t, y)·(h_t(y)·(γ + t'(y)) − m(y))
#[inline(always)]
fn logup_table_round_msg(
    h_t: &[K],
    t_fp: &[K],
    m: &[K],
    eq_t: &[K],
    gamma: K,
    lambda_t: K,
) -> [K; LOGUP_ROUND_MSG_LEN] {
    let half = h_t.len() >> 1;
    let mut g = [K::ZERO; LOGUP_ROUND_MSG_LEN];

    for j in 0..half {
        let (lo, hi) = (j << 1, (j << 1) | 1);
        let (ht_lo, ht_hi) = (h_t[lo], h_t[hi]);
        let ht_d = ht_hi - ht_lo;
        let (t_lo, t_hi) = (t_fp[lo], t_fp[hi]);
        let t_d = t_hi - t_lo;
        let (m_lo, m_hi) = (m[lo], m[hi]);
        let m_d = m_hi - m_lo;
        let (e_lo, e_hi) = (eq_t[lo], eq_t[hi]);
        let e_d = e_hi - e_lo;

        for u in 0..LOGUP_ROUND_MSG_LEN {
            let ht_u = [ht_lo, ht_hi, ht_hi + ht_d, ht_hi + ht_d + ht_d][u];
            let t_u = [t_lo, t_hi, t_hi + t_d, t_hi + t_d + t_d][u];
            let m_u = [m_lo, m_hi, m_hi + m_d, m_hi + m_d + m_d][u];
            let e_u = [e_lo, e_hi, e_hi + e_d, e_hi + e_d + e_d][u];
            g[u] += ht_u + e_u * lambda_t * (ht_u * (gamma + t_u) - m_u);
        }
    }

    g
}

/// Witness-side round message (degree 3):
/// Q_s(x, σ, i) = −h_s + λ_s·eq(ζ_s, ·)·(h_s·(γ + s') − 1)
#[inline(always)]
fn logup_witness_round_msg(
    h_s: &[K],
    s_fp: &[K],
    eq_s: &[K],
    gamma: K,
    lambda_s: K,
) -> [K; LOGUP_ROUND_MSG_LEN] {
    let half = h_s.len() >> 1;
    let mut g = [K::ZERO; LOGUP_ROUND_MSG_LEN];

    for j in 0..half {
        let (lo, hi) = (j << 1, (j << 1) | 1);
        let (hs_lo, hs_hi) = (h_s[lo], h_s[hi]);
        let hs_d = hs_hi - hs_lo;
        let (s_lo, s_hi) = (s_fp[lo], s_fp[hi]);
        let s_d = s_hi - s_lo;
        let (e_lo, e_hi) = (eq_s[lo], eq_s[hi]);
        let e_d = e_hi - e_lo;

        for u in 0..LOGUP_ROUND_MSG_LEN {
            let hs_u = [hs_lo, hs_hi, hs_hi + hs_d, hs_hi + hs_d + hs_d][u];
            let s_u = [s_lo, s_hi, s_hi + s_d, s_hi + s_d + s_d][u];
            let e_u = [e_lo, e_hi, e_hi + e_d, e_hi + e_d + e_d][u];
            g[u] += -hs_u + e_u * lambda_s * (hs_u * (gamma + s_u) - K::ONE);
        }
    }

    g
}

/// Continue a fully folded claim `c` over one more Boolean variable by placing it
/// at index 0: `g(X) = c·χ₀(X) = c·(1−X)`.
#[inline(always)]
fn lagrange_zero_extension_round_msg(c: K) -> [K; LOGUP_ROUND_MSG_LEN] {
    let one = K::ONE;
    let two = one + one;
    let three = two + one;
    [c * (one - K::ZERO), c * (one - one), c * (one - two), c * (one - three)]
}

/// Builds the LogUp multiplicity table of a witness vector with respect to a lookup table.
pub fn multiplicity_table<F: Field>(witness: &[F], table: &[F]) -> Vec<F> {
    let mut multiplicity_table = vec![F::ZERO; table.len()];

    for w in witness {
        for (t, table_entry) in table.iter().enumerate() {
            if *w == *table_entry {
                multiplicity_table[t] += F::ONE;
            }
        }
    }

    multiplicity_table
}

/// center coefficients over the range [0, q/2), taking their absolute value
pub fn falcon_signature_coeff_unsigned_magnitude(coeff_int_value: u16) -> u16 {
    match coeff_int_value <= FALCON_Q / 2 {
        true => coeff_int_value,
        false => FALCON_Q - coeff_int_value,
    }
}

/// decompose into 3 u16 limbs from a maximum 26 bit unsigned integer
pub fn limb_decompose(x: u32) -> [u16; 3] {
    [
        (x % (1 << LOG_B)) as u16,
        ((x / (1 << LOG_B)) % (1 << LOG_B)) as u16,
        ((x / (1 << LOG_B)) / (1 << LOG_B)) as u16,
    ]
}

/// converts an Fp12289 coefficient into a 3-limb decomposition
/// representing the squared normalized unsigned magnitude
pub fn squared_norm_decomp(coeff: Fp12289) -> [Fp12289; 3] {
    let limbs = limb_decompose((falcon_signature_coeff_unsigned_magnitude(coeff.0) as u32).pow(2));
    [Fp12289(limbs[0]), Fp12289(limbs[1]), Fp12289(limbs[2])]
}

#[allow(non_snake_case)]
pub fn build_decomp_squared_norm_lookup_tables() -> (Vec<Fp12289>, Vec<Fp12289>, Vec<Fp12289>) {
    let mut T1 = Vec::with_capacity(FALCON_Q as usize);
    let mut T2 = Vec::with_capacity(FALCON_Q as usize);
    let mut T3 = Vec::with_capacity(FALCON_Q as usize);

    for i in 0..FALCON_Q {
        let limbs = squared_norm_decomp(Fp12289(i as u16));
        T1.push(limbs[0]);
        T2.push(limbs[1]);
        T3.push(limbs[2]);
    }

    (T1, T2, T3)
}

#[cfg(test)]
#[allow(non_snake_case)]
mod tests {
    use super::*;
    use crate::{
        core::{
            test_utils::random_mle,
            utils::{batch_invert, tensor_expand},
        },
        falcon::witness::load_from_test_vectors,
        field::{
            FalconOddPrimeTower16, extension_field::ExtensionField, falcon::Fp12289, field::Field,
        },
    };
    use rand::{SeedableRng, rngs::StdRng};
    use std::collections::HashSet;

    type F = Fp12289;
    type K = FalconOddPrimeTower16;

    const TEST_NUM_SIGNATURES: usize = 32;

    fn run_logup(s: &[Fp12289]) {
        let log_witness = s.len().ilog2() as usize;
        let (T1, T2, T3) = build_decomp_squared_norm_lookup_tables();
        let oracles = FalconLogUpOracles::new(s, &T1, &T2, &T3).unwrap();

        let mut transcript = ProverTranscript::<K>::new();
        FalconLogUp::prove(&oracles, &T1, &T2, &T3, &mut transcript).unwrap();
        FalconLogUp::verify(log_witness, &mut transcript.to_verifier()).unwrap();
    }

    #[test]
    fn test_prove_logup_falcon_valid() {
        let witness = load_from_test_vectors(TEST_NUM_SIGNATURES);
        let s = flatten_s0_s1(&witness.s0, &witness.s1);
        assert_eq!(s.len(), 2 * TEST_NUM_SIGNATURES * RING_DEGREE);
        assert_eq!(s.len().ilog2() as usize, LOG_X + TEST_NUM_SIGNATURES.ilog2() as usize + NU);
        run_logup(&s);
    }

    #[test]
    #[should_panic]
    fn test_prove_logup_falcon_invalid() {
        let witness = load_from_test_vectors(TEST_NUM_SIGNATURES);
        let s = flatten_s0_s1(&witness.s0, &witness.s1);
        let (T1, T2, T3) = build_decomp_squared_norm_lookup_tables();
        let mut oracles = FalconLogUpOracles::new(&s, &T1, &T2, &T3).unwrap();
        oracles.m[7] += F::ONE;

        let mut transcript = ProverTranscript::<K>::new();
        FalconLogUp::prove(&oracles, &T1, &T2, &T3, &mut transcript).unwrap();
        FalconLogUp::verify(s.len().ilog2() as usize, &mut transcript.to_verifier()).unwrap();
    }

    #[test]
    fn test_logup_single_column_sumcheck_identity() {
        let mut rng = StdRng::seed_from_u64(0);

        let n = 10;
        let witness = random_mle::<F>(&mut rng, n);
        let table: Vec<F> = (0..FALCON_Q).map(|i| Fp12289(i as u16)).collect();
        let m = multiplicity_table(&witness, &table);
        let gamma = K::random(&mut rng);

        // for i in 0..n,  h_w[i] = 1/(γ + w_i),
        let phi_witness: Vec<K> = witness.iter().map(|w| gamma + K::lift(*w)).collect();
        let h_w = batch_invert(&phi_witness);

        // for i in |F_q|, h_t[i] = m_i/(γ + t_i)
        let phi_table: Vec<K> = table.iter().map(|t| gamma + K::lift(*t)).collect();
        let h_t: Vec<K> = batch_invert(&phi_table)
            .into_iter()
            .zip(m.iter())
            .map(|(inv, &mx)| K::lift(mx) * inv)
            .collect();

        // check the h_w, h_t tables are well formed in the field
        for i in 0..h_w.len() {
            assert_eq!(h_w[i] * phi_witness[i] - K::ONE, K::ZERO);
        }
        for i in 0..h_t.len() {
            assert_eq!(h_t[i] * phi_table[i] - K::lift(m[i]), K::ZERO);
        }

        // check sum claim equality
        let direct_sum_w: K = h_w.iter().copied().fold(K::ZERO, |acc, x| acc + x);
        let direct_sum_t: K = h_t.iter().copied().fold(K::ZERO, |acc, x| acc + x);
        assert_eq!(direct_sum_w, direct_sum_t);

        // Q(x) = h_w(x) + λ·eq(z,x)·(h_w(x)·(γ + w(x)) − 1)
        let z: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
        let eq_z = tensor_expand(&z);
        let lambda = K::random(&mut rng);

        // test sum direct from the relavant oracles
        let mut sum_w = K::ZERO;
        for i in 0..(1 << n) {
            sum_w += h_w[i] + lambda * eq_z[i] * (h_w[i] * phi_witness[i] - K::ONE);
        }
        assert_eq!(sum_w, direct_sum_w);
    }

    #[test]
    fn test_logup_rational_identity() {
        let mut rng = StdRng::seed_from_u64(0);

        let n = 10;
        let witness = random_mle::<F>(&mut rng, n);

        // the table in this case is just the enumeration of field elements
        // the field used for this test is small enough that this is feasible
        let table = (0..FALCON_Q).map(|i| Fp12289(i as u16)).collect::<Vec<F>>();
        let m = multiplicity_table(&witness, &table);

        let gamma = K::random(&mut rng);

        // sum_{i in 2^n} 1 / (gamma + w_i)
        let mut lddx_sum_from_witness = K::ZERO;
        for w in witness {
            lddx_sum_from_witness += (gamma + K::lift(w)).invert();
        }

        // sum_{x in H} m(x) / (gamma + t(x))
        let mut lddx_sum_from_table = K::ZERO;
        for x in 0..table.len() {
            if m[x] == F::ZERO {
                continue;
            }
            lddx_sum_from_table += K::lift(m[x]) * (gamma + K::lift(table[x])).invert();
        }

        assert_eq!(lddx_sum_from_witness, lddx_sum_from_table);
    }

    #[test]
    fn test_multiplicity_function() {
        let mut rng = StdRng::seed_from_u64(0);

        let n = 10;
        let witness = random_mle::<F>(&mut rng, n);

        // the table in this case is just the enumeration of all field elements
        // the field used for this test is small enough that this is feasible
        let table = (0..FALCON_Q).map(|i| Fp12289(i as u16)).collect::<Vec<F>>();
        let m = multiplicity_table(&witness, &table);

        let mut multiplicity_table_sum = F::ZERO;
        let mut remembered: HashSet<F> = HashSet::new();

        for w in witness.clone() {
            let w_integer_value = w.0 as u32;
            if remembered.contains(&w) {
                continue;
            }
            remembered.insert(w);

            multiplicity_table_sum += m[w_integer_value as usize];
        }

        // multiplicity table sum should be equal to the size of the witness
        assert_eq!(multiplicity_table_sum, Fp12289(witness.len() as u16));

        // can we reproduce the witness from the multiplicity table?
        // it will be out of order, but should match as a multiset
        let mut reproduced_witness = Vec::with_capacity(witness.len());
        for (i, m) in m.iter().enumerate() {
            let value = Fp12289(i as u16);
            for _ in 0..m.0 as usize {
                reproduced_witness.push(value);
            }
        }

        // sort original and reproduced witness to test multiset equality
        let mut original_witness = witness;
        original_witness.sort_by_key(|x| x.0);
        reproduced_witness.sort_by_key(|x| x.0);
        assert_eq!(original_witness, reproduced_witness);
    }

    #[test]
    fn test_squared_norm_table_read_inverse() {
        let (T1, T2, T3) = build_decomp_squared_norm_lookup_tables();

        for i in 0..FALCON_Q {
            let coeff = Fp12289(i as u16);

            let recovered_coeff = recover_coeff_from_squared_norm_table_limbs(
                T1[i as usize].0,
                T2[i as usize].0,
                T3[i as usize].0,
                i as u16,
            );
            assert_eq!(recovered_coeff, coeff);

            let [l0, l1, l2] = squared_norm_decomp(coeff);
            assert_eq!(
                [T1[i as usize], T2[i as usize], T3[i as usize]],
                [l0, l1, l2]
            );
        }
    }

    fn recover_coeff_from_squared_norm_table_limbs(
        l0: u16,
        l1: u16,
        l2: u16,
        raw_coeff: u16,
    ) -> Fp12289 {
        const LIMB_UNIT: u32 = 1 << LOG_B;
        let squared = l0 as u32 + LIMB_UNIT * l1 as u32 + LIMB_UNIT * LIMB_UNIT * l2 as u32;
        let unsigned_magnitude = (squared as f64).sqrt() as u32;
        if raw_coeff <= FALCON_Q / 2 {
            Fp12289(unsigned_magnitude as u16)
        } else {
            Fp12289(FALCON_Q - unsigned_magnitude as u16)
        }
    }
}