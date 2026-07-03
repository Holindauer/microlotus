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

const FALCON_Q: u16 = 12289;
const LIMB_BITS: u32 = 9;

pub const LOGUP_LOG_WITNESS_LEN: usize = 10;
pub const LOGUP_WITNESS_LEN: usize = 1 << LOGUP_LOG_WITNESS_LEN;
pub const LOGUP_LOG_TABLE_LEN: usize = 14;
pub const LOGUP_TABLE_LEN: usize = 1 << LOGUP_LOG_TABLE_LEN;
pub const LOGUP_ROUND_MSG_LEN: usize = 4;

/// Committed oracles
pub struct FalconLogUpOracles {
    pub s: Vec<Fp12289>,
    pub a0: Vec<Fp12289>,
    pub a1: Vec<Fp12289>,
    pub a2: Vec<Fp12289>,
    pub m: Vec<Fp12289>,

    // Add h polys here once applicable, maybe as an Option<> since they come after the gamma is sampled?
}

#[allow(non_snake_case)]
impl FalconLogUpOracles {
    pub fn new(
        s: &[Fp12289],
        T1: &[Fp12289],
        T2: &[Fp12289],
        T3: &[Fp12289],
    ) -> Result<Self, Error> {
        let a0: Vec<Fp12289> = s.iter().map(|w| T1[w.0 as usize]).collect();
        let a1: Vec<Fp12289> = s.iter().map(|w| T2[w.0 as usize]).collect();
        let a2: Vec<Fp12289> = s.iter().map(|w| T3[w.0 as usize]).collect();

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

#[derive(Clone, Debug)]
pub struct FalconLogUp {
    pub round_polys: Vec<Vec<K>>,
    pub s_r_lo: K,
    pub a0_r_lo: K,
    pub a1_r_lo: K,
    pub a2_r_lo: K,
    pub h_w_r_lo: K,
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

        // sample fingerprint challenge alpha and logup challenge gamma 
        let alpha = transcript.sample_field_elm();
        let gamma = transcript.sample_field_elm();

        // build virtual fingerprint polys:
        // s'(i) = s_i + α·a0(i) + α²·a1(i) + α³·a2(i)
        // t'(x) = idx(x) + α·T1[x] + α²·T2[x] + α³·T3[x]
        let alpha2 = alpha * alpha;
        let alpha3 = alpha2 * alpha;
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
        // phi_w(i) = γ + s'(i)
        // phi_t(x) = γ + t'(x)
        let phi_w: Vec<K> = s_fp.iter().map(|&x| gamma + x).collect();
        let phi_t: Vec<K> = t_fp.iter().map(|&x| gamma + x).collect();

        // compute h_w and h_t oracles (are committed)
        let h_w = batch_invert(&phi_w);
        let h_t: Vec<K> = batch_invert(&phi_t)
            .into_iter()
            .zip(oracles.m.iter())
            .map(|(inv, &mx)| K::lift(mx) * inv)
            .collect();

        // TODO: commit h_w, h_t

        // Zero-pad witness-side columns to the 2^14 cube; live block is rows 0..2^10.
        // Selector sel(x) = prod_{j=10..13}(1 - x_j) caps live witness terms at 2^10 < p.
        let mut h_w_pad = vec![K::ZERO; LOGUP_TABLE_LEN];
        h_w_pad[..LOGUP_WITNESS_LEN].copy_from_slice(&h_w);
        let mut s_fp_pad = vec![K::ZERO; LOGUP_TABLE_LEN];
        s_fp_pad[..LOGUP_WITNESS_LEN].copy_from_slice(&s_fp);
        let mut sel_col = vec![K::ZERO; LOGUP_TABLE_LEN];
        sel_col[..LOGUP_WITNESS_LEN].fill(K::ONE);

        let z = transcript.sample_field_vector(LOGUP_LOG_TABLE_LEN);

        // sample batchign scalars 
        let lambda1 = transcript.sample_field_elm();
        let lambda2 = transcript.sample_field_elm();

        let mut fold_h_t = h_t;
        let mut fold_h_w_pad = h_w_pad;
        let mut fold_t_fp = t_fp;
        let mut fold_s_fp_pad = s_fp_pad;
        let mut fold_m: Vec<K> = oracles.m.iter().map(|&x| K::lift(x)).collect();
        let mut fold_sel = sel_col;
        let mut fold_eq = tensor_expand(&z);
        let mut round_polys = Vec::with_capacity(LOGUP_LOG_TABLE_LEN);
        let mut claim = K::ZERO;
        let mut r = Vec::with_capacity(LOGUP_LOG_TABLE_LEN);

        // run sumcheck rounds
        for _ in 0..LOGUP_LOG_TABLE_LEN {
            // compute round msg
            let g = logup_round_msg(
                &fold_h_t,
                &fold_h_w_pad,
                &fold_t_fp,
                &fold_s_fp_pad,
                &fold_m,
                &fold_sel,
                &fold_eq,
                gamma,
                lambda1,
                lambda2,
            );
            transcript.write_field_vec(&g);
            let r_j = transcript.sample_field_elm();
            claim = check_round_msg_consistency_deg_generic(&g, claim, r_j);
            round_polys.push(g);
            r.push(r_j);

            // bind variables
            fold_mle_low_to_high(&mut fold_h_t, r_j);
            fold_mle_low_to_high(&mut fold_h_w_pad, r_j);
            fold_mle_low_to_high(&mut fold_t_fp, r_j);
            fold_mle_low_to_high(&mut fold_s_fp_pad, r_j);
            fold_mle_low_to_high(&mut fold_m, r_j);
            fold_mle_low_to_high(&mut fold_sel, r_j);
            fold_mle_low_to_high(&mut fold_eq, r_j);

        }

        debug_assert_eq!(
            claim,
            fold_h_t[0] - fold_h_w_pad[0]
                + fold_eq[0]
                    * (lambda1 * (fold_h_t[0] * (gamma + fold_t_fp[0]) - fold_m[0])
                        + lambda2 * (fold_h_w_pad[0] * (gamma + fold_s_fp_pad[0]) - fold_sel[0]))
        );

        let r_lo = &r[..LOGUP_LOG_WITNESS_LEN];
        let eq_r_lo = tensor_expand(r_lo);
        let lift_col = |col: &[Fp12289]| col.iter().map(|&c| K::lift(c)).collect::<Vec<_>>();
        let s_r_lo = inner_product(&eq_r_lo, &lift_col(&oracles.s));
        let a0_r_lo = inner_product(&eq_r_lo, &lift_col(&oracles.a0));
        let a1_r_lo = inner_product(&eq_r_lo, &lift_col(&oracles.a1));
        let a2_r_lo = inner_product(&eq_r_lo, &lift_col(&oracles.a2));
        let h_w_r_lo = inner_product(&eq_r_lo, &h_w);
        let m_r = fold_m[0];
        let h_t_r = fold_h_t[0];

        transcript.write_field_elm(s_r_lo);
        transcript.write_field_elm(a0_r_lo);
        transcript.write_field_elm(a1_r_lo);
        transcript.write_field_elm(a2_r_lo);
        transcript.write_field_elm(h_w_r_lo);
        transcript.write_field_elm(m_r);
        transcript.write_field_elm(h_t_r);

        Ok(Self {
            round_polys,
            s_r_lo,
            a0_r_lo,
            a1_r_lo,
            a2_r_lo,
            h_w_r_lo,
            m_r,
            h_t_r,
        })
    }

    pub fn verify(transcript: &mut VerifierTranscript<K>) -> Result<(), Error> {

        // TODO: PCS logic

        let alpha = transcript.sample_field_elm();
        let gamma = transcript.sample_field_elm();

        let z = transcript.sample_field_vector(LOGUP_LOG_TABLE_LEN);
        let lambda1 = transcript.sample_field_elm();
        let lambda2 = transcript.sample_field_elm();

        let mut claim = K::ZERO;
        let mut r = Vec::with_capacity(LOGUP_LOG_TABLE_LEN);
        for _ in 0..LOGUP_LOG_TABLE_LEN {
            let g = transcript.read_field_vec();
            let r_j = transcript.sample_field_elm();
            claim = check_round_msg_consistency_deg_generic(&g, claim, r_j);
            r.push(r_j);
        }

        // sample terminal claims from transcript
        let s_r_lo = transcript.read_field_elm();
        let a0_r_lo = transcript.read_field_elm();
        let a1_r_lo = transcript.read_field_elm();
        let a2_r_lo = transcript.read_field_elm();
        let h_w_r_lo = transcript.read_field_elm();
        let m_r = transcript.read_field_elm();
        let h_t_r = transcript.read_field_elm();

        let r_hi = &r[LOGUP_LOG_WITNESS_LEN..];
        let sel_r = r_hi.iter().fold(K::ONE, |acc, ri| acc * (K::ONE - *ri));

        let alpha2 = alpha * alpha;
        let alpha3 = alpha2 * alpha;
        let s_fp_open =
            s_r_lo + alpha * a0_r_lo + alpha2 * a1_r_lo + alpha3 * a2_r_lo;
        let s_fp_pad_r = sel_r * s_fp_open;
        let h_w_pad_r = sel_r * h_w_r_lo;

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
        let t_fp_r = inner_product(&tensor_expand(&r), &t_fp);
        let eq_r = eq_r_eval(&z, &r);

        let q_r = h_t_r - h_w_pad_r
            + eq_r * (lambda1 * (h_t_r * (gamma + t_fp_r) - m_r)
                + lambda2 * (h_w_pad_r * (gamma + s_fp_pad_r) - sel_r));

        assert_eq!(q_r, claim);

        Ok(())
    }
}

/// Unified round message for Protocol 2 on the 2^14 hypercube (degree 3).
/// Q(x) = h_t - h_w_pad + eq(z,x)·[λ1·(h_t·(γ+t')−m) + λ2·(h_w_pad·(γ+s'_pad)−sel)]
#[inline(always)]
fn logup_round_msg(
    h_t: &[K],
    h_w_pad: &[K],
    t_fp: &[K],
    s_fp_pad: &[K],
    m: &[K],
    sel: &[K],
    eq: &[K],
    gamma: K,
    lambda1: K,
    lambda2: K,
) -> Vec<K> {
    let half = h_t.len() >> 1;
    let mut g = [K::ZERO; LOGUP_ROUND_MSG_LEN];

    for j in 0..half {
        let (lo, hi) = (j << 1, (j << 1) | 1);
        let (ht_lo, ht_hi) = (h_t[lo], h_t[hi]);
        let ht_d = ht_hi - ht_lo;
        let (hw_lo, hw_hi) = (h_w_pad[lo], h_w_pad[hi]);
        let hw_d = hw_hi - hw_lo;
        let (t_lo, t_hi) = (t_fp[lo], t_fp[hi]);
        let t_d = t_hi - t_lo;
        let (s_lo, s_hi) = (s_fp_pad[lo], s_fp_pad[hi]);
        let s_d = s_hi - s_lo;
        let (m_lo, m_hi) = (m[lo], m[hi]);
        let m_d = m_hi - m_lo;
        let (sel_lo, sel_hi) = (sel[lo], sel[hi]);
        let sel_d = sel_hi - sel_lo;
        let (e_lo, e_hi) = (eq[lo], eq[hi]);
        let e_d = e_hi - e_lo;

        for u in 0..LOGUP_ROUND_MSG_LEN {
            let ht_u = [ht_lo, ht_hi, ht_hi + ht_d, ht_hi + ht_d + ht_d][u];
            let hw_u = [hw_lo, hw_hi, hw_hi + hw_d, hw_hi + hw_d + hw_d][u];
            let t_u = [t_lo, t_hi, t_hi + t_d, t_hi + t_d + t_d][u];
            let s_u = [s_lo, s_hi, s_hi + s_d, s_hi + s_d + s_d][u];
            let m_u = [m_lo, m_hi, m_hi + m_d, m_hi + m_d + m_d][u];
            let sel_u = [sel_lo, sel_hi, sel_hi + sel_d, sel_hi + sel_d + sel_d][u];
            let e_u = [e_lo, e_hi, e_hi + e_d, e_hi + e_d + e_d][u];
            g[u] += ht_u - hw_u
                + e_u * (lambda1 * (ht_u * (gamma + t_u) - m_u)
                    + lambda2 * (hw_u * (gamma + s_u) - sel_u));
        }
    }

    g.to_vec()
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
        (x % (1 << LIMB_BITS)) as u16,
        ((x / (1 << LIMB_BITS)) % (1 << LIMB_BITS)) as u16,
        ((x / (1 << LIMB_BITS)) / (1 << LIMB_BITS)) as u16,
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
        field::{
            FalconOddPrimeTower16, extension_field::ExtensionField, falcon::Fp12289, field::Field,
        },
        ring_iop::test_vectors::falcon_multisig as tv,
    };
    use rand::{SeedableRng, rngs::StdRng};
    use std::collections::HashSet;

    type F = Fp12289;
    type K = FalconOddPrimeTower16;

    /// one Falcon signature from the test vectors: s0 || s1 (512 + 512 coeffs)
    fn test_vector_signature() -> Vec<F> {
        tv::S0[0]
            .iter()
            .chain(tv::S1[0].iter())
            .map(|&c| Fp12289(c))
            .collect()
    }

    fn run_logup(s: &[Fp12289]) {
        let (T1, T2, T3) = build_decomp_squared_norm_lookup_tables();
        let oracles = FalconLogUpOracles::new(s, &T1, &T2, &T3).unwrap();

        let mut transcript = ProverTranscript::<K>::new();
        FalconLogUp::prove(&oracles, &T1, &T2, &T3, &mut transcript).unwrap();
        FalconLogUp::verify(&mut transcript.to_verifier()).unwrap();
    }

    #[test]
    fn test_prove_logup_falcon_valid() {
        run_logup(&test_vector_signature());

        let s_zero = vec![F::ZERO; LOGUP_WITNESS_LEN];
        let (T1, T2, T3) = build_decomp_squared_norm_lookup_tables();
        assert_eq!(
            FalconLogUpOracles::new(&s_zero, &T1, &T2, &T3).unwrap().m[0],
            Fp12289(LOGUP_WITNESS_LEN as u16)
        );
        run_logup(&s_zero);
    }

    #[test]
    #[should_panic]
    fn test_prove_logup_falcon_invalid() {
        let (T1, T2, T3) = build_decomp_squared_norm_lookup_tables();
        let mut oracles = FalconLogUpOracles::new(&test_vector_signature(), &T1, &T2, &T3).unwrap();
        oracles.m[7] += F::ONE;

        let mut transcript = ProverTranscript::<K>::new();
        FalconLogUp::prove(&oracles, &T1, &T2, &T3, &mut transcript).unwrap();
        FalconLogUp::verify(&mut transcript.to_verifier()).unwrap();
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
        const LIMB_UNIT: u32 = 1 << LIMB_BITS;
        let squared = l0 as u32 + LIMB_UNIT * l1 as u32 + LIMB_UNIT * LIMB_UNIT * l2 as u32;
        let unsigned_magnitude = (squared as f64).sqrt() as u32;
        if raw_coeff <= FALCON_Q / 2 {
            Fp12289(unsigned_magnitude as u16)
        } else {
            Fp12289(FALCON_Q - unsigned_magnitude as u16)
        }
    }
}
