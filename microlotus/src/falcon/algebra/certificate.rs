//! Falcon integer certificate (section 5).
//!
//! A valid Falcon witness `(h, t, s2)` extends to `(s1, f, c)` with virtual
//! `s1 = t - h · s2`. Digits are little-endian base-9:
//!
//! ```text
//! T_k(a) = floor(ctr(a)^2 / 9^k) mod 9,   k = 0,...,7
//! ```
//!
//! carries:
//!
//! ```text
//! Σ_i T_k(s1_{σ,i}) + Σ_i T_k(s2_{σ,i}) + Σ_z T_k(f_{σ,z}) + c_{σ,k-1}
//!     = β_k + 9 · c_{σ,k}
//! ```
//!
//! with `c_{σ,-1} = c_{σ,7} = 0` and `0 ≤ rep(c_{σ,k}) < 2^{10}`.

use crate::{
    falcon::{
        params::{B, BETA, CARRY_BOUND, FALCON_RING_DEGREE, FalconParameters, L, S},
        ring_ops::ntt::NttPlan,
    },
    field::tower::odd_prime::OddPrimeTowerSubfield,
    profile,
};

/// Little-endian base-9 digits of `ctr(a)^2`.
pub fn digits_t<F: OddPrimeTowerSubfield>(a: F) -> [u8; L] {
    let q = F::MODULUS_U64 as i64;
    let half = q / 2;
    let mut v = a.to_u64() as i64;
    if v > half {
        v -= q;
    }
    let mut value = (v.unsigned_abs() as u128) * (v.unsigned_abs() as u128);
    let mut out = [0u8; L];
    for slot in &mut out {
        *slot = (value % (B as u128)) as u8;
        value /= B as u128;
    }
    debug_assert_eq!(value, 0);
    out
}

/// Lagrange four-square representation of a non-negative integer.
pub fn four_squares(n: u128) -> [u64; 4] {
    if n == 0 {
        return [0; 4];
    }
    let max_a = n.isqrt() as u64;
    for a in 0..=max_a {
        let n1 = n - (a as u128) * (a as u128);
        let mut m = n1;
        while m > 0 && m.is_multiple_of(4) {
            m /= 4;
        }
        if m % 8 == 7 {
            continue;
        }
        let max_b = n1.isqrt() as u64;
        for b in 0..=max_b {
            let n2 = n1 - (b as u128) * (b as u128);
            let max_c = n2.isqrt() as u64;
            for c in 0..=max_c {
                let n3 = n2 - (c as u128) * (c as u128);
                let d = n3.isqrt();
                if d * d == n3 {
                    return [a, b, c, d as u64];
                }
            }
        }
    }
    panic!("four_squares: failed to represent {n}");
}

/// Integer extension: virtual `s1`, slack `f`, and carries `c`.
///
/// Layouts (low-to-high MLE coordinates):
/// - `s1`: `index = σ * n + i`
/// - `f`: `index = σ * 4 + z`
/// - `c`: `index = k * N + σ` (σ low, k high)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntegerCertificate<F> {
    pub s1: Vec<F>,
    pub f: Vec<F>,
    pub c: Vec<F>,
}

/// Extend a Falcon witness to the Section 5 integer certificate.
pub fn extend_witness<F: OddPrimeTowerSubfield>(
    t: &[F],
    h: &[F],
    s2: &[F],
    config: &FalconParameters,
) -> IntegerCertificate<F> {
    profile!("certificate::extend_witness");

    let n = FALCON_RING_DEGREE;
    let num_signatures = config.num_signatures;
    assert_eq!(t.len(), n);
    assert_eq!(h.len(), num_signatures * n,);
    assert_eq!(s2.len(), num_signatures * n,);

    let plan = NttPlan::new(n, FalconParameters::omega_2n(), FalconParameters::omega_n());

    let extend_sigma = |sigma: usize| {
        let lo = sigma * n;
        let hi = lo + n;
        let h_sigma = &h[lo..hi];
        let s2_sigma = &s2[lo..hi];
        let h_s2 = plan.mul_negacyclic(h_sigma, s2_sigma);
        let s1: Vec<F> = t
            .iter()
            .zip(h_s2.iter())
            .map(|(&ti, &hi)| ti - hi)
            .collect();

        let mut digit_sums = [0i64; L];
        for i in 0..n {
            let d1 = digits_t(s1[i]);
            let d2 = digits_t(s2_sigma[i]);
            for k in 0..L {
                digit_sums[k] += d1[k] as i64 + d2[k] as i64;
            }
        }

        let mut l2 = 0u128;
        let mut pow = 1u128;
        for &sum in &digit_sums {
            l2 += sum as u128 * pow;
            pow *= B as u128;
        }
        assert!(l2 <= S);

        let slack = S - l2;
        let squares = four_squares(slack);
        let mut f = [F::ZERO; 4];
        for z in 0..4 {
            f[z] = F::from_canonical_u64(squares[z]);
            let fd = digits_t(f[z]);
            for k in 0..L {
                digit_sums[k] += fd[k] as i64;
            }
        }

        let mut c = [F::ZERO; L];
        let mut c_in = 0i64;
        for k in 0..L {
            let tmp = digit_sums[k] + c_in - BETA[k] as i64;
            assert_eq!(tmp % (B as i64), 0);
            let c_out = tmp / (B as i64);
            assert!(c_out >= 0 && (c_out as u64) < CARRY_BOUND,);
            c[k] = F::from_canonical_u64(c_out as u64);
            c_in = c_out;
        }
        assert_eq!(c_in, 0,);
        (s1, f, c)
    };

    #[cfg(feature = "parallel")]
    let rows: Vec<_> = {
        use rayon::prelude::*;
        if num_signatures >= 2 {
            (0..num_signatures)
                .into_par_iter()
                .map(extend_sigma)
                .collect()
        } else {
            (0..num_signatures).map(extend_sigma).collect()
        }
    };
    #[cfg(not(feature = "parallel"))]
    let rows: Vec<_> = (0..num_signatures).map(extend_sigma).collect();

    let mut s1 = Vec::with_capacity(num_signatures * n);
    let mut f = vec![F::ZERO; num_signatures * 4];
    let mut c = vec![F::ZERO; L * num_signatures];
    for (sigma, (s1_sigma, f_sigma, c_sigma)) in rows.into_iter().enumerate() {
        s1.extend_from_slice(&s1_sigma);
        f[sigma * 4..sigma * 4 + 4].copy_from_slice(&f_sigma);
        for k in 0..L {
            c[k * num_signatures + sigma] = c_sigma[k];
        }
    }
    IntegerCertificate { s1, f, c }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        falcon::{params::FalconParameters, test_vectors::load_from_test_vectors},
        field::tower::odd_prime::OddPrimeTowerSubfield,
    };

    #[test]
    fn test_valid_witness_extends_to_certificate() {
        let num_signatures = 8;
        let cfg = FalconParameters::new(num_signatures);
        let witness = load_from_test_vectors(num_signatures);
        let h = witness.h.clone();
        let s2 = witness.s1.clone();
        let s0 = witness.s0.clone();
        let cert = extend_witness(&witness.t, &h, &s2, &cfg);
        assert_eq!(cert.s1, s0);
        assert_eq!(cert.f.len(), num_signatures * 4);
        assert_eq!(cert.c.len(), L * num_signatures);
    }

    #[test]
    fn test_carry_recurrence_range_and_terminal_zero() {
        let num_signatures = 8;
        let cfg = FalconParameters::new(num_signatures);
        let witness = load_from_test_vectors(num_signatures);
        let h = witness.h.clone();
        let s2 = witness.s1.clone();
        let cert = extend_witness(&witness.t, &h, &s2, &cfg);
        let n = FALCON_RING_DEGREE;

        for sigma in 0..num_signatures {
            let mut digit_sums = [0i64; L];
            let s_lo = sigma * n;
            for i in 0..n {
                let d1 = digits_t(cert.s1[s_lo + i]);
                let d2 = digits_t(s2[s_lo + i]);
                for k in 0..L {
                    digit_sums[k] += d1[k] as i64 + d2[k] as i64;
                }
            }
            for z in 0..4 {
                let fd = digits_t(cert.f[sigma * 4 + z]);
                for k in 0..L {
                    digit_sums[k] += fd[k] as i64;
                }
            }

            let mut c_in = 0i64;
            for k in 0..L {
                let c_k = cert.c[k * num_signatures + sigma].to_u64() as i64;
                assert!((0..CARRY_BOUND as i64).contains(&c_k));
                assert_eq!(digit_sums[k] + c_in, BETA[k] as i64 + (B as i64) * c_k);
                c_in = c_k;
            }
            assert_eq!(c_in, 0);
        }
    }
}
