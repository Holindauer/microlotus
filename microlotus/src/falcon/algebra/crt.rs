//! Section 5.6: CRT bridge (`Π_CRT`) — shared structured formulas.
//!
//! ```text
//! w_ψ(k) = n^{-1} Π_b [(1 - ψ_i[b]) + ψ_i[b] (ω_{2n}^{-(2k+1)})^{2^b}]
//! u_{r_k}(j) = ω_{2n}^j Π_b [(1 - r_k[b]) + r_k[b] (ω_n^j)^{2^b}]
//! ```

use crate::{
    core::utils::tensor_expand,
    falcon::algebra::scale_subfield_sum,
    field::{
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// `Π_b [(1 - r[b]) + r[b] · base^{2^b}]` (LSB-first, matching `tensor_expand`).
#[inline]
fn geometric_eq_product<K: Field>(r: &[K], mut base: K) -> K {
    let mut acc = K::ONE;
    for &rb in r {
        acc *= (K::ONE - rb) + rb * base;
        base = base * base;
    }
    acc
}

/// Structured `w_ψ(k)` from the inverse-CRT product formula.
pub fn w_psi_structured<K: Field>(psi_i: &[K], omega_2n: K, n: usize) -> Vec<K> {
    debug_assert!(n.is_power_of_two() && n > 0);
    let mut n_field = K::ONE;
    for _ in 0..n.trailing_zeros() {
        n_field = n_field + n_field;
    }
    let n_inv = n_field.invert();
    let omega_2n_inv = omega_2n.invert();
    let omega_n_inv = omega_2n_inv * omega_2n_inv;
    let mut r = omega_2n_inv;
    let mut w = vec![K::ZERO; n];
    for slot in &mut w {
        *slot = n_inv * geometric_eq_product(psi_i, r);
        r *= omega_n_inv;
    }
    w
}

/// Structured `u_{r_k}(j)` from the CRT product formula.
pub fn u_r_k_structured<K: Field>(r_k: &[K], omega_2n: K, omega_n: K, n: usize) -> Vec<K> {
    let mut twist = K::ONE;
    let mut omega_n_j = K::ONE;
    let mut u = vec![K::ZERO; n];
    for slot in &mut u {
        *slot = twist * geometric_eq_product(r_k, omega_n_j);
        twist *= omega_2n;
        omega_n_j *= omega_n;
    }
    u
}

/// Mixed-field `s2(r_σ, j)`: fold base-field `s2` into `n` extension values.
pub fn s2_at_r_sigma_mixed<F, K>(s2: &[F], r_sigma: &[K], n: usize) -> Vec<K>
where
    F: OddPrimeTowerSubfield,
    K: Field + OddPrimeTowerExtension<F>,
{
    debug_assert_eq!(s2.len() % n, 0);
    let eq = tensor_expand(r_sigma);
    let n_sig = s2.len() / n;
    debug_assert_eq!(eq.len(), n_sig);
    let eval_j = |j: usize| {
        scale_subfield_sum(
            (0..n_sig)
                .map(|sigma| (eq[sigma], s2[sigma * n + j]))
                .filter(|(w, _)| !w.is_zero()),
        )
    };
    #[cfg(feature = "parallel")]
    {
        (0..n).into_par_iter().with_min_len(8).map(eval_j).collect()
    }
    #[cfg(not(feature = "parallel"))]
    {
        (0..n).map(eval_j).collect()
    }
}
