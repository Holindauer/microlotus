//! Section 5.4 `Π_Fal` challenge derivation, shared by prover and verifier.
//!
//! Both sides squeeze the same challenges from the transcript and derive the
//! same compressed lookup table, so the logic lives here once. The transcript
//! interaction is exactly: squeeze `ρ` (`μ` elements), then squeeze `u`.
//! Absorbing the claims `v1, v2, vf, vc` stays with the callers, since prover
//! and verifier absorb them at different points relative to the Eq. (23) check.

use crate::{
    core::{transcript::ProofTranscript, utils::batch_invert},
    falcon::{
        algebra::certificate::digits_t,
        params::{B, BETA, FALCON_RING_DEGREE, LOG_L, LOOKUP_TABLE_LOG, LOOKUP_TABLE_ROWS},
        proof::NormReductionClaims,
    },
    field::{
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
};

/// Fiat–Shamir challenges of the norm reduction and the values derived from them.
///
/// ```text
/// η = φ(u)                       (exceptional roots of Λ map to 0)
/// y_j = η^{2^j} / (1 + η^{2^j})  for j < LOG_L
/// Λ = Π_j (1 + η^{2^j})
/// β(η) = Σ_k β_k η^k
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NormChallenges<K> {
    pub rho: Vec<K>,
    pub eta: K,
    pub y: [K; LOG_L],
    pub lambda: K,
    pub beta_eta: K,
}

impl<K: Field> NormChallenges<K> {
    /// Squeezes `ρ` (`mu` elements) then `u`, and derives `η, y, Λ, β(η)`.
    pub fn derive<F>(transcript: &mut ProofTranscript<K>, mu: usize) -> Self
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        let rho = transcript.squeeze_field_vector(mu);
        let u = transcript.squeeze_field_elm();

        let u2 = u * u;
        let u4 = u2 * u2;
        let lambda_u = (K::ONE + u) * (K::ONE + u2) * (K::ONE + u4);
        // η = φ(u): exceptional roots of Λ are mapped to 0.
        let eta = if lambda_u.is_zero() { K::ZERO } else { u };

        // y_j = η^{2^j} / (1 + η^{2^j}).
        let eta2 = eta * eta;
        let eta4 = eta2 * eta2;
        let d0 = K::ONE + eta;
        let d1 = K::ONE + eta2;
        let d2 = K::ONE + eta4;
        assert!(!d0.is_zero());
        assert!(!d1.is_zero());
        assert!(!d2.is_zero());
        let inv = batch_invert(&[d0, d1, d2]);
        let y = [eta * inv[0], eta2 * inv[1], eta4 * inv[2]];

        let lambda = d0 * d1 * d2;

        let mut beta_eta = K::ZERO;
        let mut pow = K::ONE;
        for &digit in &BETA {
            beta_eta += pow.scale_subfield(F::from_canonical_u64(digit));
            pow *= eta;
        }

        Self {
            rho,
            eta,
            y,
            lambda,
            beta_eta,
        }
    }

    /// Eq. (23): `Λ(η) (n(v1 + v2) + 4 vf + (η − B) vc) = β(η)`.
    pub fn check_eq23<F>(&self, claims: &NormReductionClaims<K>)
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        let n = F::from_canonical_u64(FALCON_RING_DEGREE as u64);
        let four = F::from_canonical_u64(4);
        let b = K::lift(F::from_canonical_u64(B as u64));
        let inner = (claims.v1 + claims.v2).scale_subfield(n)
            + claims.vf.scale_subfield(four)
            + (self.eta - b) * claims.vc;
        assert_eq!(
            self.lambda * inner,
            self.beta_eta,
            "norm reduction Eq. (23)"
        );
    }
}

/// `T_y(a) = Λ(η)^{-1} Σ_k η^k T_k(a)`, padded to `2^LOOKUP_TABLE_LOG` rows.
pub fn compressed_table<F, K>(eta: K, lambda: K) -> Vec<K>
where
    F: OddPrimeTowerSubfield,
    K: Field + OddPrimeTowerExtension<F>,
{
    let lambda_inv = lambda.invert();
    let mut t_y = vec![K::ZERO; 1 << LOOKUP_TABLE_LOG];
    for (a, slot) in t_y.iter_mut().enumerate().take(LOOKUP_TABLE_ROWS) {
        let digits = digits_t(F::from_canonical_u64(a as u64));
        let mut value = K::ZERO;
        let mut eta_pow = K::ONE;
        for digit in digits {
            value += eta_pow.scale_subfield(F::from_canonical_u64(digit as u64));
            eta_pow *= eta;
        }
        *slot = value * lambda_inv;
    }
    t_y
}
