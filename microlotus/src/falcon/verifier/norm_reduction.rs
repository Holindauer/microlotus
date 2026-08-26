use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{batch_invert, tensor_expand},
    },
    falcon::{
        algebra::certificate::digits_t,
        params::{
            B, BETA, FALCON_RING_DEGREE, FalconParameters, LOG_L, LOOKUP_TABLE_LOG,
            LOOKUP_TABLE_ROWS,
        },
        proof::NormReductionClaims,
    },
    field::{
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    profile,
};

/// Returns `(ρ, y, T_y, eq_ρ)` for lookup / range.
pub fn verify<F, K>(
    proof: &NormReductionClaims<K>,
    config: &FalconParameters,
    transcript: &mut ProofTranscript<K>,
) -> (Vec<K>, [K; LOG_L], Vec<K>, Vec<K>)
where
    F: OddPrimeTowerSubfield,
    K: Field + OddPrimeTowerExtension<F>,
{
    profile!("norm_reduction::verify");

    let rho = transcript.squeeze_field_vector(config.mu());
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

    transcript.absorb_field_elm(proof.v1);
    transcript.absorb_field_elm(proof.v2);
    transcript.absorb_field_elm(proof.vf);
    transcript.absorb_field_elm(proof.vc);

    // Eq. (23): Λ(η) (n(v1+v2) + 4 vf + (η − B) vc) = β(η).
    let lambda = d0 * d1 * d2;
    let mut beta = K::ZERO;
    let mut pow = K::ONE;
    for &digit in &BETA {
        beta += pow * K::lift(F::from_canonical_u64(digit));
        pow *= eta;
    }
    let n = K::lift(F::from_canonical_u64(FALCON_RING_DEGREE as u64));
    let four = K::lift(F::from_canonical_u64(4));
    let b = K::lift(F::from_canonical_u64(B as u64));
    let lhs = lambda * (n * (proof.v1 + proof.v2) + four * proof.vf + (eta - b) * proof.vc);
    assert_eq!(lhs, beta, "norm reduction Eq. (23)");

    // T_y(a) = Λ(η)^{-1} Σ_k η^k T_k(a).
    let lambda_inv = lambda.invert();
    let mut t_y = vec![K::ZERO; 1 << LOOKUP_TABLE_LOG];
    for a in 0..LOOKUP_TABLE_ROWS {
        let digits = digits_t(F::from_canonical_u64(a as u64));
        let mut value = K::ZERO;
        let mut eta_pow = K::ONE;
        for digit in digits {
            value += eta_pow * K::lift(F::from_canonical_u64(digit as u64));
            eta_pow *= eta;
        }
        t_y[a] = value * lambda_inv;
    }

    let eq_rho = tensor_expand(&rho);
    (rho, y, t_y, eq_rho)
}
