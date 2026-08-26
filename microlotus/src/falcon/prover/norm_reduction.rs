use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{batch_invert, tensor_expand},
    },
    falcon::{
        algebra::certificate::digits_t,
        params::{
            B, BETA, FALCON_RING_DEGREE, FalconParameters, L, LOG_L, LOOKUP_TABLE_LOG,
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

/// Prover-side output of `Π_Fal`.
#[derive(Clone, Debug)]
pub(crate) struct NormReductionOutput<K: Field> {
    pub claims: NormReductionClaims<K>,
    pub rho: Vec<K>,
    pub y: [K; LOG_L],
    pub t_y: Vec<K>,
    pub eq_rho: Vec<K>,
}

pub fn prove<F, K>(
    s1: &[F],
    s2: &[F],
    f: &[F],
    c: &[F],
    config: &FalconParameters,
    transcript: &mut ProofTranscript<K>,
) -> NormReductionOutput<K>
where
    F: OddPrimeTowerSubfield,
    K: Field + OddPrimeTowerExtension<F>,
{
    profile!("norm_reduction::prove");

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

    // T_y(a) = Λ(η)^{-1} Σ_k η^k T_k(a).
    let lambda = d0 * d1 * d2;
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
    let eq_y = tensor_expand(&y);

    let n = FALCON_RING_DEGREE;
    let num_signatures = config.num_signatures;
    let n_inv = K::lift(F::from_canonical_u64(n as u64)).invert();
    let four_inv = K::lift(F::from_canonical_u64(4)).invert();

    // v1, v2 average over coefficient index using h_ν.
    // vf averages over the four slack slots; vc is the carry MLE at (ρ, y).
    let sigma_contribution = |sigma: usize| {
        let w_sigma = eq_rho[sigma];
        let w_coeff = w_sigma * n_inv;
        let base = sigma * n;

        let mut v1 = K::ZERO;
        let mut v2 = K::ZERO;
        for i in 0..n {
            v1 += w_coeff * t_y[s1[base + i].to_u64() as usize];
            v2 += w_coeff * t_y[s2[base + i].to_u64() as usize];
        }

        let w_f = w_sigma * four_inv;
        let mut vf = K::ZERO;
        for z in 0..4 {
            vf += w_f * t_y[f[4 * sigma + z].to_u64() as usize];
        }

        let mut c_y = K::ZERO;
        for k in 0..L {
            c_y += eq_y[k] * K::lift(c[k * num_signatures + sigma]);
        }
        (v1, v2, vf, w_sigma * c_y)
    };

    let add = |a: (K, K, K, K), b: (K, K, K, K)| (a.0 + b.0, a.1 + b.1, a.2 + b.2, a.3 + b.3);
    let (v1, v2, vf, vc) = {
        #[cfg(feature = "parallel")]
        {
            use crate::core::utils::PAR_THRESHOLD;
            if num_signatures * n >= PAR_THRESHOLD {
                use rayon::prelude::*;
                (0..num_signatures)
                    .into_par_iter()
                    .map(sigma_contribution)
                    .reduce(|| (K::ZERO, K::ZERO, K::ZERO, K::ZERO), add)
            } else {
                (0..num_signatures)
                    .map(sigma_contribution)
                    .fold((K::ZERO, K::ZERO, K::ZERO, K::ZERO), add)
            }
        }
        #[cfg(not(feature = "parallel"))]
        {
            (0..num_signatures)
                .map(sigma_contribution)
                .fold((K::ZERO, K::ZERO, K::ZERO, K::ZERO), add)
        }
    };

    let claims = NormReductionClaims { v1, v2, vf, vc };

    // Eq. (23)
    let mut beta = K::ZERO;
    let mut pow = K::ONE;
    for &digit in &BETA {
        beta += pow * K::lift(F::from_canonical_u64(digit));
        pow *= eta;
    }
    let n_k = K::lift(F::from_canonical_u64(n as u64));
    let four = K::lift(F::from_canonical_u64(4));
    let b = K::lift(F::from_canonical_u64(B as u64));
    let lhs = lambda * (n_k * (claims.v1 + claims.v2) + four * claims.vf + (eta - b) * claims.vc);
    assert_eq!(lhs, beta, "norm reduction Eq. (23)");

    transcript.absorb_field_elm(claims.v1);
    transcript.absorb_field_elm(claims.v2);
    transcript.absorb_field_elm(claims.vf);
    transcript.absorb_field_elm(claims.vc);

    NormReductionOutput {
        claims,
        rho,
        y,
        t_y,
        eq_rho,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::transcript::ProofTranscript,
        falcon::{
            algebra::certificate::extend_witness, params::FalconParameters,
            test_vectors::load_from_test_vectors, verifier::norm_reduction as verify_norm,
        },
        field::{FalconOddPrimeTower8, falcon::Fp12289},
    };

    type F = Fp12289;
    type K = FalconOddPrimeTower8;

    #[test]
    fn test_prove_verify() {
        let config = FalconParameters::new(8);
        let witness = load_from_test_vectors(8);
        let h = witness.h.clone();
        let s2 = witness.s1.clone();
        let cert = extend_witness(&witness.t, &h, &s2, &config);
        let mut prover_t = ProofTranscript::<K>::new();
        prover_t.absorb_bytes(b"s2-c-f-commits");
        let out = prove(&cert.s1, &s2, &cert.f, &cert.c, &config, &mut prover_t);
        let mut verifier_t = ProofTranscript::<K>::new();
        verifier_t.absorb_bytes(b"s2-c-f-commits");
        let _ = verify_norm::verify::<F, K>(&out.claims, &config, &mut verifier_t);
    }

    #[test]
    #[should_panic]
    fn rejects_mutated_v1() {
        let config = FalconParameters::new(8);
        let witness = load_from_test_vectors(8);
        let h = witness.h.clone();
        let s2 = witness.s1.clone();
        let cert = extend_witness(&witness.t, &h, &s2, &config);
        let mut prover_t = ProofTranscript::<K>::new();
        prover_t.absorb_bytes(b"s2-c-f-commits");
        let mut claims = prove(&cert.s1, &s2, &cert.f, &cert.c, &config, &mut prover_t).claims;
        claims.v1 += K::ONE;
        let mut verifier_t = ProofTranscript::<K>::new();
        verifier_t.absorb_bytes(b"s2-c-f-commits");
        verify_norm::verify::<F, K>(&claims, &config, &mut verifier_t);
    }

    #[cfg(feature = "parallel")]
    #[test]
    fn test_serial_norm_claims_match_parallel() {
        use crate::field::{
            extension_field::ExtensionField, tower::odd_prime::OddPrimeTowerSubfield,
        };
        use rayon::prelude::*;

        for num_signatures in [8, 16, 32] {
            let config = FalconParameters::new(num_signatures);
            let witness = load_from_test_vectors(num_signatures);
            let h = witness.h.clone();
            let s2 = witness.s1.clone();
            let cert = extend_witness(&witness.t, &h, &s2, &config);
            let out = {
                let mut t = ProofTranscript::<K>::new();
                prove(&cert.s1, &s2, &cert.f, &cert.c, &config, &mut t)
            };
            let n = FALCON_RING_DEGREE;
            let n_inv = K::lift(F::from_canonical_u64(n as u64)).invert();
            let four_inv = K::lift(F::from_canonical_u64(4)).invert();
            let eq_y = tensor_expand(&out.y);
            let sigma_contribution = |sigma: usize| {
                let w_sigma = out.eq_rho[sigma];
                let w_coeff = w_sigma * n_inv;
                let base = sigma * n;
                let mut v1 = K::ZERO;
                let mut v2 = K::ZERO;
                for i in 0..n {
                    v1 += w_coeff * out.t_y[cert.s1[base + i].to_u64() as usize];
                    v2 += w_coeff * out.t_y[s2[base + i].to_u64() as usize];
                }
                let w_f = w_sigma * four_inv;
                let mut vf = K::ZERO;
                for z in 0..4 {
                    vf += w_f * out.t_y[cert.f[4 * sigma + z].to_u64() as usize];
                }
                let mut c_y = K::ZERO;
                for k in 0..L {
                    c_y += eq_y[k] * K::lift(cert.c[k * num_signatures + sigma]);
                }
                (v1, v2, vf, w_sigma * c_y)
            };
            let add =
                |a: (K, K, K, K), b: (K, K, K, K)| (a.0 + b.0, a.1 + b.1, a.2 + b.2, a.3 + b.3);
            let serial = (0..num_signatures)
                .map(sigma_contribution)
                .fold((K::ZERO, K::ZERO, K::ZERO, K::ZERO), add);
            let parallel = (0..num_signatures)
                .into_par_iter()
                .map(sigma_contribution)
                .reduce(|| (K::ZERO, K::ZERO, K::ZERO, K::ZERO), add);
            assert_eq!(serial, parallel);
        }
    }
}
