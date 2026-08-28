use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{inner_product, tensor_expand},
    },
    falcon::{
        algebra::{
            norm::{NormChallenges, compressed_table},
            scale_subfield_sum,
        },
        params::{FALCON_RING_DEGREE, FalconParameters, L, LOG_L, LOOKUP_TABLE_LOG},
        proof::NormReductionClaims,
    },
    field::{
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    profile,
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// Prover-side output of `Π_Fal`.
///
/// The `Y` pushforwards depend only on `ρ` (and the fixed `h_ν`/`h_2` averaging
/// points), so they are built here once and reused as both the source of
/// `v1, v2, vf` and the LogUp* witnesses in `lookup_reduction`.
#[derive(Clone, Debug)]
pub(crate) struct NormReductionOutput<K: Field> {
    pub claims: NormReductionClaims<K>,
    pub rho: Vec<K>,
    pub y: [K; LOG_L],
    pub t_y: Vec<K>,
    pub eq_rho: Vec<K>,
    pub y1: Vec<K>,
    pub y2: Vec<K>,
    pub yf: Vec<K>,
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

    let challenges = NormChallenges::derive::<F>(transcript, config.mu());
    let NormChallenges {
        rho,
        eta,
        y,
        lambda,
        ..
    } = challenges.clone();

    let t_y = compressed_table::<F, K>(eta, lambda);
    let eq_rho = tensor_expand(&rho);
    let eq_y = tensor_expand(&y);

    let n = FALCON_RING_DEGREE;
    let num_signatures = config.num_signatures;
    debug_assert_eq!(s1.len(), num_signatures * n);
    debug_assert_eq!(s2.len(), num_signatures * n);
    debug_assert_eq!(f.len(), 4 * num_signatures);
    debug_assert_eq!(c.len(), L * num_signatures);

    // v1, v2 average over the coefficient index using h_ν, and vf over the four
    // slack slots; those averaging weights are exactly the pushforward weights,
    // so `v_b = ⟨Y_b, T_y⟩` and the Y's are what `lookup_reduction` commits to.
    let (y1, y2, yf) = pushforwards(s1, s2, f, &eq_rho, config);
    let v1 = inner_product(&y1, &t_y);
    let v2 = inner_product(&y2, &t_y);
    let vf = inner_product(&yf, &t_y);

    // vc is the carry MLE at (ρ, y); `c` is laid out with σ low, k high.
    let vc = scale_subfield_sum(
        (0..num_signatures)
            .flat_map(|sigma| {
                let (eq_rho, eq_y) = (&eq_rho, &eq_y);
                (0..L).map(move |k| (eq_rho[sigma] * eq_y[k], c[k * num_signatures + sigma]))
            })
            .filter(|(w, _)| !w.is_zero()),
    );

    let claims = NormReductionClaims { v1, v2, vf, vc };

    challenges.check_eq23::<F>(&claims);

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
        y1,
        y2,
        yf,
    }
}

/// `Y1, Y2, Yf` pushforwards over the `2^LOOKUP_TABLE_LOG` lookup domain.
///
/// `Y1[a] = Σ_{σ,i : s1_{σ,i}=a} eq_ρ(σ)/n`, likewise `Y2`; `Yf[a]` sums
/// `eq_ρ(σ)/4` over the four slack slots.
fn pushforwards<F, K>(
    s1: &[F],
    s2: &[F],
    f: &[F],
    eq_rho: &[K],
    config: &FalconParameters,
) -> (Vec<K>, Vec<K>, Vec<K>)
where
    F: OddPrimeTowerSubfield,
    K: Field + OddPrimeTowerExtension<F>,
{
    profile!("norm_reduction::pushforwards");

    let n = FALCON_RING_DEGREE;
    let table_len = 1usize << LOOKUP_TABLE_LOG;
    let n_rho = config.num_signatures;
    let n_inv = K::lift(F::from_canonical_u64(n as u64)).invert();
    let four_inv = K::lift(F::from_canonical_u64(4)).invert();

    let add_sigma = |sigma: usize, y1: &mut [K], y2: &mut [K], yf: &mut [K]| {
        let w_sigma = eq_rho[sigma];
        if w_sigma.is_zero() {
            return;
        }
        let w_coeff = w_sigma * n_inv;
        let base = sigma * n;
        for i in 0..n {
            y1[s1[base + i].to_u64() as usize] += w_coeff;
            y2[s2[base + i].to_u64() as usize] += w_coeff;
        }
        let w_f = w_sigma * four_inv;
        for z in 0..4 {
            yf[f[4 * sigma + z].to_u64() as usize] += w_f;
        }
    };

    let empty = || {
        (
            vec![K::ZERO; table_len],
            vec![K::ZERO; table_len],
            vec![K::ZERO; table_len],
        )
    };

    #[cfg(feature = "parallel")]
    {
        use crate::core::utils::PAR_THRESHOLD;
        if n_rho * n >= PAR_THRESHOLD {
            return (0..n_rho)
                .into_par_iter()
                .fold(empty, |(mut y1, mut y2, mut yf), sigma| {
                    add_sigma(sigma, &mut y1, &mut y2, &mut yf);
                    (y1, y2, yf)
                })
                .reduce(empty, |(mut a1, mut a2, mut af), (b1, b2, bf)| {
                    for (dst, src) in a1.iter_mut().zip(b1) {
                        *dst += src;
                    }
                    for (dst, src) in a2.iter_mut().zip(b2) {
                        *dst += src;
                    }
                    for (dst, src) in af.iter_mut().zip(bf) {
                        *dst += src;
                    }
                    (a1, a2, af)
                });
        }
    }

    let (mut y1, mut y2, mut yf) = empty();
    for sigma in 0..n_rho {
        add_sigma(sigma, &mut y1, &mut y2, &mut yf);
    }
    (y1, y2, yf)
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

    /// `(v1, v2, vf, vc)` the pre-Step-5 way: one direct pass over the witness
    /// accumulating `eq_ρ(σ)·T_y[witness]`, with no pushforward in between.
    fn direct_claims(
        out: &NormReductionOutput<K>,
        s1: &[F],
        s2: &[F],
        f: &[F],
        c: &[F],
        num_signatures: usize,
    ) -> (K, K, K, K) {
        use crate::field::{
            extension_field::ExtensionField, tower::odd_prime::OddPrimeTowerSubfield,
        };
        let n = FALCON_RING_DEGREE;
        let n_inv = K::lift(F::from_canonical_u64(n as u64)).invert();
        let four_inv = K::lift(F::from_canonical_u64(4)).invert();
        let eq_y = tensor_expand(&out.y);
        let (mut v1, mut v2, mut vf, mut vc) = (K::ZERO, K::ZERO, K::ZERO, K::ZERO);
        for sigma in 0..num_signatures {
            let w_sigma = out.eq_rho[sigma];
            let w_coeff = w_sigma * n_inv;
            let base = sigma * n;
            for i in 0..n {
                v1 += w_coeff * out.t_y[s1[base + i].to_u64() as usize];
                v2 += w_coeff * out.t_y[s2[base + i].to_u64() as usize];
            }
            let w_f = w_sigma * four_inv;
            for z in 0..4 {
                vf += w_f * out.t_y[f[4 * sigma + z].to_u64() as usize];
            }
            let mut c_y = K::ZERO;
            for k in 0..L {
                c_y += eq_y[k] * K::lift(c[k * num_signatures + sigma]);
            }
            vc += w_sigma * c_y;
        }
        (v1, v2, vf, vc)
    }

    #[test]
    fn test_pushforward_claims_match_direct_computation() {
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
            let (v1, v2, vf, vc) =
                direct_claims(&out, &cert.s1, &s2, &cert.f, &cert.c, num_signatures);
            assert_eq!(out.claims.v1, v1, "v1 (N={num_signatures})");
            assert_eq!(out.claims.v2, v2, "v2 (N={num_signatures})");
            assert_eq!(out.claims.vf, vf, "vf (N={num_signatures})");
            assert_eq!(out.claims.vc, vc, "vc (N={num_signatures})");

            // The Y's on the output are what `lookup_reduction` commits to.
            assert_eq!(out.claims.v1, inner_product(&out.y1, &out.t_y));
            assert_eq!(out.claims.v2, inner_product(&out.y2, &out.t_y));
            assert_eq!(out.claims.vf, inner_product(&out.yf, &out.t_y));
        }
    }
}
