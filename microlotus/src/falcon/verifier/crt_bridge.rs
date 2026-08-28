use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{eq_r_eval, inner_product, tensor_expand},
    },
    falcon::{
        algebra::crt::{u_r_k_structured, w_psi_structured},
        proof::CrtBridgeProof,
    },
    field::{extension_field::ExtensionField, field::Field},
    pcs::ring_switching::lift_unpacked_mle_coeffs,
    profile,
    sumcheck::sumcheck::{check_round_msg_cubic, check_round_msg_quadratic, deg3_inv6},
};

#[allow(clippy::too_many_arguments)]
pub fn verify<F, K>(
    t: &[F],
    psi_sigma: &[K],
    psi_i: &[K],
    v1_prime: K,
    v2_prime: K,
    omega_2n: K,
    omega_n: K,
    proof: &CrtBridgeProof<K>,
    transcript: &mut ProofTranscript<K>,
) -> (Vec<K>, Vec<K>)
where
    F: Field,
    K: Field + ExtensionField<F>,
{
    profile!("crt_bridge::verify");

    let (nu, mu) = (psi_i.len(), psi_sigma.len());
    assert_eq!(proof.k_rounds.len(), nu,);
    assert_eq!(proof.sigma_rounds.len(), mu,);
    assert_eq!(proof.j_rounds.len(), nu,);

    let n = 1usize << nu;
    let tau = transcript.squeeze_field_elm();
    let t_at_psi_i = inner_product(&tensor_expand(psi_i), &lift_unpacked_mle_coeffs(t));
    let mut running_claim = v2_prime + tau * (t_at_psi_i - v1_prime);

    let mut r_k = Vec::with_capacity(nu);
    let mut r_sigma = Vec::with_capacity(mu);
    let mut r_j = Vec::with_capacity(nu);
    let inv6 = deg3_inv6::<K>();

    // run sumcheck rounds for k
    for g in &proof.k_rounds {
        transcript.absorb_field_vec(g);
        let r = transcript.squeeze_field_elm();
        running_claim = check_round_msg_cubic(g, running_claim, r, inv6);
        r_k.push(r);
    }

    // run sumcheck rounds for sigma
    for g in &proof.sigma_rounds {
        transcript.absorb_field_vec(g);
        let r = transcript.squeeze_field_elm();
        running_claim = check_round_msg_cubic(g, running_claim, r, inv6);
        r_sigma.push(r);
    }

    // absorb v_h and v_crt
    transcript.absorb_field_elm(proof.v_h);
    transcript.absorb_field_elm(proof.v_crt);

    let w = w_psi_structured(psi_i, omega_2n, n);
    let w_at_rk = inner_product(&tensor_expand(&r_k), &w);
    let eq = eq_r_eval(psi_sigma, &r_sigma);
    let one_plus_tau_h = K::ONE + tau * proof.v_h;
    assert_eq!(running_claim, eq * w_at_rk * one_plus_tau_h * proof.v_crt,);

    running_claim = proof.v_crt;
    for g in &proof.j_rounds {
        transcript.absorb_field_vec(g);
        let r = transcript.squeeze_field_elm();
        running_claim = check_round_msg_quadratic(g, running_claim, r);
        r_j.push(r);
    }

    // absorb v_s2
    transcript.absorb_field_elm(proof.v_s2);

    let u = u_r_k_structured(&r_k, omega_2n, omega_n, n);
    let c_eval = inner_product(&tensor_expand(&r_j), &u);
    assert_eq!(running_claim, c_eval * proof.v_s2,);

    let mut s2_point = r_j.clone();
    s2_point.extend(r_sigma.iter().copied());
    let mut h_c_point = r_k.to_vec();
    h_c_point.extend(r_sigma.iter().copied());

    (s2_point, h_c_point)
}
