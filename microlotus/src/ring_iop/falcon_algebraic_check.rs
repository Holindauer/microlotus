use crate::{
    core::{
        transcript::{ProverTranscript, VerifierTranscript},
        utils::{Error, fold_mle_high_to_low, fold_mle_low_to_high, inner_product, tensor_expand},
    },
    field::{extension_field::ExtensionField, field::Field},
    iopp::{merkle_tree::MerkleTree, rfc_prebuilt_table::RandomFoldableCode},
    pcs::{
        microlotus::{Microlotus, verify_microlotus_non_interactive},
        pcs::PCSProver,
        ring_switching::{lift_unpacked_mle_coeffs, pack_mle, unlift_mle_coeffs},
    },
    sumcheck::sumcheck::check_round_msg_consistency_deg_generic,
};
use std::marker::PhantomData;

/// An IOP for proving aggregation of the Falcon algebraic check from l2-norm check terminal claim.
///
/// Let there be N=2^mu signatures, and ring degree n=2^nu. This IOP is intended to be used in the
/// context of a derandomized multi-signature aggregation context, as such there is no salt r included
/// in the message hash t. This means that every signer will have the same target message hash, however
/// they will all have sampled seperate private bases of the lattice (f, g), and thus will have
/// different public keys h = g/f.
///
/// The indexer variables are sigma \in [N] and k \in [n].
///
/// The falcon signature algebraic check is:
///
/// ```text
/// s0 + s1 * h = t
/// ```
///
/// Where t is the shared message hash, (s0, s1) is the signature, and h is the public key.
///
/// The l2 norm check will return sumcheck claims
///
/// ```text
/// rho0 \in K^mu,
/// rho1 \in K^nu
/// v0 = s0(rho0, rho1)
/// v1 = s1(rho0, rho1)
/// ```
///
/// The sumcheck statement below is degree 3 in the k variables, and degree 3 in the sigma variables,
/// degree 2 in the i variables.
///
/// ```text
/// w + tau * v1 = sum_{sigma,k} eq(rho0,sigma) * C_inv(rho1,k) * (tau + h_c[sigma,k]) * s1_c[sigma,k]
///              = sum_{sigma,k,i} eq(rho0,sigma) * C_inv(rho1,k) * (tau + h_c[sigma,k]) * C(k,i) * s1(sigma,i)
/// ```
///
/// where s1_c(sigma,k) = sum_i C(k,i) * s1(sigma,i), and w = t(rho1) - v0.
///
/// The prover provides an oracle for the s1 mle table. At the end of the IOP, the verifier queries the
/// s1 MLE table, and directly queries the t and C polynomials. Note there is only one t.
#[allow(non_snake_case)]
pub struct FalconAlgebraicCheckIOP<F: Field, K: ExtensionField<F>, MT: MerkleTree> {
    nu: usize,
    mu: usize,
    t: Vec<F>,
    rho0: Vec<K>,
    rho1: Vec<K>,
    v0: K,
    v1: K,
    s1_pcs: Option<Microlotus<F, K, MT>>,
    _phantom: PhantomData<(F, K, MT)>,
}

#[allow(non_snake_case)]
impl<F: Field, K: ExtensionField<F>, MT: MerkleTree> FalconAlgebraicCheckIOP<F, K, MT> {
    /// Constructs the FalconAlgebraicCheckIOP struct for the given parameters.
    pub fn new(n: usize, N: usize, t: Vec<F>, rho0: Vec<K>, rho1: Vec<K>, v0: K, v1: K) -> Self {
        Self {
            nu: n.ilog2() as usize,
            mu: N.ilog2() as usize,
            t,
            rho0,
            rho1,
            v0,
            v1,
            s1_pcs: None,
            _phantom: PhantomData,
        }
    }

    /// Commits to the packed s1 MLE table using Microlotus PCS. The s1 mle contains N values
    /// s1_sigma each of size n. The coefficients of s1 are natrually over F, but are expected
    /// to be provided in their packed form (where [K : F] = 2^kappa F elements are packed into
    /// a single K element). Microlotus PCS is used to then open the s1 MLE over F at an extension
    /// field point K^{mu + nu} determined over the course of the sumcheck.
    pub fn commit(
        &mut self,
        s1_packed: &Vec<K>,
        inv_log_rate: usize,
        num_fri_queries: usize,
        target_oracle_skip_arity: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        // get packed, unpacked sizes
        let packed_log_n = s1_packed.len().ilog2() as usize;
        let unpacked_log_n = packed_log_n + K::LOG_DEGREE;

        // initialized PCS object
        let mut pcs = Microlotus::<F, K, MT>::new(
            unpacked_log_n,
            inv_log_rate,
            num_fri_queries,
            target_oracle_skip_arity,
        );

        // commit to the packed MLE table
        pcs.commit(s1_packed, encoding_scheme, transcript)?;
        self.s1_pcs = Some(pcs);

        Ok(())
    }

    /// Runs the Falcon algbraic check IOP
    ///
    /// Assumes the prover has already committed to the s1 mle table
    pub fn prove(
        &mut self,
        h_c: &[K],
        s1_c: &[K],
        c_matrix: &[K],
        c_inv: &[K],
        s1_original: &[K],
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        // sample batching scalar tau
        let tau = transcript.sample_field_elm();
        let w = compute_shared_target_w(&self.t, &self.rho1, self.v0);
        let sc_claim = w + tau * self.v1;
        let mut running_claim = sc_claim;

        // make mutable mle tables for sumcheck folding
        let mut eq_rho0 = tensor_expand(&self.rho0);
        let mut c_inv_rho1 = partial_eval_c_inv_rho1(&self.rho1, c_inv, 1 << self.nu);
        let mut h_c = h_c.to_vec();
        let mut s1_c = s1_c.to_vec();

        // sumcheck folding challenges
        let mut r_k = Vec::with_capacity(self.nu);
        let mut r_sigma = Vec::with_capacity(self.mu);
        let mut r_i = Vec::with_capacity(self.nu);

        // first k sumcheck rounds
        for k in 0..self.nu {
            // compute round msg
            let g = falcon_crt_k_round_msg_deg_3(
                c_inv_rho1.len(),
                1 << self.mu,
                &eq_rho0,
                &c_inv_rho1,
                &h_c,
                &s1_c,
                tau,
            )?;

            // bind round msg to the fiat-shamir state
            transcript.write_field_vec(&g);
            // sample folding challenge
            r_k.push(transcript.sample_field_elm());

            // determine next round claim (& sanity check the consistency on the prover side)
            running_claim = check_round_msg_consistency_deg_generic(&g, running_claim, r_k[k]);

            // bind next k MLE variables
            fold_mle_low_to_high(&mut c_inv_rho1, r_k[k]);
            fold_mle_low_to_high(&mut h_c, r_k[k]);
            fold_mle_low_to_high(&mut s1_c, r_k[k]);
        }

        // At this point, we have already bound the k variables, so C_inv(rho_1, .) is now a constant.
        let c_inv_scalar = c_inv_rho1[0];

        // next sigma sumcheck rounds
        for sigma in 0..self.mu {
            // compute round msg
            let g = falcon_crt_sigma_round_msg_deg_3(
                eq_rho0.len(),
                c_inv_scalar,
                &eq_rho0,
                &h_c,
                &s1_c,
                tau,
            )?;

            // bind round msg to the fiat-shamir state
            transcript.write_field_vec(&g);

            // sample folding challenge
            r_sigma.push(transcript.sample_field_elm());

            // determine next round claim (& sanity check the consistency on the prover side)
            running_claim =
                check_round_msg_consistency_deg_generic(&g, running_claim, r_sigma[sigma]);

            // bind next MLE sigma variable
            fold_mle_low_to_high(&mut eq_rho0, r_sigma[sigma]);
            fold_mle_low_to_high(&mut h_c, r_sigma[sigma]);
            fold_mle_low_to_high(&mut s1_c, r_sigma[sigma]);
        }

        let eq_scalar = eq_rho0[0];
        let h_eval = h_c[0];
        let common = eq_scalar * c_inv_scalar * (tau + h_eval);
        assert_eq!(running_claim, common * s1_c[0]);

        // Up to this point, we have been folding the CRT domain h MLE table. However,
        // at this point, we need to fold the CRT matrix MLE and the s1 MLE in the i
        // variable. For this, we must build the partially evlualated MLEs of both
        // at the challenge points up to now.
        let (mut c_i, mut s1_i) =
            falcon_crt_rebuild_coeff_tables(c_matrix, s1_original, &r_k, &r_sigma);

        // last i sumcheck rounds
        for i in 0..self.nu {
            // compute round msg
            let g = falcon_i_round_msg_deg_2(&c_i, &s1_i, common)?;

            // bind round msg to the fiat-shamir state
            transcript.write_field_vec(&g);

            // sample folding challenge
            r_i.push(transcript.sample_field_elm());

            // determine next round claim (& sanity check the consistency on the prover side)
            running_claim = check_round_msg_consistency_deg_generic(&g, running_claim, r_i[i]);

            // bind next MLE variables
            fold_mle_low_to_high(&mut c_i, r_i[i]);
            fold_mle_low_to_high(&mut s1_i, r_i[i]);
        }

        let c_eval = c_i[0];
        let s1_eval = s1_i[0];
        assert_eq!(running_claim, common * c_eval * s1_eval);

        // build eval pt
        let mut pcs_eval_point = r_i.clone();
        pcs_eval_point.extend(r_sigma.iter().cloned());

        // Prove the opening of the s1 MLE using Microlotus PCS
        let mut pcs = self.s1_pcs.take().unwrap();
        pcs.set_eval_claim(s1_eval);
        pcs.set_eval_point(pcs_eval_point);
        pcs.set_mle(pack_mle(&unlift_mle_coeffs(s1_original)));
        pcs.prove(encoding_scheme, transcript)?;

        Ok(())
    }

    /// Verifies the Falcon algebraic check IOP proof stored in the transcrip
    pub fn verify(
        nu: usize,
        mu: usize,
        t: &[F],
        rho0: Vec<K>,
        rho1: Vec<K>,
        h_c: &[K],
        c_matrix: &[K],
        c_inv: &[K],
        v0: K,
        v1: K,
        encoding_scheme: &RandomFoldableCode<K>,
        target_oracle_skip_arity: usize,
        num_fri_queries: usize,
        transcript: &mut VerifierTranscript<K>,
    ) -> Result<(), Error> {
        // read commitment to the s1 MLE table
        let s1_commitment = Microlotus::<F, K, MT>::read_commitment(transcript)?;

        // sample batching scalar tau
        let tau = transcript.sample_field_elm();

        let w = compute_shared_target_w(t, &rho1, v0);
        let mut running_claim = w + tau * v1;

        let mut r_k = Vec::with_capacity(nu);
        let mut r_sigma = Vec::with_capacity(mu);
        let mut r_i = Vec::with_capacity(nu);

        // verify sumcheck rounds
        for _k in 0..nu {
            let g = transcript.read_field_vec();
            let r = transcript.sample_field_elm();
            running_claim = check_round_msg_consistency_deg_generic(&g, running_claim, r);
            r_k.push(r);
        }
        for _sigma in 0..mu {
            let g = transcript.read_field_vec();
            let r = transcript.sample_field_elm();
            running_claim = check_round_msg_consistency_deg_generic(&g, running_claim, r);
            r_sigma.push(r);
        }
        for _i in 0..nu {
            let g = transcript.read_field_vec();
            let r = transcript.sample_field_elm();
            running_claim = check_round_msg_consistency_deg_generic(&g, running_claim, r);
            r_i.push(r);
        }

        let c_inv_rho1 = partial_eval_c_inv_rho1(&rho1, c_inv, 1 << nu);
        let c_inv_scalar = inner_product(&tensor_expand(&r_k), &c_inv_rho1);
        let eq_scalar = inner_product(&tensor_expand(&r_sigma), &tensor_expand(&rho0));
        let mut h_eval_point = r_k.clone();
        h_eval_point.extend(r_sigma.iter().cloned());
        let h_eval = inner_product(&tensor_expand(&h_eval_point), h_c);
        let common = eq_scalar * c_inv_scalar * (tau + h_eval);

        let (c_i, _) = falcon_crt_rebuild_c_i(c_matrix, &r_k);
        let c_eval = inner_product(&tensor_expand(&r_i), &c_i);

        let (verified_claim, verified_point, _) = verify_microlotus_non_interactive::<F, K, MT>(
            s1_commitment,
            transcript,
            encoding_scheme,
            target_oracle_skip_arity,
            num_fri_queries,
        )?;

        let mut expected_point = r_i.clone();
        expected_point.extend(r_sigma.iter().cloned());

        if verified_point != expected_point {
            return Err("falcon algebraic check: s1 eval point mismatch".into());
        }
        if running_claim != common * c_eval * verified_claim {
            return Err("falcon algebraic check: final sumcheck claim mismatch".into());
        }

        Ok(())
    }
}

pub fn compute_shared_target_w<F: Field, K: ExtensionField<F>>(t: &[F], rho1: &[K], v0: K) -> K {
    let t_lift = lift_unpacked_mle_coeffs(t);
    let eq_rho1 = tensor_expand(rho1);
    inner_product(&eq_rho1, &t_lift) - v0
}

#[inline(always)]
pub fn falcon_i_round_msg_deg_2<F: Field>(
    c_i: &[F],
    s1_i: &[F],
    common: F,
) -> Result<Vec<F>, Error> {
    let i_half = c_i.len() >> 1;

    let two = F::ONE + F::ONE;

    let (mut g_at_0, mut g_at_1, mut g_at_2) = (F::ZERO, F::ZERO, F::ZERO);

    for j in 0..i_half {
        let i_lo = j << 1;
        let i_hi = (j << 1) | 1;

        let c_lo = c_i[i_lo];
        let c_hi = c_i[i_hi];
        let d_c = c_hi - c_lo;

        let s_lo = s1_i[i_lo];
        let s_hi = s1_i[i_hi];
        let d_s = s_hi - s_lo;

        let c_at_0 = c_lo;
        let c_at_1 = c_hi;
        let c_at_2 = c_lo + two * d_c;

        let s_at_0 = s_lo;
        let s_at_1 = s_hi;
        let s_at_2 = s_lo + two * d_s;

        g_at_0 += common * c_at_0 * s_at_0;
        g_at_1 += common * c_at_1 * s_at_1;
        g_at_2 += common * c_at_2 * s_at_2;
    }

    Ok(vec![g_at_0, g_at_1, g_at_2])
}

/// Round message for folding `k` in
/// `eq_rho0(sigma) * C_inv_rho1(k) * (tau + h_c[sigma,k]) * s1_c[sigma,k]`
/// with tables `h_c`, `s1_c` in layout `sigma * k_len + k`.
#[inline(always)]
pub fn falcon_crt_k_round_msg_deg_3<F: Field>(
    k_len: usize,
    sigma_len: usize,
    eq_rho0: &[F],
    c_inv_cur: &[F],
    h_c: &[F],
    s1_c: &[F],
    tau: F,
) -> Result<Vec<F>, Error> {
    let k_half = k_len >> 1;

    let two = F::ONE + F::ONE;
    let three = two + F::ONE;

    let (mut g_at_0, mut g_at_1, mut g_at_2, mut g_at_3) = (F::ZERO, F::ZERO, F::ZERO, F::ZERO);

    for sigma in 0..sigma_len {
        let eq = eq_rho0[sigma];

        for j in 0..k_half {
            let k_lo = j << 1;
            let k_hi = (j << 1) | 1;

            let idx_lo = sigma * k_len + k_lo;
            let idx_hi = sigma * k_len + k_hi;

            let c_inv_lo = c_inv_cur[k_lo];
            let c_inv_hi = c_inv_cur[k_hi];
            let d_c_inv = c_inv_hi - c_inv_lo;

            let c_inv_at_0 = c_inv_lo;
            let c_inv_at_1 = c_inv_hi;
            let c_inv_at_2 = c_inv_lo + two * d_c_inv;
            let c_inv_at_3 = c_inv_lo + three * d_c_inv;

            let h_lo = h_c[idx_lo];
            let h_hi = h_c[idx_hi];
            let d_h = h_hi - h_lo;

            let h_at_0 = h_lo;
            let h_at_1 = h_hi;
            let h_at_2 = h_lo + two * d_h;
            let h_at_3 = h_lo + three * d_h;

            let th_0 = tau + h_at_0;
            let th_1 = tau + h_at_1;
            let th_2 = tau + h_at_2;
            let th_3 = tau + h_at_3;

            let s_lo = s1_c[idx_lo];
            let s_hi = s1_c[idx_hi];
            let d_s = s_hi - s_lo;

            let s_at_0 = s_lo;
            let s_at_1 = s_hi;
            let s_at_2 = s_lo + two * d_s;
            let s_at_3 = s_lo + three * d_s;

            g_at_0 += eq * c_inv_at_0 * th_0 * s_at_0;
            g_at_1 += eq * c_inv_at_1 * th_1 * s_at_1;
            g_at_2 += eq * c_inv_at_2 * th_2 * s_at_2;
            g_at_3 += eq * c_inv_at_3 * th_3 * s_at_3;
        }
    }

    Ok(vec![g_at_0, g_at_1, g_at_2, g_at_3])
}

/// Round message for folding `sigma` after all `k` variables are folded.
#[inline(always)]
pub fn falcon_crt_sigma_round_msg_deg_3<F: Field>(
    sigma_len: usize,
    c_inv_scalar: F,
    eq_rho0: &[F],
    h_c: &[F],
    s1_c: &[F],
    tau: F,
) -> Result<Vec<F>, Error> {
    let sigma_half = sigma_len >> 1;

    let two = F::ONE + F::ONE;
    let three = two + F::ONE;

    let (mut g_at_0, mut g_at_1, mut g_at_2, mut g_at_3) = (F::ZERO, F::ZERO, F::ZERO, F::ZERO);

    for j in 0..sigma_half {
        let sigma_lo = j << 1;
        let sigma_hi = (j << 1) | 1;

        let eq_lo = eq_rho0[sigma_lo];
        let eq_hi = eq_rho0[sigma_hi];
        let d_eq = eq_hi - eq_lo;

        let eq_at_0 = eq_lo;
        let eq_at_1 = eq_hi;
        let eq_at_2 = eq_lo + two * d_eq;
        let eq_at_3 = eq_lo + three * d_eq;

        let h_lo = h_c[sigma_lo];
        let h_hi = h_c[sigma_hi];
        let d_h = h_hi - h_lo;

        let h_at_0 = h_lo;
        let h_at_1 = h_hi;
        let h_at_2 = h_lo + two * d_h;
        let h_at_3 = h_lo + three * d_h;

        let th_0 = tau + h_at_0;
        let th_1 = tau + h_at_1;
        let th_2 = tau + h_at_2;
        let th_3 = tau + h_at_3;

        let s_lo = s1_c[sigma_lo];
        let s_hi = s1_c[sigma_hi];
        let d_s = s_hi - s_lo;

        let s_at_0 = s_lo;
        let s_at_1 = s_hi;
        let s_at_2 = s_lo + two * d_s;
        let s_at_3 = s_lo + three * d_s;

        g_at_0 += c_inv_scalar * eq_at_0 * th_0 * s_at_0;
        g_at_1 += c_inv_scalar * eq_at_1 * th_1 * s_at_1;
        g_at_2 += c_inv_scalar * eq_at_2 * th_2 * s_at_2;
        g_at_3 += c_inv_scalar * eq_at_3 * th_3 * s_at_3;
    }

    Ok(vec![g_at_0, g_at_1, g_at_2, g_at_3])
}

/// Rebuild `C(r_k, i)` from `C[k * n + i]` (k high, i low).
pub fn falcon_crt_rebuild_c_i<F: Field>(c_matrix: &[F], r_k: &[F]) -> (Vec<F>, ()) {
    let mut c_i = c_matrix.to_vec();
    for &r in r_k.iter().rev() {
        fold_mle_high_to_low(&mut c_i, r);
    }
    (c_i, ())
}

/// After CRT-domain `k`/`sigma` sumcheck, rebuild length-`n` coefficient tables for `i` rounds.
///
/// `c_matrix` is `C[k * n + i]` (k high, i low); returned `c_i` is `C(r_k, i)`.
/// `s1_flat` is `s1[sigma * n + i]` (sigma high, i low); returned `s1_i` is `s1(r_sigma, i)`.
pub fn falcon_crt_rebuild_coeff_tables<F: Field>(
    c_matrix: &[F],
    s1_flat: &[F],
    r_k: &[F],
    r_sigma: &[F],
) -> (Vec<F>, Vec<F>) {
    let (c_i, ()) = falcon_crt_rebuild_c_i(c_matrix, r_k);
    let mut s1_i = s1_flat.to_vec();
    for &r in r_sigma.iter().rev() {
        fold_mle_high_to_low(&mut s1_i, r);
    }
    (c_i, s1_i)
}

/// Partial evaluation `C_inv(rho1, k) = sum_ell eq(rho1, ell) * C_inv(ell, k)`.
pub fn partial_eval_c_inv_rho1<F: Field>(rho1: &[F], c_inv: &[F], n: usize) -> Vec<F> {
    let eq_rho1 = tensor_expand(rho1);
    let mut c_inv_rho1 = vec![F::ZERO; n];
    for k in 0..n {
        let mut acc = F::ZERO;
        for ell in 0..n {
            acc += eq_rho1[ell] * c_inv[ell * n + k];
        }
        c_inv_rho1[k] = acc;
    }
    c_inv_rho1
}

#[cfg(test)]
#[allow(non_snake_case)]
mod tests {
    use super::*;
    use crate::{
        core::{
            transcript::ProverTranscript,
            utils::{inner_product, tensor_expand},
        },
        field::{falcon::Fp12289, field::Field, FalconOddPrimeTower16},
        iopp::merkle_tree::MerkleTreeKeccak,
        pcs::ring_switching::{lift_unpacked_mle_coeffs, pack_mle},
        ring_iop::ntt::{falcon, matmul, ntt},
        ring_iop::ring_ops::ring_mul_negacyclic_ntt_with_omegas,
    };
    use rand::{SeedableRng, rngs::StdRng};

    type F = Fp12289;
    type K = FalconOddPrimeTower16;

    /// returns the flattened CRT matrix
    /// C_{k, \ell} = omega_2n^{(2k + 1) * ell}
    fn crt_matrix(n: usize, omega_2n: F) -> Vec<F> {
        let mut c = vec![F::ZERO; n * n];
        for k in 0..n {
            for ell in 0..n {
                c[k * n + ell] = omega_2n.power(((2 * k + 1) * ell) as u32);
            }
        }
        c
    }

    fn inverse_crt_matrix(n: usize, omega_2n: F) -> Vec<F> {
        let omega_2n_inv = omega_2n.invert();
        let n_inv = Fp12289(n as u16).invert();
        let mut c_inv = vec![F::ZERO; n * n];
        for ell in 0..n {
            for k in 0..n {
                c_inv[ell * n + k] = n_inv * omega_2n_inv.power(((2 * k + 1) * ell) as u32);
            }
        }
        c_inv
    }

    fn crt_witness_setup(
        rng: &mut StdRng,
        n: usize,
        N: usize,
    ) -> (
        Vec<F>,
        Vec<Vec<F>>,
        Vec<Vec<F>>,
        Vec<Vec<F>>,
        Vec<F>,
        Vec<F>,
        Vec<Vec<F>>,
    ) {
        let t: Vec<F> = (0..n).map(|_| F::random(rng)).collect();
        let h: Vec<Vec<F>> = (0..N)
            .map(|_| (0..n).map(|_| F::random(rng)).collect())
            .collect();
        let s1: Vec<Vec<F>> = (0..N)
            .map(|_| (0..n).map(|_| F::random(rng)).collect())
            .collect();
        let s1_c: Vec<Vec<F>> = s1
            .iter()
            .map(|s1_sigma| {
                let mut row = s1_sigma.clone();
                for i in 0..n {
                    row[i] *= falcon::OMEGA_2N.power(i as u32);
                }
                ntt(&mut row, falcon::OMEGA_N);
                row
            })
            .collect();
        let s0: Vec<Vec<F>> = s1
            .iter()
            .enumerate()
            .map(|(sigma, s1_sigma)| {
                let h_times_s1 = ring_mul_negacyclic_ntt_with_omegas(
                    h[sigma].clone(),
                    s1_sigma.clone(),
                    n,
                    falcon::OMEGA_2N,
                    falcon::OMEGA_N,
                    falcon::N_FIELD,
                );
                (0..n).map(|j| t[j] - h_times_s1[j]).collect()
            })
            .collect();
        let C = crt_matrix(n, falcon::OMEGA_2N);
        let C_inv = inverse_crt_matrix(n, falcon::OMEGA_2N);
        let h_c: Vec<Vec<F>> = h.iter().map(|hi| matmul(&C, hi, n, n, 1)).collect();
        (t, s0, s1, s1_c, C, C_inv, h_c)
    }

    #[test]
    fn test_falcon_terminal_claim_check_algebra_new() {
        let mut rng = StdRng::seed_from_u64(0u64);
        let n = 64usize;
        let nu = n.ilog2();
        let N = 128usize;
        let mu = N.ilog2();

        let (t, s0, s1, s1_c, _C, C_inv, h_c) = crt_witness_setup(&mut rng, n, N);

        let s0 = lift_unpacked_mle_coeffs(&s0.into_iter().flatten().collect::<Vec<F>>());
        let s1_lift = lift_unpacked_mle_coeffs(&s1.into_iter().flatten().collect::<Vec<F>>());
        let s1_c = lift_unpacked_mle_coeffs(&s1_c.into_iter().flatten().collect::<Vec<F>>());
        let h_c = lift_unpacked_mle_coeffs(&h_c.into_iter().flatten().collect::<Vec<F>>());
        let C_inv = lift_unpacked_mle_coeffs(&C_inv);

        let rho0 = (0..mu).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let rho1 = (0..nu).map(|_| K::random(&mut rng)).collect::<Vec<K>>();

        let mut eval_point = rho1.clone();
        eval_point.extend(rho0.clone());
        let eq_eval_point = tensor_expand(&eval_point);

        let v0 = inner_product(&eq_eval_point, &s0);
        let v1 = inner_product(&eq_eval_point, &s1_lift);
        let w = compute_shared_target_w(&t, &rho1, v0);

        let eq_rho0 = tensor_expand(&rho0);
        let C_inv_rho1 = partial_eval_c_inv_rho1(&rho1, &C_inv, n);
        let tau = K::random(&mut rng);

        let mut claim = K::ZERO;
        for sigma in 0..(1 << mu) {
            for k in 0..(1 << nu) {
                claim += eq_rho0[sigma]
                    * C_inv_rho1[k]
                    * (tau + h_c[sigma * n + k])
                    * s1_c[sigma * n + k];
            }
        }
        assert_eq!(claim, w + tau * v1);
    }

    #[test]
    fn test_falcon_algebraic_check_iop() {
        let mut rng = StdRng::seed_from_u64(1u64);
        let n = 64usize;
        let nu = n.ilog2();
        let N = 128usize;
        let mu = N.ilog2();

        let (t, s0, s1, s1_c, C, C_inv, h_c) = crt_witness_setup(&mut rng, n, N);

        let s0 = lift_unpacked_mle_coeffs(&s0.into_iter().flatten().collect::<Vec<F>>());
        let s1_flat: Vec<F> = s1.into_iter().flatten().collect();
        let s1_lift = lift_unpacked_mle_coeffs(&s1_flat);
        let s1_c = lift_unpacked_mle_coeffs(&s1_c.into_iter().flatten().collect::<Vec<F>>());
        let h_c = lift_unpacked_mle_coeffs(&h_c.into_iter().flatten().collect::<Vec<F>>());
        let C = lift_unpacked_mle_coeffs(&C);
        let C_inv = lift_unpacked_mle_coeffs(&C_inv);

        let rho0 = (0..mu).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let rho1 = (0..nu).map(|_| K::random(&mut rng)).collect::<Vec<K>>();

        let mut eval_point = rho1.clone();
        eval_point.extend(rho0.clone());
        let eq_eval_point = tensor_expand(&eval_point);
        let v0 = inner_product(&eq_eval_point, &s0);
        let v1 = inner_product(&eq_eval_point, &s1_lift);

        let t_v = t.clone();
        let rho0_v = rho0.clone();
        let rho1_v = rho1.clone();
        let h_c_v = h_c.clone();
        let C_v = C.clone();
        let C_inv_v = C_inv.clone();

        let mut transcript = ProverTranscript::<K>::new();
        let mut iop =
            FalconAlgebraicCheckIOP::<F, K, MerkleTreeKeccak>::new(n, N, t, rho0, rho1, v0, v1);

        let s1_packed = pack_mle(&s1_flat);
        let unpacked_log_n = s1_packed.len().ilog2() as usize + K::LOG_DEGREE;
        let inv_log_rate = 1;
        let num_fri_queries = 10;
        let target_oracle_skip_arity = 1;
        let encoding_scheme = RandomFoldableCode::<K>::new(unpacked_log_n, inv_log_rate, &mut rng);

        iop.commit(
            &s1_packed,
            inv_log_rate,
            num_fri_queries,
            target_oracle_skip_arity,
            &encoding_scheme,
            &mut transcript,
        )
        .unwrap();

        iop.prove(
            &h_c,
            &s1_c,
            &C,
            &C_inv,
            &s1_lift,
            &encoding_scheme,
            &mut transcript,
        )
        .unwrap();

        let mut verifier_transcript = transcript.to_verifier();
        FalconAlgebraicCheckIOP::<F, K, MerkleTreeKeccak>::verify(
            nu as usize,
            mu as usize,
            &t_v,
            rho0_v,
            rho1_v,
            &h_c_v,
            &C_v,
            &C_inv_v,
            v0,
            v1,
            &encoding_scheme,
            target_oracle_skip_arity,
            num_fri_queries,
            &mut verifier_transcript,
        )
        .unwrap();
    }

    #[test]
    fn test_s1_c_matches_crt_matmul() {
        let n = 64;
        let mut rng = StdRng::seed_from_u64(0);
        let s1_sigma: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
        let C = crt_matrix(n, falcon::OMEGA_2N);

        // twisty ntt
        let mut ntt_row = s1_sigma.clone();
        for i in 0..n {
            ntt_row[i] *= falcon::OMEGA_2N.power(i as u32);
        }
        ntt(&mut ntt_row, falcon::OMEGA_N);

        let matmul_row = matmul(&C, &s1_sigma, n, n, 1);

        assert_eq!(ntt_row, matmul_row);
    }
}
