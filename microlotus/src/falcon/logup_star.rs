#![allow(non_snake_case)]

use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, eq_r_eval, inner_product, tensor_expand},
    },
    falcon::fractional_gkr::{FractionalGkrProof, active_prefix_weight},
    field::{
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    profile,
    sumcheck::{
        evaluation_sumcheck::{EvalSumcheckProof, EvalSumcheckProver},
        sumcheck::{FoldDirection, SumcheckProver, check_round_msg_quadratic},
    },
};

/// LogUp* reduces a pullback claim `pullback_eval` to openings of `Y`.
///
/// `I` is the index MLE on `{0,1}^{|γ|+|ρ|}` (low bits = `γ`, high bits = `ρ`).
/// Table row labels are `0, 1, …, table_rows-1`.
///
/// Caller must commit to `Y` before `prove`/`verify`.
///
/// Returns `(I_point, Y_logup_point, Y_ip_point)`.
#[derive(Clone, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct LogUpStarProof<K: Field> {
    pub fractional_gkr: FractionalGkrProof<K>,
    pub inner_product_sumcheck: EvalSumcheckProof<K>,
    pub I_eval: K,
    pub Y_logup_eval: K,
    pub Y_inner_product_eval: K,
}

impl<K: Field> LogUpStarProof<K> {
    /// Proves the LogUp identity via fractional GKR and `<T_λ, Y> = pullback_eval`
    /// via an inner-product sumcheck.
    pub fn prove<F>(
        I: &[F],
        rho: &[K],
        gamma: &[K],
        lambda_pows: &[K],
        pullback_eval: K,
        lookup_tables: &[Vec<F>],
        Y: &[K],
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(Self, Vec<K>, Vec<K>, Vec<K>), Error>
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("LogUpStarProof::prove");

        let n_gamma = 1usize << gamma.len();
        let n_rho = 1usize << rho.len();
        let witness_len = n_gamma * n_rho;
        if I.len() != witness_len {
            return Err("LogUp*: I length must be 2^{|gamma|+|rho|}".into());
        }
        if !Y.len().is_power_of_two() {
            return Err("LogUp*: Y length must be a power of two".into());
        }
        let table_len = Y.len();
        let log_table = table_len.ilog2() as usize;
        let log_witness = witness_len.ilog2() as usize;
        let common_log = log_witness.max(log_table);
        let table_rows = lookup_tables.first().map(|t| t.len()).unwrap_or(0);

        // batch public tables: T_lambda[j] = sum_k lambda_pows[k] * T_k[j]
        let mut t_lambda = vec![K::ZERO; table_len];
        for j in 0..table_rows {
            t_lambda[j] = lookup_tables
                .iter()
                .enumerate()
                .fold(K::ZERO, |acc, (k, tk)| {
                    acc + lambda_pows[k].scale_subfield(tk[j])
                });
        }

        // sample LogUp* challenge (Y commitment already absorbed by caller)
        let c = transcript.squeeze_field_elm();

        // fractional-GKR leaves for the pushforward identity (no inversions):
        //   sum_z eq_r[z]/(c-I[z]) - sum_j Y[j]/(c-label[j]) = 0
        let common_len = 1usize << common_log;
        let mut p_bottom = vec![K::ZERO; 2 * common_len];
        let mut q_bottom = vec![K::ONE; 2 * common_len];

        let eq_gamma = tensor_expand(gamma);
        let eq_rho = tensor_expand(rho);

        // table side: p = -Y, q = c - label (padding: p = 0, q = 1)
        for j in 0..table_rows.min(common_len) {
            let label = K::lift(F::from_canonical_u64(j as u64));
            let denom = c - label;
            if denom.is_zero() {
                return Err("LogUp*: denominator challenge collides with table label".into());
            }
            p_bottom[j] = -Y[j];
            q_bottom[j] = denom;
        }

        // witness side: p = eq_r, q = c - I
        for hi in 0..n_rho {
            let w_hi = eq_rho[hi];
            for lo in 0..n_gamma {
                let z = hi * n_gamma + lo;
                let weight = eq_gamma[lo] * w_hi;
                let i_val = K::lift(I[z]);
                let denom = c - i_val;
                if denom.is_zero() {
                    return Err(
                        format!("LogUp*: witness denominator c-I[z] is zero at z={z}").into(),
                    );
                }
                p_bottom[common_len + z] = weight;
                q_bottom[common_len + z] = denom;
            }
        }

        // fractional GKR
        let (fractional_gkr, fractional_claims) =
            FractionalGkrProof::prove(transcript, p_bottom, q_bottom, common_log)?;

        let combined_input_point = fractional_claims.input_point;
        debug_assert_eq!(combined_input_point.len(), common_log + 1);

        let r_side = combined_input_point[common_log];
        let r_inner = &combined_input_point[..common_log];
        let Y_logup_point = r_inner[..log_table].to_vec();
        let I_point = r_inner[..log_witness].to_vec();

        let eq_I = tensor_expand(&I_point);
        let mut I_eval = K::ZERO;
        for (z, &val) in I.iter().enumerate() {
            I_eval += eq_I[z] * K::lift(val);
        }

        let eq_logup_point = tensor_expand(&Y_logup_point);
        let Y_logup_eval = inner_product(Y, &eq_logup_point);

        transcript.absorb_field_elm(I_eval);
        transcript.absorb_field_elm(Y_logup_eval);

        // terminal link check (honest prover)
        let mut r_virtual = gamma.to_vec();
        r_virtual.extend_from_slice(rho);

        let chi_witness = active_prefix_weight(&combined_input_point[..common_log], log_witness);
        let chi_table = active_prefix_weight(&combined_input_point[..common_log], log_table);

        let eq_r_w = eq_r_eval(&r_virtual, &I_point);
        let p_witness_eval = chi_witness * eq_r_w;
        let q_witness_eval = chi_witness * (c - I_eval) + (K::ONE - chi_witness);

        // public denominator oracle D[j] = c - label[j] (padded rows are 1)
        let mut d = vec![K::ONE; table_len];
        for j in 0..table_rows {
            d[j] = c - K::lift(F::from_canonical_u64(j as u64));
        }
        let d_eval = inner_product(&d, &eq_logup_point);

        let p_table_eval = -chi_table * Y_logup_eval;
        let q_table_eval = chi_table * d_eval + (K::ONE - chi_table);

        let expected_p = (K::ONE - r_side) * p_table_eval + r_side * p_witness_eval;
        let expected_q = (K::ONE - r_side) * q_table_eval + r_side * q_witness_eval;

        assert_eq!(expected_p, fractional_claims.input_p_claim);
        assert_eq!(expected_q, fractional_claims.input_q_claim);

        // inner-product sumcheck: <T_lambda, Y> = pullback_eval
        let mut sc =
            EvalSumcheckProver::new(Y.to_vec(), t_lambda, pullback_eval, FoldDirection::LowToHigh);
        let mut running_claim = pullback_eval;
        let mut round_msgs = Vec::with_capacity(log_table);
        let mut Y_ip_point = Vec::with_capacity(log_table);
        for _ in 0..log_table {
            let msg = sc.round_msg()?;
            transcript.absorb_field_vec(&msg);
            let challenge = transcript.squeeze_field_elm();
            running_claim = check_round_msg_quadratic(&msg, running_claim, challenge);
            sc.bind_variable(challenge)?;
            round_msgs.push(msg);
            Y_ip_point.push(challenge);
        }
        let evals = sc.eval_claims()?;
        let t_claim = evals[0];
        let Y_inner_product_eval = evals[1];
        transcript.absorb_field_vec(&[t_claim, Y_inner_product_eval]);
        debug_assert_eq!(t_claim * Y_inner_product_eval, running_claim);

        Ok((
            Self {
                fractional_gkr,
                inner_product_sumcheck: EvalSumcheckProof {
                    round_msgs,
                    eq_eval_claim: t_claim,
                    mle_eval_claim: Y_inner_product_eval,
                },
                I_eval,
                Y_logup_eval,
                Y_inner_product_eval,
            },
            I_point,
            Y_logup_point,
            Y_ip_point,
        ))
    }

    /// Returns `(I_point, Y_logup_point, Y_ip_point)`.
    pub fn verify<F>(
        proof: &Self,
        pullback_eval: K,
        lookup_tables: &[Vec<F>],
        rho: &[K],
        gamma: &[K],
        lambda_pows: &[K],
        log_table: usize,
        transcript: &mut ProofTranscript<K>,
    ) -> (Vec<K>, Vec<K>, Vec<K>)
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("LogUpStarProof::verify");

        let table_len = 1usize << log_table;
        let log_witness = gamma.len() + rho.len();
        let common_log = log_witness.max(log_table);
        let table_rows = lookup_tables.first().map(|t| t.len()).unwrap_or(0);

        let c = transcript.squeeze_field_elm();

        let fractional_claims =
            FractionalGkrProof::verify(transcript, &proof.fractional_gkr, common_log);

        transcript.absorb_field_elm(proof.I_eval);
        transcript.absorb_field_elm(proof.Y_logup_eval);

        // batch public tables
        let mut t_lambda = vec![K::ZERO; table_len];
        for j in 0..table_rows {
            t_lambda[j] = lookup_tables
                .iter()
                .enumerate()
                .fold(K::ZERO, |acc, (k, tk)| {
                    acc + lambda_pows[k].scale_subfield(tk[j])
                });
        }

        // terminal link
        let combined_input_point = &fractional_claims.input_point;
        assert_eq!(combined_input_point.len(), common_log + 1);
        let r_side = combined_input_point[common_log];
        let r_inner = &combined_input_point[..common_log];
        let Y_logup_point = r_inner[..log_table].to_vec();
        let I_point = r_inner[..log_witness].to_vec();

        let mut r_virtual = gamma.to_vec();
        r_virtual.extend_from_slice(rho);

        let chi_witness = active_prefix_weight(&combined_input_point[..common_log], log_witness);
        let chi_table = active_prefix_weight(&combined_input_point[..common_log], log_table);

        let eq_r_w = eq_r_eval(&r_virtual, &I_point);
        let p_witness_eval = chi_witness * eq_r_w;
        let q_witness_eval = chi_witness * (c - proof.I_eval) + (K::ONE - chi_witness);

        let mut d = vec![K::ONE; table_len];
        for j in 0..table_rows {
            let d_j = c - K::lift(F::from_canonical_u64(j as u64));
            assert!(
                !d_j.is_zero(),
                "LogUp*: denominator challenge collides with table label"
            );
            d[j] = d_j;
        }
        let eq_logup_point = tensor_expand(&Y_logup_point);
        let d_eval = inner_product(&d, &eq_logup_point);

        let p_table_eval = -chi_table * proof.Y_logup_eval;
        let q_table_eval = chi_table * d_eval + (K::ONE - chi_table);

        let expected_p = (K::ONE - r_side) * p_table_eval + r_side * p_witness_eval;
        let expected_q = (K::ONE - r_side) * q_table_eval + r_side * q_witness_eval;

        assert_eq!(expected_p, fractional_claims.input_p_claim);
        assert_eq!(expected_q, fractional_claims.input_q_claim);

        // inner-product sumcheck: <T_lambda, Y> = pullback_eval
        assert_eq!(proof.inner_product_sumcheck.round_msgs.len(), log_table);
        assert_eq!(
            pullback_eval,
            proof.inner_product_sumcheck.round_msgs[0][0]
                + proof.inner_product_sumcheck.round_msgs[0][1]
        );

        let mut running_claim = pullback_eval;
        let mut Y_ip_point = Vec::with_capacity(log_table);
        for msg in &proof.inner_product_sumcheck.round_msgs {
            transcript.absorb_field_vec(msg);
            let challenge = transcript.squeeze_field_elm();
            running_claim = check_round_msg_quadratic(msg, running_claim, challenge);
            Y_ip_point.push(challenge);
        }

        let t_claim = proof.inner_product_sumcheck.eq_eval_claim;
        let y_claim = proof.inner_product_sumcheck.mle_eval_claim;
        transcript.absorb_field_vec(&[t_claim, y_claim]);

        assert_eq!(t_claim * y_claim, running_claim);
        assert_eq!(y_claim, proof.Y_inner_product_eval);

        let expected_t = inner_product(&t_lambda, &tensor_expand(&Y_ip_point));
        assert_eq!(t_claim, expected_t);

        (I_point, Y_logup_point, Y_ip_point)
    }
}

/// Build pushforward `Y[j] = sum_{z: I[z]=j} eq(γ,ρ)[z]`.
pub fn build_weighted_pushforward<F, K>(
    I: &[F],
    gamma: &[K],
    rho: &[K],
    table_len: usize,
) -> Result<Vec<K>, Error>
where
    F: OddPrimeTowerSubfield,
    K: OddPrimeTowerExtension<F>,
{
    profile!("logup_star_build_pushforward");

    let n_gamma = 1usize << gamma.len();
    let n_rho = 1usize << rho.len();
    if I.len() != n_gamma * n_rho {
        return Err("LogUp*: I length must be 2^{|gamma|+|rho|}".into());
    }

    let eq_gamma = tensor_expand(gamma);
    let eq_rho = tensor_expand(rho);

    let mut Y = vec![K::ZERO; table_len];
    for hi in 0..n_rho {
        let w_hi = eq_rho[hi];
        for lo in 0..n_gamma {
            let weight = eq_gamma[lo] * w_hi;
            if weight.is_zero() {
                continue;
            }
            let row = I[hi * n_gamma + lo].to_u64() as usize;
            if row >= table_len {
                return Err(format!("LogUp*: I row {row} exceeds table_len {table_len}").into());
            }
            Y[row] += weight;
        }
    }
    Ok(Y)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        falcon::{
            algebraic_check::load_from_test_vectors,
            config::{FalconProofConfig, FalconProofParameterConfig},
            lookup_table::{build_decomp_squared_norm_lookup_tables, residue_to_lookup_row},
        },
        field::{FalconOddPrimeTower8, extension_field::ExtensionField, falcon::Fp12289},
    };
    use rand::{Rng, SeedableRng, rngs::StdRng};

    type F = Fp12289;
    type K = FalconOddPrimeTower8;

    /// dubious prover lie technique for testing
    enum LogUpMutate {
        None,
        YLogupEval,
        YInnerProductEval,
        IEval,
        PullbackEval,
        TableEntry,
        FractionalGkrRound,
        FractionalGkrTerminal,
        InnerProductRound,
    }

    fn run_logup_star(n_rho: usize, mutate: LogUpMutate) {
        let config = FalconProofConfig::<F>::init_config(512, n_rho);

        let lookup_tables = build_decomp_squared_norm_lookup_tables(&config).unwrap();
        let witness = load_from_test_vectors(config.num_signatures);

        let s0: Vec<F> = witness.s0.iter().flatten().copied().collect();
        let s1: Vec<F> = witness.s1.iter().flatten().copied().collect();
        let n = config.ring_degree;
        let mut I = Vec::with_capacity(n_rho * 2 * n);
        for hi in 0..n_rho {
            I.extend_from_slice(&s0[hi * n..(hi + 1) * n]);
            I.extend_from_slice(&s1[hi * n..(hi + 1) * n]);
        }

        let mut rng = StdRng::seed_from_u64(42);
        let rho: Vec<K> = (0..n_rho.ilog2() as usize)
            .map(|_| K::lift(F::from_canonical_u64(rng.random_range(0..1000))))
            .collect();
        let gamma: Vec<K> = (0..(2 * n).ilog2() as usize)
            .map(|_| K::lift(F::from_canonical_u64(rng.random_range(0..1000))))
            .collect();
        let lambda = K::lift(F::from_canonical_u64(rng.random_range(0..1000)));

        let mut lambda_pows = Vec::with_capacity(config.num_limbs);
        let mut lambda_pow = K::ONE;
        for _ in 0..config.num_limbs {
            lambda_pows.push(lambda_pow);
            lambda_pow *= lambda;
        }

        // pushforward Y
        let table_len = 1usize << config.lookup_table_log;
        let Y = build_weighted_pushforward(&I, &gamma, &rho, table_len).unwrap();

        // public batched table
        let mut t_lambda = vec![K::ZERO; table_len];
        for j in 0..config.lookup_table_rows {
            t_lambda[j] = lookup_tables
                .iter()
                .enumerate()
                .fold(K::ZERO, |acc, (k, tk)| {
                    acc + lambda_pows[k].scale_subfield(tk[j])
                });
        }

        let eq_gamma = tensor_expand(&gamma);
        let eq_rho = tensor_expand(&rho);
        let mut pullback_eval = K::ZERO;
        for hi in 0..n_rho {
            let w_hi = eq_rho[hi];
            for lo in 0..(2 * n) {
                let weight = eq_gamma[lo] * w_hi;
                if weight.is_zero() {
                    continue;
                }
                let row = residue_to_lookup_row(config.modulus, I[hi * 2 * n + lo]).unwrap();
                pullback_eval += weight * t_lambda[row];
            }
        }

        assert_eq!(pullback_eval, inner_product(&t_lambda, &Y));

        // init transcript (Y commitment binding is external; absorb a stand-in)
        let mut transcript = ProofTranscript::new();
        transcript.absorb_bytes(b"y-commitment");
        let (mut proof, I_point, Y_logup_point, Y_ip_point) = LogUpStarProof::prove(
            &I,
            &rho,
            &gamma,
            &lambda_pows,
            pullback_eval,
            &lookup_tables,
            &Y,
            &mut transcript,
        )
        .unwrap();

        // verify (new fresh transcript)
        let mut verifier_transcript = ProofTranscript::new();
        verifier_transcript.absorb_bytes(b"y-commitment");
        let mut verifier_pullback_eval = pullback_eval;
        let mut verifier_lookup_tables = lookup_tables.clone();

        match mutate {
            LogUpMutate::None => {}
            LogUpMutate::YLogupEval => proof.Y_logup_eval += K::ONE,
            LogUpMutate::YInnerProductEval => proof.Y_inner_product_eval += K::ONE,
            LogUpMutate::IEval => proof.I_eval += K::ONE,
            LogUpMutate::PullbackEval => verifier_pullback_eval += K::ONE,
            LogUpMutate::TableEntry => verifier_lookup_tables[0][0] += F::ONE,
            LogUpMutate::FractionalGkrRound => {
                if let Some(layer) = proof.fractional_gkr.local_layers.last_mut() {
                    if let Some(round) = layer.round_msgs.last_mut() {
                        round[0] += K::ONE;
                    }
                }
            }
            LogUpMutate::FractionalGkrTerminal => {
                if let Some(layer) = proof.fractional_gkr.local_layers.last_mut() {
                    layer.p_left += K::ONE;
                }
            }
            LogUpMutate::InnerProductRound => {
                proof.inner_product_sumcheck.round_msgs[0][0] += K::ONE;
            }
        }

        let (verifier_I_point, verifier_logup_point, verifier_ip_point) =
            LogUpStarProof::verify::<F>(
                &proof,
                verifier_pullback_eval,
                &verifier_lookup_tables,
                &rho,
                &gamma,
                &lambda_pows,
                config.lookup_table_log,
                &mut verifier_transcript,
            );

        // Invalid mutations panic inside verify above.
        assert_eq!(I_point, verifier_I_point);
        assert_eq!(Y_logup_point, verifier_logup_point);
        assert_eq!(Y_ip_point, verifier_ip_point);

        // check evals
        assert_eq!(
            proof.Y_logup_eval,
            inner_product(&Y, &tensor_expand(&Y_logup_point))
        );
        assert_eq!(
            proof.Y_inner_product_eval,
            inner_product(&Y, &tensor_expand(&Y_ip_point))
        );

        let eq_I = tensor_expand(&verifier_I_point);
        let mut expected_I = K::ZERO;
        for (z, &val) in I.iter().enumerate() {
            expected_I += eq_I[z] * K::lift(val);
        }
        assert_eq!(proof.I_eval, expected_I);
    }

    #[test]
    fn test_logup_star_prove_verify_valid() {
        run_logup_star(8, LogUpMutate::None);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_Y_logup_eval() {
        run_logup_star(8, LogUpMutate::YLogupEval);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_Y_inner_product_eval() {
        run_logup_star(8, LogUpMutate::YInnerProductEval);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_I_eval() {
        run_logup_star(8, LogUpMutate::IEval);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_pullback_eval() {
        run_logup_star(8, LogUpMutate::PullbackEval);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_table_entry() {
        run_logup_star(8, LogUpMutate::TableEntry);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_fractional_gkr_round() {
        run_logup_star(8, LogUpMutate::FractionalGkrRound);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_fractional_gkr_terminal() {
        run_logup_star(8, LogUpMutate::FractionalGkrTerminal);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_inner_product_round() {
        run_logup_star(8, LogUpMutate::InnerProductRound);
    }

    #[test]
    fn test_logup_star_has_no_batch_invert() {
        let src = include_str!("logup_star.rs");
        // Strip the test module so this assertion itself does not match.
        let production = src.split("#[cfg(test)]").next().unwrap();
        assert!(
            !production.contains("batch_invert"),
            "LogUp* prover/verifier must not call batch_invert"
        );
    }
}
