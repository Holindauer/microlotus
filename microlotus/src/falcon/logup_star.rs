use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, eq_r_eval, inner_product, tensor_expand},
    },
    falcon::{
        config::FalconProofParameterConfig,
        fractional_gkr::{FractionalGkrProof, active_prefix_weight},
    },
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
use std::time::Instant;

/// LogUp* reduces the L2-norm pullback claim `a_eval` to openings of the
/// committed pushforward oracle `Y`.
///
/// Caller must commit to `Y` and absorb that commitment before `prove`/`verify`
/// (so the Fiat–Shamir challenge `c` is bound to `Y`). This module does not
/// treat an uncommitted `y` slice as bound.
///
/// Two claims are proved separately:
/// 1. Pushforward LogUp identity via fractional GKR (no leaf inversions):
///    `sum_z eq_r[z]/(c-s[z]) = sum_j Y[j]/(c-label[j])`.
/// 2. Inner-product identity via degree-2 sumcheck:
///    `<T_lambda, Y> = a_eval`.
///
/// Returns `(s_point, y_logup_point, y_ip_point)` so the outer PCS can open the
/// same committed `Y` at both evaluation points.
#[derive(Clone)]
pub struct FalconLogUpStarProof<K: Field> {
    pub fractional_gkr: FractionalGkrProof<K>,
    pub inner_product_sumcheck: EvalSumcheckProof<K>,
    pub v0_eval: K,
    pub v1_eval: K,
    pub y_logup_eval: K,
    pub y_inner_product_eval: K,
}

impl<K: Field> FalconLogUpStarProof<K> {
    /// At a conceptual level, we are proving two things.
    /// We have an initial claim made on the pullback (ie the table reads).
    /// With that, we want to reduce it to a claim on the push forward (the signature coeffs mle)
    /// as well as prove that the pushforward-pullback duality (ie, that the table reads are correct)
    ///
    /// The pullback-pushforward duality is proven via a logup argument, which the rational sum
    /// is proven via rational-sum gkr. And an eval sc is used to relate the pullback eval with
    /// the pushforward eval.
    pub fn prove<F>(
        config: &impl FalconProofParameterConfig<F>,
        s0: &[F],
        s1: &[F],
        rho: &[K],
        gamma: &[K],
        lambda_pows: &[K],
        a_eval: K,
        lookup_tables: &[Vec<F>],
        y: &[K],
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(Self, Vec<K>, Vec<K>, Vec<K>), Error>
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("FalconLogUpStarProof::prove");

        let table_len = 1usize << config.lookup_table_log();
        let witness_len = 2 * config.num_signatures() * config.ring_degree();
        let nu = config.ring_degree().ilog2() as usize;
        let mu = config.num_signatures().ilog2() as usize;
        let log_witness = witness_len.ilog2() as usize;
        let log_table = config.lookup_table_log();
        let common_log = log_witness.max(log_table);
        let n = config.ring_degree();
        let num_sig = config.num_signatures();
        let lookup_table_rows = config.lookup_table_rows();



        let t0 = Instant::now();

        // batch public tables: T_lambda[j] = sum_k lambda_pows[k] * T_k[j]
        let mut t_lambda = vec![K::ZERO; table_len];
        for j in 0..lookup_table_rows {
            t_lambda[j] = lookup_tables
                .iter()
                .enumerate()
                .fold(K::ZERO, |acc, (k, tk)| {
                    acc + lambda_pows[k].scale_subfield(tk[j])
                });
        }
        eprintln!("logup_star: batch public tables {:?}", t0.elapsed());

        // sample LogUp* challenge (Y commitment already absorbed by caller)
        let c = transcript.squeeze_field_elm();

        let t0 = Instant::now();

        // fractional-GKR leaves for the pushforward identity (no inversions):
        //   sum_z eq_r[z]/(c-s[z]) - sum_j Y[j]/(c-label[j]) = 0
        let common_len = 1usize << common_log;
        let mut p_bottom = vec![K::ZERO; 2 * common_len];
        let mut q_bottom = vec![K::ONE; 2 * common_len];

        let eq_position = tensor_expand(gamma);
        let eq_sigma = tensor_expand(rho);

        // table side: p = -Y, q = c - label (padding: p = 0, q = 1)
        for j in 0..lookup_table_rows.min(common_len) {
            let label = K::lift(config.lookup_row_label(j)?);
            let denom = c - label;
            if denom.is_zero() {
                return Err("LogUp*: denominator challenge collides with table label".into());
            }
            p_bottom[j] = -y[j];
            q_bottom[j] = denom;
        }

        // witness side: p = eq_r, q = c - s
        for sigma in 0..num_sig {
            let w_sigma = eq_sigma[sigma];
            for position in 0..(2 * n) {
                let z = sigma * 2 * n + position;
                if z >= witness_len {
                    break;
                }
                let weight = eq_position[position] * w_sigma;
                let s_val = if position < n {
                    K::lift(s0[sigma * n + position])
                } else {
                    K::lift(s1[sigma * n + (position - n)])
                };
                let denom = c - s_val;
                if denom.is_zero() {
                    return Err(
                        format!("LogUp*: witness denominator c-s[z] is zero at z={z}").into(),
                    );
                }
                p_bottom[common_len + z] = weight;
                q_bottom[common_len + z] = denom;
            }
        }
        eprintln!("logup_star: build gkr leaves {:?}", t0.elapsed());

        let t0 = Instant::now();

        // fractional GKR
        let (fractional_gkr, fractional_claims) =
            FractionalGkrProof::prove(transcript, p_bottom, q_bottom, common_log)?;
        eprintln!("logup_star: fractional gkr {:?}", t0.elapsed());

        let combined_input_point = fractional_claims.input_point;
        debug_assert_eq!(combined_input_point.len(), common_log + 1);

        let t0 = Instant::now();

        let r_side = combined_input_point[common_log];
        let r_inner = &combined_input_point[..common_log];
        let y_logup_point = r_inner[..log_table].to_vec();
        let witness_point = r_inner[..log_witness].to_vec();

        // s_point drops the s0/s1 selector bit from the witness point
        let mut s_point = Vec::with_capacity(nu + mu);
        s_point.extend_from_slice(&witness_point[..nu]);
        s_point.extend_from_slice(&witness_point[nu + 1..]);

        // evaluate (v0, v1) at s_point
        let r_position = &s_point[..nu];
        let r_sigma = &s_point[nu..];
        let eq_pos = tensor_expand(r_position);
        let eq_sig = tensor_expand(r_sigma);
        let mut v0_eval = K::ZERO;
        let mut v1_eval = K::ZERO;
        for sigma in 0..(1usize << mu) {
            let w_sigma = eq_sig[sigma];
            if w_sigma.is_zero() {
                continue;
            }
            for i in 0..n {
                let w = eq_pos[i] * w_sigma;
                if w.is_zero() {
                    continue;
                }
                v0_eval += w * K::lift(s0[sigma * n + i]);
                v1_eval += w * K::lift(s1[sigma * n + i]);
            }
        }

        let eq_logup_point = tensor_expand(&y_logup_point);
        let y_logup_eval = inner_product(y, &eq_logup_point);

        transcript.absorb_field_elm(v0_eval);
        transcript.absorb_field_elm(v1_eval);
        transcript.absorb_field_elm(y_logup_eval);

        // terminal link check (honest prover)
        let mut r_virtual = gamma.to_vec();
        r_virtual.extend_from_slice(rho);

        let chi_witness = active_prefix_weight(&combined_input_point[..common_log], log_witness);
        let chi_table = active_prefix_weight(&combined_input_point[..common_log], log_table);

        let eq_r_w = eq_r_eval(&r_virtual, &witness_point);
        let r_x = witness_point[nu];
        let s_eval = (K::ONE - r_x) * v0_eval + r_x * v1_eval;

        let p_witness_eval = chi_witness * eq_r_w;
        let q_witness_eval = chi_witness * (c - s_eval) + (K::ONE - chi_witness);

        // public denominator oracle D[j] = c - label[j] (padded rows are 1)
        let mut d = vec![K::ONE; table_len];
        for j in 0..lookup_table_rows {
            let label = K::lift(config.lookup_row_label(j)?);
            d[j] = c - label;
        }
        let d_eval = inner_product(&d, &eq_logup_point);

        let p_table_eval = -chi_table * y_logup_eval;
        let q_table_eval = chi_table * d_eval + (K::ONE - chi_table);

        let expected_p = (K::ONE - r_side) * p_table_eval + r_side * p_witness_eval;
        let expected_q = (K::ONE - r_side) * q_table_eval + r_side * q_witness_eval;

        assert_eq!(expected_p, fractional_claims.input_p_claim);
        assert_eq!(expected_q, fractional_claims.input_q_claim);
        eprintln!("logup_star: terminal link check {:?}", t0.elapsed());

        let t0 = Instant::now();

        // inner-product sumcheck: <T_lambda, Y> = a_eval
        let mut sc =
            EvalSumcheckProver::new(y.to_vec(), t_lambda, a_eval, FoldDirection::LowToHigh);
        let mut running_claim = a_eval;
        let mut round_msgs = Vec::with_capacity(log_table);
        let mut y_ip_point = Vec::with_capacity(log_table);
        for _ in 0..log_table {
            let msg = sc.round_msg()?;
            transcript.absorb_field_vec(&msg);
            let challenge = transcript.squeeze_field_elm();
            running_claim = check_round_msg_quadratic(&msg, running_claim, challenge);
            sc.bind_variable(challenge)?;
            round_msgs.push(msg);
            y_ip_point.push(challenge);
        }
        let evals = sc.eval_claims()?;
        let t_claim = evals[0];
        let y_inner_product_eval = evals[1];
        transcript.absorb_field_vec(&[t_claim, y_inner_product_eval]);
        debug_assert_eq!(t_claim * y_inner_product_eval, running_claim);
        eprintln!("logup_star: inner product sumcheck {:?}", t0.elapsed());

        Ok((
            Self {
                fractional_gkr,
                inner_product_sumcheck: EvalSumcheckProof {
                    round_msgs,
                    eq_eval_claim: t_claim,
                    mle_eval_claim: y_inner_product_eval,
                },
                v0_eval,
                v1_eval,
                y_logup_eval,
                y_inner_product_eval,
            },
            s_point,
            y_logup_point,
            y_ip_point,
        ))
    }

    /// Returns `(s_point, y_logup_point, y_ip_point)`.
    pub fn verify<F>(
        config: &impl FalconProofParameterConfig<F>,
        proof: &Self,
        a_eval: K,
        lookup_tables: &[Vec<F>],
        rho: &[K],
        gamma: &[K],
        lambda_pows: &[K],
        transcript: &mut ProofTranscript<K>,
    ) -> (Vec<K>, Vec<K>, Vec<K>)
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("FalconLogUpStarProof::verify");

        let table_len = 1usize << config.lookup_table_log();
        let witness_len = 2 * config.num_signatures() * config.ring_degree();
        let nu = config.ring_degree().ilog2() as usize;
        let mu = config.num_signatures().ilog2() as usize;
        let log_witness = witness_len.ilog2() as usize;
        let log_table = config.lookup_table_log();
        let common_log = log_witness.max(log_table);
        let lookup_table_rows = config.lookup_table_rows();

        let c = transcript.squeeze_field_elm();

        let fractional_claims =
            FractionalGkrProof::verify(transcript, &proof.fractional_gkr, common_log);

        transcript.absorb_field_elm(proof.v0_eval);
        transcript.absorb_field_elm(proof.v1_eval);
        transcript.absorb_field_elm(proof.y_logup_eval);

        // batch public tables
        let mut t_lambda = vec![K::ZERO; table_len];
        for j in 0..lookup_table_rows {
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
        let y_logup_point = r_inner[..log_table].to_vec();
        let witness_point = r_inner[..log_witness].to_vec();

        let mut r_virtual = gamma.to_vec();
        r_virtual.extend_from_slice(rho);

        let chi_witness = active_prefix_weight(&combined_input_point[..common_log], log_witness);
        let chi_table = active_prefix_weight(&combined_input_point[..common_log], log_table);

        let eq_r_w = eq_r_eval(&r_virtual, &witness_point);
        let r_x = witness_point[nu];
        let s_eval = (K::ONE - r_x) * proof.v0_eval + r_x * proof.v1_eval;

        let p_witness_eval = chi_witness * eq_r_w;
        let q_witness_eval = chi_witness * (c - s_eval) + (K::ONE - chi_witness);

        let mut d = vec![K::ONE; table_len];
        for j in 0..lookup_table_rows {
            let label = K::lift(
                config
                    .lookup_row_label(j)
                    .expect("LogUp*: invalid lookup row label"),
            );
            let d_j = c - label;
            assert!(
                !d_j.is_zero(),
                "LogUp*: denominator challenge collides with table label"
            );
            d[j] = d_j;
        }
        let eq_logup_point = tensor_expand(&y_logup_point);
        let d_eval = inner_product(&d, &eq_logup_point);

        let p_table_eval = -chi_table * proof.y_logup_eval;
        let q_table_eval = chi_table * d_eval + (K::ONE - chi_table);

        let expected_p = (K::ONE - r_side) * p_table_eval + r_side * p_witness_eval;
        let expected_q = (K::ONE - r_side) * q_table_eval + r_side * q_witness_eval;

        assert_eq!(expected_p, fractional_claims.input_p_claim);
        assert_eq!(expected_q, fractional_claims.input_q_claim);

        let mut s_point = Vec::with_capacity(nu + mu);
        s_point.extend_from_slice(&witness_point[..nu]);
        s_point.extend_from_slice(&witness_point[nu + 1..]);

        // inner-product sumcheck: <T_lambda, Y> = a_eval
        assert_eq!(proof.inner_product_sumcheck.round_msgs.len(), log_table);
        assert_eq!(
            a_eval,
            proof.inner_product_sumcheck.round_msgs[0][0]
                + proof.inner_product_sumcheck.round_msgs[0][1]
        );

        let mut running_claim = a_eval;
        let mut y_ip_point = Vec::with_capacity(log_table);
        for msg in &proof.inner_product_sumcheck.round_msgs {
            transcript.absorb_field_vec(msg);
            let challenge = transcript.squeeze_field_elm();
            running_claim = check_round_msg_quadratic(msg, running_claim, challenge);
            y_ip_point.push(challenge);
        }

        let t_claim = proof.inner_product_sumcheck.eq_eval_claim;
        let y_claim = proof.inner_product_sumcheck.mle_eval_claim;
        transcript.absorb_field_vec(&[t_claim, y_claim]);

        assert_eq!(t_claim * y_claim, running_claim);
        assert_eq!(y_claim, proof.y_inner_product_eval);

        let expected_t = inner_product(&t_lambda, &tensor_expand(&y_ip_point));
        assert_eq!(t_claim, expected_t);

        (s_point, y_logup_point, y_ip_point)
    }
}

/// Build pushforward `Y[j] = sum_{z: s[z]=j} eq_(r_position, r_sigma)[z]`.
pub fn build_weighted_pushforward<F, K>(
    config: &impl FalconProofParameterConfig<F>,
    s0: &[F],
    s1: &[F],
    r_position: &[K],
    r_sigma: &[K],
) -> Result<Vec<K>, Error>
where
    F: OddPrimeTowerSubfield,
    K: OddPrimeTowerExtension<F>,
{
    profile!("logup_star_build_pushforward");

    let n = config.ring_degree();
    let num_sig = config.num_signatures();
    let table_len = 1usize << config.lookup_table_log();

    let eq_position = tensor_expand(r_position);
    let eq_sigma = tensor_expand(r_sigma);

    let mut y = vec![K::ZERO; table_len];
    for sigma in 0..num_sig {
        let weight_sigma = eq_sigma[sigma];
        for position in 0..(2 * n) {
            let weight = eq_position[position] * weight_sigma;
            if weight.is_zero() {
                continue;
            }
            let coeff = if position < n {
                s0[sigma * n + position]
            } else {
                s1[sigma * n + (position - n)]
            };
            let row = config.residue_to_lookup_row(coeff)?;
            y[row] += weight;
        }
    }
    Ok(y)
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
        V0Eval,
        V1Eval,
        AEval,
        TableEntry,
        FractionalGkrRound,
        FractionalGkrTerminal,
        InnerProductRound,
    }

    fn run_logup_star(num_signatures: usize, mutate: LogUpMutate) {
        let config = FalconProofConfig::<F>::init_config(512, num_signatures);

        // lookup tables
        let lookup_tables = build_decomp_squared_norm_lookup_tables(&config).unwrap();

        // read test vectors from witness
        let witness = load_from_test_vectors(config.num_signatures);

        // extract s0, s1
        let s0: Vec<F> = witness.s0.iter().flatten().copied().collect();
        let s1: Vec<F> = witness.s1.iter().flatten().copied().collect();

        let nu = config.ring_degree.ilog2() as usize;
        let mu = config.num_signatures.ilog2() as usize;
        let n = config.ring_degree;

        // random evaluation / batching challenges
        let mut rng = StdRng::seed_from_u64(42);
        let rho: Vec<K> = (0..mu)
            .map(|_| K::lift(F::from_canonical_u64(rng.random_range(0..1000))))
            .collect();
        let gamma: Vec<K> = (0..nu + 1)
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
        let y = build_weighted_pushforward(&config, &s0, &s1, &gamma, &rho).unwrap();

        // public batched table
        let table_len = 1usize << config.lookup_table_log;
        let mut t_lambda = vec![K::ZERO; table_len];
        for j in 0..config.lookup_table_rows {
            t_lambda[j] = lookup_tables
                .iter()
                .enumerate()
                .fold(K::ZERO, |acc, (k, tk)| {
                    acc + lambda_pows[k].scale_subfield(tk[j])
                });
        }

        // a_eval from the pullback: A_lambda[z] = T_lambda[row(s[z])]
        let eq_position = tensor_expand(&gamma);
        let eq_sigma = tensor_expand(&rho);
        let mut a_eval = K::ZERO;
        for sigma in 0..config.num_signatures {
            let w_sigma = eq_sigma[sigma];
            for position in 0..(2 * n) {
                let weight = eq_position[position] * w_sigma;
                if weight.is_zero() {
                    continue;
                }
                let coeff = if position < n {
                    s0[sigma * n + position]
                } else {
                    s1[sigma * n + (position - n)]
                };
                let row = residue_to_lookup_row(config.max_coeff_abs, coeff).unwrap();
                a_eval += weight * t_lambda[row];
            }
        }

        // pullback and pushforward agree
        assert_eq!(a_eval, inner_product(&t_lambda, &y));

        // init transcript (Y commitment binding is external; absorb a stand-in)
        let mut transcript = ProofTranscript::new();
        transcript.absorb_bytes(b"y-commitment");
        let (mut proof, s_point, y_logup_point, y_ip_point) = FalconLogUpStarProof::prove(
            &config,
            &s0,
            &s1,
            &rho,
            &gamma,
            &lambda_pows,
            a_eval,
            &lookup_tables,
            &y,
            &mut transcript,
        )
        .unwrap();

        // verify (new fresh transcript)
        let mut verifier_transcript = ProofTranscript::new();
        verifier_transcript.absorb_bytes(b"y-commitment");
        let mut verifier_a_eval = a_eval;
        let mut verifier_lookup_tables = lookup_tables.clone();

        match mutate {
            LogUpMutate::None => {}
            LogUpMutate::YLogupEval => proof.y_logup_eval += K::ONE,
            LogUpMutate::YInnerProductEval => proof.y_inner_product_eval += K::ONE,
            LogUpMutate::V0Eval => proof.v0_eval += K::ONE,
            LogUpMutate::V1Eval => proof.v1_eval += K::ONE,
            LogUpMutate::AEval => verifier_a_eval += K::ONE,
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

        let (verifier_s_point, verifier_logup_point, verifier_ip_point) =
            FalconLogUpStarProof::verify(
                &config,
                &proof,
                verifier_a_eval,
                &verifier_lookup_tables,
                &rho,
                &gamma,
                &lambda_pows,
                &mut verifier_transcript,
            );

        // Invalid mutations panic inside verify above.
        assert_eq!(s_point, verifier_s_point);
        assert_eq!(y_logup_point, verifier_logup_point);
        assert_eq!(y_ip_point, verifier_ip_point);

        // check evals
        assert_eq!(
            proof.y_logup_eval,
            inner_product(&y, &tensor_expand(&y_logup_point))
        );
        assert_eq!(
            proof.y_inner_product_eval,
            inner_product(&y, &tensor_expand(&y_ip_point))
        );

        let r_position = &verifier_s_point[..nu];
        let r_sigma = &verifier_s_point[nu..];
        let eq_pos = tensor_expand(r_position);
        let eq_sig = tensor_expand(r_sigma);
        let mut expected_v0 = K::ZERO;
        let mut expected_v1 = K::ZERO;
        for sigma in 0..(1usize << mu) {
            let w_sigma = eq_sig[sigma];
            if w_sigma.is_zero() {
                continue;
            }
            for i in 0..n {
                let w = eq_pos[i] * w_sigma;
                if w.is_zero() {
                    continue;
                }
                expected_v0 += w * K::lift(s0[sigma * n + i]);
                expected_v1 += w * K::lift(s1[sigma * n + i]);
            }
        }
        assert_eq!(proof.v0_eval, expected_v0);
        assert_eq!(proof.v1_eval, expected_v1);
    }

    #[test]
    fn test_logup_star_prove_verify_valid() {
        run_logup_star(8, LogUpMutate::None);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_y_logup_eval() {
        run_logup_star(8, LogUpMutate::YLogupEval);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_y_inner_product_eval() {
        run_logup_star(8, LogUpMutate::YInnerProductEval);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_v0_eval() {
        run_logup_star(8, LogUpMutate::V0Eval);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_v1_eval() {
        run_logup_star(8, LogUpMutate::V1Eval);
    }

    #[test]
    #[should_panic]
    fn test_logup_star_rejects_mutated_a_eval() {
        run_logup_star(8, LogUpMutate::AEval);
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
