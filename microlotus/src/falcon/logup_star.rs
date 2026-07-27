use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, batch_invert, eq_r_eval, inner_product, tensor_expand},
    },
    falcon::{
        config::FalconProofConfig,
        fractional_gkr::{FractionalGkrProof, active_prefix_weight},
        lookup_table::{lookup_row_label, residue_to_lookup_row},
    },
    field::{
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    profile,
};

/// LogUp* check that the L2-norm `a_eval` claim comes from valid table reads.
///
/// Batches limb tables with `lambda_pows` into `T_lambda`, builds the pushforward
/// `Y = I_* eq_(gamma, rho)`, and proves `<T_lambda, Y> = a_eval` together with
/// the witness pullback identity via fractional GKR (challenges `c`, `theta`).
///
/// Returns evaluation points `(s_point, table_point)`. The caller commits to `Y`
/// before `c`/`theta` are sampled and opens it at `table_point` afterward.
#[derive(Clone)]
pub struct FalconLogUpStarProof<K: Field> {
    pub fractional_gkr: FractionalGkrProof<K>,
    pub v0_eval: K,
    pub v1_eval: K,
    pub y_eval: K,
}

impl<K: Field> FalconLogUpStarProof<K> {
    pub fn prove<F>(
        config: &FalconProofConfig<F>,
        s0: &[F],
        s1: &[F],
        rho: &[K],
        gamma: &[K],
        lambda_pows: &[K],
        a_eval: K,
        lookup_tables: &[Vec<F>],
        y: &[K],
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(Self, Vec<K>, Vec<K>), Error>
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("FalconLogUpStarProof::prove");

        let table_len = 1usize << config.lookup_table_log;
        let witness_len = 2 * config.num_signatures * config.ring_degree;
        let nu = config.ring_degree.ilog2() as usize;
        let mu = config.num_signatures.ilog2() as usize;
        let log_witness = witness_len.ilog2() as usize;
        let log_table = config.lookup_table_log;
        let common_log = log_witness.max(log_table);
        let n = config.ring_degree;
        let num_sig = config.num_signatures;

        // batch public tables: T_lambda[j] = sum_k lambda_pows[k] * T_k[j]
        let mut t_lambda = vec![K::ZERO; table_len];
        for j in 0..config.lookup_table_rows {
            t_lambda[j] = lookup_tables
                .iter()
                .enumerate()
                .fold(K::ZERO, |acc, (k, tk)| {
                    acc + lambda_pows[k].scale_subfield(tk[j])
                });
        }

        // honest-prover sanity: <T_lambda, Y> == a_eval
        assert_eq!(
            inner_product(&t_lambda[..table_len], &y[..table_len]),
            a_eval
        );

        // sample fractional-GKR challenges
        let c = transcript.squeeze_field_elm();
        let theta = transcript.squeeze_field_elm();

        // projective y-side denominators: 1 / (theta * T_lambda[j] - 1/(c - label(j)))
        let mut linear_denominators = Vec::with_capacity(table_len);
        for j in 0..table_len {
            let label = if j < config.lookup_table_rows {
                K::lift(lookup_row_label::<F>(config.modulus, j)?)
            } else {
                let offset = j - config.lookup_table_rows;
                let mut coordinates = vec![F::ZERO; 1 << K::LOG_DEGREE];
                coordinates[0] = F::from_canonical_u64(offset as u64);
                coordinates[1] = F::ONE;
                K::recombine_bases(coordinates)
            };
            let d_j = c - label;
            if d_j.is_zero() {
                return Err("LogUp*: denominator challenge collides with y label".into());
            }
            linear_denominators.push(d_j);
        }
        let inverse_linear_denominators = batch_invert(&linear_denominators);
        let mut combined_denominators = Vec::with_capacity(table_len);
        for j in 0..table_len {
            let a_j = theta * t_lambda[j] - inverse_linear_denominators[j];
            if a_j.is_zero() {
                return Err("LogUp*: combined y denominator is singular".into());
            }
            combined_denominators.push(a_j);
        }
        let projective_denominators = batch_invert(&combined_denominators);

        // combined projective bottom layer for A(c) + theta * B = 0
        let common_len = 1usize << common_log;
        let mut p_bottom = vec![K::ZERO; 2 * common_len];
        let mut q_bottom = vec![K::ONE; 2 * common_len];

        let eq_position = tensor_expand(gamma);
        let eq_sigma = tensor_expand(rho);

        for j in 0..table_len.min(common_len) {
            p_bottom[j] = if j == 0 {
                y[0] - theta * a_eval * projective_denominators[0]
            } else {
                y[j]
            };
            q_bottom[j] = projective_denominators[j];
        }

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

        // fractional GKR
        let (fractional_gkr, fractional_claims) =
            FractionalGkrProof::prove(transcript, p_bottom, q_bottom, common_log)?;

        let combined_input_point = fractional_claims.input_point;
        assert_eq!(combined_input_point.len(), common_log + 1);
        let r_side = combined_input_point[common_log];
        let r_inner = &combined_input_point[..common_log];
        let table_point = r_inner[..log_table].to_vec();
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

        let eq_table_point = tensor_expand(&table_point);
        let y_eval = inner_product(y, &eq_table_point);

        transcript.absorb_field_elm(v0_eval);
        transcript.absorb_field_elm(v1_eval);
        transcript.absorb_field_elm(y_eval);

        // terminal link check (honest prover)
        let mut r_virtual = gamma.to_vec();
        r_virtual.extend_from_slice(rho);

        let chi_witness =
            active_prefix_weight(&combined_input_point[..common_log], log_witness);
        let chi_table = active_prefix_weight(&combined_input_point[..common_log], log_table);

        let eq_r_w = eq_r_eval(&r_virtual, &witness_point);
        let r_x = witness_point[nu];
        let s_eval = (K::ONE - r_x) * v0_eval + r_x * v1_eval;

        let p_witness_eval = chi_witness * eq_r_w;
        let q_witness_eval = chi_witness * (c - s_eval) + (K::ONE - chi_witness);

        let mut q_t_native = vec![K::ONE; table_len];
        q_t_native[..projective_denominators.len()].copy_from_slice(&projective_denominators);

        let q_t_eval = inner_product(&q_t_native, &eq_table_point);
        let q_t_padded = chi_table * q_t_eval + (K::ONE - chi_table);

        let delta_0 = table_point
            .iter()
            .fold(K::ONE, |acc, r| acc * (K::ONE - *r));
        let p_y_eval = chi_table * (y_eval - theta * a_eval * q_t_native[0] * delta_0);
        let q_y_eval = q_t_padded;

        let expected_p = (K::ONE - r_side) * p_y_eval + r_side * p_witness_eval;
        let expected_q = (K::ONE - r_side) * q_y_eval + r_side * q_witness_eval;

        assert_eq!(expected_p, fractional_claims.input_p_claim);
        assert_eq!(expected_q, fractional_claims.input_q_claim);

        Ok((
            Self {
                fractional_gkr,
                v0_eval,
                v1_eval,
                y_eval,
            },
            s_point,
            table_point,
        ))
    }

    /// Returns `(s_point, table_point)`.
    pub fn verify<F>(
        config: &FalconProofConfig<F>,
        proof: &Self,
        a_eval: K,
        lookup_tables: &[Vec<F>],
        rho: &[K],
        gamma: &[K],
        lambda_pows: &[K],
        transcript: &mut ProofTranscript<K>,
    ) -> (Vec<K>, Vec<K>)
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("FalconLogUpStarProof::verify");

        let table_len = 1usize << config.lookup_table_log;
        let witness_len = 2 * config.num_signatures * config.ring_degree;
        let nu = config.ring_degree.ilog2() as usize;
        let mu = config.num_signatures.ilog2() as usize;
        let log_witness = witness_len.ilog2() as usize;
        let log_table = config.lookup_table_log;
        let common_log = log_witness.max(log_table);

        let c = transcript.squeeze_field_elm();
        let theta = transcript.squeeze_field_elm();

        let fractional_claims =
            FractionalGkrProof::verify(transcript, &proof.fractional_gkr, common_log);

        transcript.absorb_field_elm(proof.v0_eval);
        transcript.absorb_field_elm(proof.v1_eval);
        transcript.absorb_field_elm(proof.y_eval);

        // batch public tables: T_lambda[j] = sum_k lambda_pows[k] * T_k[j]
        let mut t_lambda = vec![K::ZERO; table_len];
        for j in 0..config.lookup_table_rows {
            t_lambda[j] = lookup_tables
                .iter()
                .enumerate()
                .fold(K::ZERO, |acc, (k, tk)| {
                    acc + lambda_pows[k].scale_subfield(tk[j])
                });
        }

        // projective y-side denominators
        let mut linear_denominators = Vec::with_capacity(table_len);
        for j in 0..table_len {
            let label = if j < config.lookup_table_rows {
                K::lift(
                    lookup_row_label::<F>(config.modulus, j)
                        .expect("LogUp*: invalid lookup row label"),
                )
            } else {
                let offset = j - config.lookup_table_rows;
                let mut coordinates = vec![F::ZERO; 1 << K::LOG_DEGREE];
                coordinates[0] = F::from_canonical_u64(offset as u64);
                coordinates[1] = F::ONE;
                K::recombine_bases(coordinates)
            };
            let d_j = c - label;
            assert!(
                !d_j.is_zero(),
                "LogUp*: denominator challenge collides with y label"
            );
            linear_denominators.push(d_j);
        }
        let inverse_linear_denominators = batch_invert(&linear_denominators);
        let mut combined_denominators = Vec::with_capacity(table_len);
        for j in 0..table_len {
            let a_j = theta * t_lambda[j] - inverse_linear_denominators[j];
            assert!(!a_j.is_zero(), "LogUp*: combined y denominator is singular");
            combined_denominators.push(a_j);
        }
        let projective_denominators = batch_invert(&combined_denominators);

        let mut q_t_native = vec![K::ONE; table_len];
        q_t_native[..projective_denominators.len()].copy_from_slice(&projective_denominators);

        // terminal link
        let combined_input_point = &fractional_claims.input_point;
        assert_eq!(combined_input_point.len(), common_log + 1);
        let r_side = combined_input_point[common_log];
        let r_inner = &combined_input_point[..common_log];
        let table_point = r_inner[..log_table].to_vec();
        let witness_point = r_inner[..log_witness].to_vec();

        let mut r_virtual = gamma.to_vec();
        r_virtual.extend_from_slice(rho);

        let chi_witness =
            active_prefix_weight(&combined_input_point[..common_log], log_witness);
        let chi_table = active_prefix_weight(&combined_input_point[..common_log], log_table);

        let eq_r_w = eq_r_eval(&r_virtual, &witness_point);
        let r_x = witness_point[nu];
        let s_eval = (K::ONE - r_x) * proof.v0_eval + r_x * proof.v1_eval;

        let p_witness_eval = chi_witness * eq_r_w;
        let q_witness_eval = chi_witness * (c - s_eval) + (K::ONE - chi_witness);

        let eq_table_point = tensor_expand(&table_point);
        let q_t_eval = inner_product(&q_t_native, &eq_table_point);
        let q_t_padded = chi_table * q_t_eval + (K::ONE - chi_table);

        let delta_0 = table_point
            .iter()
            .fold(K::ONE, |acc, r| acc * (K::ONE - *r));
        let p_y_eval =
            chi_table * (proof.y_eval - theta * a_eval * q_t_native[0] * delta_0);
        let q_y_eval = q_t_padded;

        let expected_p = (K::ONE - r_side) * p_y_eval + r_side * p_witness_eval;
        let expected_q = (K::ONE - r_side) * q_y_eval + r_side * q_witness_eval;

        assert_eq!(expected_p, fractional_claims.input_p_claim);
        assert_eq!(expected_q, fractional_claims.input_q_claim);

        let mut s_point = Vec::with_capacity(nu + mu);
        s_point.extend_from_slice(&witness_point[..nu]);
        s_point.extend_from_slice(&witness_point[nu + 1..]);

        (s_point, table_point)
    }
}

/// Build pushforward `Y[j] = sum_{z: s[z]=j} eq_(r_position, r_sigma)[z]`.
pub fn build_weighted_pushforward<F, K>(
    config: &FalconProofConfig<F>,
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

    let n = config.ring_degree;
    let num_sig = config.num_signatures;
    let table_len = 1usize << config.lookup_table_log;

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
            let row = residue_to_lookup_row(config.modulus, coeff)?;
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
            config::init_config,
            lookup_table::build_decomp_squared_norm_lookup_tables,
        },
        field::{FalconOddPrimeTower8, extension_field::ExtensionField, falcon::Fp12289},
    };
    use rand::{Rng, SeedableRng, rngs::StdRng};

    type F = Fp12289;
    type K = FalconOddPrimeTower8;

    /// dubious prover lie technique for testing
    enum LogUpMutate {
        None,
        YEval,
        V0Eval,
        V1Eval,
        AEval,
        TableEntry,
        FractionalGkrRound,
        FractionalGkrTerminal,
    }

    fn run_logup_star(num_signatures: usize, mutate: LogUpMutate) {
        let config = init_config::<F>(512, num_signatures);

        // lookup tables
        let lookup_tables = build_decomp_squared_norm_lookup_tables(&config).unwrap();

        // read test vectors from witness
        let witness = load_from_test_vectors(config.num_signatures);

        // extract s0, s1
        let s0: Vec<F> = witness.s0.iter().flatten().copied().collect();
        let s1: Vec<F> = witness.s1.iter().flatten().copied().collect();

        let nu = config.ring_degree.ilog2() as usize;
        let mu = config.num_signatures.ilog2() as usize;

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

        // a_eval = <T_lambda, Y>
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
        let a_eval = inner_product(&t_lambda[..table_len], &y[..table_len]);

        // init transcript
        let mut transcript = ProofTranscript::new();
        let (mut proof, s_point, table_point) = FalconLogUpStarProof::prove(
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
        let mut verifier_a_eval = a_eval;
        let mut verifier_lookup_tables = lookup_tables.clone();

        match mutate {
            LogUpMutate::None => {}
            LogUpMutate::YEval => proof.y_eval += K::ONE,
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
        }

        let (verifier_s_point, verifier_table_point) = FalconLogUpStarProof::verify(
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
        assert_eq!(table_point, verifier_table_point);

        // check evals
        let eq_table = tensor_expand(&table_point);
        assert_eq!(proof.y_eval, inner_product(&y, &eq_table));

        let r_position = &verifier_s_point[..nu];
        let r_sigma = &verifier_s_point[nu..];
        let eq_pos = tensor_expand(r_position);
        let eq_sig = tensor_expand(r_sigma);
        let n = config.ring_degree;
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
    fn test_logup_star_rejects_mutated_y_eval() {
        run_logup_star(8, LogUpMutate::YEval);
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
}
