use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, eq_r_eval, inner_product, tensor_expand},
    },
    falcon::config::FalconProofParameterConfig,
    field::{
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    profile,
    sumcheck::{
        evaluation_sumcheck::{EvalSumcheckProof, EvalSumcheckProver},
        sumcheck::{FoldDirection, SumcheckProver, check_round_msg_deg_generic},
    },
};

#[derive(Clone, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct L2NormSumcheckProof<K: Field> {
    pub sumcheck: EvalSumcheckProof<K>,
    /// `A(k, ρ)` — limb sums already include the four-square slack.
    pub a_evals: Vec<K>,
    pub c_evals: Vec<K>,
    /// `Σ_pos ã_λ(pos, ρ) → ã_λ(γ, ρ)`.
    pub a_read_sumcheck: EvalSumcheckProof<K>,
    /// `Σ_z ỹ_λ(z, ρ) → ỹ_λ(γ_z, ρ)`.
    pub y_read_sumcheck: EvalSumcheckProof<K>,
}

impl<K: Field> L2NormSumcheckProof<K> {
    /// Carry zerocheck, then composition of `A(k, ρ)` onto the limb reads.
    ///
    /// `0 = Σ_k λ^k (A(k, σ) + c_{k-1}(σ) − B · c_k(σ) − b_k)`,
    /// then `Σ_k λ^k A(k, ρ) = Σ_pos ã_λ(pos, ρ) + Σ_z ỹ_λ(z, ρ)`.
    ///
    /// Returns `(proof, lambda, rho, gamma, gamma_z)`.
    pub fn prove<F>(
        config: &impl FalconProofParameterConfig<F>,
        a: &[Vec<K>],
        c: &[Vec<K>],
        a_reads: &[Vec<K>],
        y_reads: &[Vec<K>],
        alpha: &[K],
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(Self, K, Vec<K>, Vec<K>, Vec<K>), Error>
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("L2NormSumcheckProof::prove");

        let num_signatures = config.num_signatures();
        let mu = num_signatures.ilog2() as usize;
        let num_limbs = config.num_limbs();
        let radix_u = config.radix();
        let n_pos = 2 * config.ring_degree();
        let n_z = 4;

        debug_assert_eq!(alpha.len(), mu);
        debug_assert_eq!(a.len(), num_limbs);
        debug_assert_eq!(c.len(), num_limbs);
        debug_assert_eq!(a_reads.len(), num_limbs);
        debug_assert_eq!(y_reads.len(), num_limbs);
        debug_assert!(a.iter().all(|row| row.len() == num_signatures));
        debug_assert!(c.iter().all(|row| row.len() == num_signatures));
        debug_assert!(a_reads.iter().all(|row| row.len() == num_signatures * n_pos));
        debug_assert!(y_reads.iter().all(|row| row.len() == num_signatures * n_z));

        // sample batching scalar
        let lambda = transcript.squeeze_field_elm();
        let mut lambda_pows = Vec::with_capacity(num_limbs);
        let mut lambda_pow = K::ONE;
        for _ in 0..num_limbs {
            lambda_pows.push(lambda_pow);
            lambda_pow = lambda_pow * lambda;
        }

        // limb decompose beta^2
        let mut beta_digits: Vec<K> = base_b_decomp(config.beta_squared(), radix_u)
            .into_iter()
            .map(|d| K::lift(F::from_canonical_u64(d as u64)))
            .collect();
        beta_digits.resize(num_limbs, K::ZERO);

        // radix value over the field
        let radix = K::lift(F::from_canonical_u64(radix_u as u64));

        // linearly combine the polynomials over the sigma variables only
        // g(σ) = Σ_k λ^k (A(k, σ) + c_{k-1}(σ) − b_k − B · c_k(σ))
        let mut g = vec![K::ZERO; num_signatures];
        for sigma in 0..num_signatures {
            // cache carry in from prev limb, zero on first limb
            let mut c_in = K::ZERO;
            for k in 0..num_limbs {
                g[sigma] +=
                    lambda_pows[k] * (a[k][sigma] + c_in - beta_digits[k] - radix * c[k][sigma]);
                c_in = c[k][sigma];
            }
        }

        let eq_alpha = tensor_expand(alpha);

        // sumcheck (zerocheck) prover over the linearly combined polys
        let mut sc_prover = EvalSumcheckProver::new(g, eq_alpha, K::ZERO, FoldDirection::LowToHigh);

        let mut running_claim = K::ZERO;
        let mut rho = Vec::with_capacity(mu);
        let mut round_msgs = Vec::with_capacity(mu);
        for _ in 0..mu {
            let round_msg = sc_prover.round_msg()?;
            transcript.absorb_field_vec(&round_msg);
            let challenge = transcript.squeeze_field_elm();
            running_claim = check_round_msg_deg_generic(&round_msg, running_claim, challenge, 2);
            sc_prover.bind_variable(challenge)?;
            round_msgs.push(round_msg);
            rho.push(challenge);
        }

        // absorb eq(alpha, rho) and g(rho) eval claims
        let evals = sc_prover.eval_claims()?;
        let eq_alpha_rho = evals[0];
        let g_rho = evals[1];
        transcript.absorb_field_vec(&[eq_alpha_rho, g_rho]);

        // eval claims A(rho), c(rho) for each k
        let eq_rho = tensor_expand(&rho);
        let mut a_evals = Vec::with_capacity(num_limbs);
        let mut c_evals = Vec::with_capacity(num_limbs);
        for k in 0..num_limbs {
            a_evals.push(inner_product(&a[k], &eq_rho));
            c_evals.push(inner_product(&c[k], &eq_rho));
        }
        transcript.absorb_field_vec(&a_evals);
        transcript.absorb_field_vec(&c_evals);

        let mut c_in = K::ZERO;
        let mut expected_g = K::ZERO;
        for k in 0..num_limbs {
            expected_g +=
                lambda_pows[k] * (a_evals[k] + c_in - beta_digits[k] - radix * c_evals[k]);
            c_in = c_evals[k];
        }
        debug_assert_eq!(g_rho, expected_g);
        // last carry c_{L-1} must be zero
        debug_assert_eq!(*c_evals.last().unwrap(), K::ZERO);

        // A(k, ρ) = Σ_pos ã(k, pos, ρ) + Σ_z ỹ(k, z, ρ)
        let mut a_lambda_pos = vec![K::ZERO; n_pos];
        let mut y_lambda_z = vec![K::ZERO; n_z];
        for k in 0..num_limbs {
            for sigma in 0..num_signatures {
                let w = lambda_pows[k] * eq_rho[sigma];
                if w.is_zero() {
                    continue;
                }
                let a_base = sigma * n_pos;
                for pos in 0..n_pos {
                    a_lambda_pos[pos] += w * a_reads[k][a_base + pos];
                }
                let y_base = sigma * n_z;
                for z in 0..n_z {
                    y_lambda_z[z] += w * y_reads[k][y_base + z];
                }
            }
        }
        let sum_a = a_lambda_pos.iter().copied().fold(K::ZERO, |s, x| s + x);
        let sum_y = y_lambda_z.iter().copied().fold(K::ZERO, |s, x| s + x);
        let expected_a = lambda_pows
            .iter()
            .zip(a_evals.iter())
            .fold(K::ZERO, |s, (l, a)| s + *l * *a);
        debug_assert_eq!(sum_a + sum_y, expected_a);

        let log_pos = n_pos.ilog2() as usize;
        let mut sc_a = EvalSumcheckProver::new(
            a_lambda_pos,
            vec![K::ONE; n_pos],
            sum_a,
            FoldDirection::LowToHigh,
        );
        let mut running_a = sum_a;
        let mut gamma = Vec::with_capacity(log_pos);
        let mut a_round_msgs = Vec::with_capacity(log_pos);
        for _ in 0..log_pos {
            let msg = sc_a.round_msg()?;
            transcript.absorb_field_vec(&msg);
            let challenge = transcript.squeeze_field_elm();
            running_a = check_round_msg_deg_generic(&msg, running_a, challenge, 2);
            sc_a.bind_variable(challenge)?;
            a_round_msgs.push(msg);
            gamma.push(challenge);
        }
        let a_evals_sc = sc_a.eval_claims()?;
        transcript.absorb_field_vec(&a_evals_sc);
        debug_assert_eq!(a_evals_sc[0], K::ONE);
        debug_assert_eq!(running_a, a_evals_sc[1]);

        let log_z = n_z.ilog2() as usize;
        let mut sc_y = EvalSumcheckProver::new(
            y_lambda_z,
            vec![K::ONE; n_z],
            sum_y,
            FoldDirection::LowToHigh,
        );
        let mut running_y = sum_y;
        let mut gamma_z = Vec::with_capacity(log_z);
        let mut y_round_msgs = Vec::with_capacity(log_z);
        for _ in 0..log_z {
            let msg = sc_y.round_msg()?;
            transcript.absorb_field_vec(&msg);
            let challenge = transcript.squeeze_field_elm();
            running_y = check_round_msg_deg_generic(&msg, running_y, challenge, 2);
            sc_y.bind_variable(challenge)?;
            y_round_msgs.push(msg);
            gamma_z.push(challenge);
        }
        let y_evals_sc = sc_y.eval_claims()?;
        transcript.absorb_field_vec(&y_evals_sc);
        debug_assert_eq!(y_evals_sc[0], K::ONE);
        debug_assert_eq!(running_y, y_evals_sc[1]);

        Ok((
            Self {
                sumcheck: EvalSumcheckProof {
                    round_msgs,
                    eq_eval_claim: eq_alpha_rho,
                    mle_eval_claim: g_rho,
                },
                a_evals,
                c_evals,
                a_read_sumcheck: EvalSumcheckProof {
                    round_msgs: a_round_msgs,
                    eq_eval_claim: a_evals_sc[0],
                    mle_eval_claim: a_evals_sc[1],
                },
                y_read_sumcheck: EvalSumcheckProof {
                    round_msgs: y_round_msgs,
                    eq_eval_claim: y_evals_sc[0],
                    mle_eval_claim: y_evals_sc[1],
                },
            },
            lambda,
            rho,
            gamma,
            gamma_z,
        ))
    }

    /// Returns `(lambda, rho, gamma, gamma_z)`.
    pub fn verify<F>(
        config: &impl FalconProofParameterConfig<F>,
        alpha: &[K],
        proof: &Self,
        transcript: &mut ProofTranscript<K>,
    ) -> (K, Vec<K>, Vec<K>, Vec<K>)
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("L2NormSumcheckProof::verify");

        let mu = config.num_signatures().ilog2() as usize;
        let num_limbs = config.num_limbs();
        let radix_u = config.radix();
        let log_pos = (2 * config.ring_degree()).ilog2() as usize;
        let log_z = 2;

        // proof data are of correct length
        assert_eq!(alpha.len(), mu);
        assert_eq!(proof.a_evals.len(), num_limbs);
        assert_eq!(proof.c_evals.len(), num_limbs);
        assert_eq!(proof.sumcheck.round_msgs.len(), mu);
        assert_eq!(proof.a_read_sumcheck.round_msgs.len(), log_pos);
        assert_eq!(proof.y_read_sumcheck.round_msgs.len(), log_z);
        assert_eq!(
            proof.sumcheck.round_msgs[0][0] + proof.sumcheck.round_msgs[0][1],
            K::ZERO
        );

        let lambda = transcript.squeeze_field_elm();
        let mut lambda_pows = Vec::with_capacity(num_limbs);
        let mut lambda_pow = K::ONE;
        for _ in 0..num_limbs {
            lambda_pows.push(lambda_pow);
            lambda_pow = lambda_pow * lambda;
        }

        let mut beta_digits: Vec<K> = base_b_decomp(config.beta_squared(), radix_u)
            .into_iter()
            .map(|d| K::lift(F::from_canonical_u64(d as u64)))
            .collect();
        beta_digits.resize(num_limbs, K::ZERO);
        let radix = K::lift(F::from_canonical_u64(radix_u as u64));

        let mut running_claim = K::ZERO;
        let mut rho = Vec::with_capacity(mu);
        for msg in proof.sumcheck.round_msgs.iter() {
            transcript.absorb_field_vec(msg);
            let challenge = transcript.squeeze_field_elm();
            running_claim = check_round_msg_deg_generic(msg, running_claim, challenge, 2);
            rho.push(challenge);
        }

        let expected_eq_alpha_rho = eq_r_eval(alpha, &rho);
        let g_rho = proof.sumcheck.mle_eval_claim;
        transcript.absorb_field_vec(&[proof.sumcheck.eq_eval_claim, g_rho]);

        assert_eq!(proof.sumcheck.eq_eval_claim, expected_eq_alpha_rho);
        assert_eq!(running_claim, expected_eq_alpha_rho * g_rho);

        transcript.absorb_field_vec(&proof.a_evals);
        transcript.absorb_field_vec(&proof.c_evals);

        assert_eq!(*proof.c_evals.last().unwrap(), K::ZERO);

        let mut c_in = K::ZERO;
        let mut expected_g = K::ZERO;
        for k in 0..num_limbs {
            expected_g += lambda_pows[k]
                * (proof.a_evals[k] + c_in - beta_digits[k] - radix * proof.c_evals[k]);
            c_in = proof.c_evals[k];
        }
        assert_eq!(g_rho, expected_g);

        let expected_a = lambda_pows
            .iter()
            .zip(proof.a_evals.iter())
            .fold(K::ZERO, |s, (l, a)| s + *l * *a);

        let sum_a = proof.a_read_sumcheck.round_msgs[0][0] + proof.a_read_sumcheck.round_msgs[0][1];
        let mut running_a = sum_a;
        let mut gamma = Vec::with_capacity(log_pos);
        for msg in &proof.a_read_sumcheck.round_msgs {
            transcript.absorb_field_vec(msg);
            let challenge = transcript.squeeze_field_elm();
            running_a = check_round_msg_deg_generic(msg, running_a, challenge, 2);
            gamma.push(challenge);
        }
        transcript.absorb_field_vec(&[
            proof.a_read_sumcheck.eq_eval_claim,
            proof.a_read_sumcheck.mle_eval_claim,
        ]);
        assert_eq!(proof.a_read_sumcheck.eq_eval_claim, K::ONE);
        assert_eq!(running_a, proof.a_read_sumcheck.mle_eval_claim);

        let sum_y = proof.y_read_sumcheck.round_msgs[0][0] + proof.y_read_sumcheck.round_msgs[0][1];
        let mut running_y = sum_y;
        let mut gamma_z = Vec::with_capacity(log_z);
        for msg in &proof.y_read_sumcheck.round_msgs {
            transcript.absorb_field_vec(msg);
            let challenge = transcript.squeeze_field_elm();
            running_y = check_round_msg_deg_generic(msg, running_y, challenge, 2);
            gamma_z.push(challenge);
        }
        transcript.absorb_field_vec(&[
            proof.y_read_sumcheck.eq_eval_claim,
            proof.y_read_sumcheck.mle_eval_claim,
        ]);
        assert_eq!(proof.y_read_sumcheck.eq_eval_claim, K::ONE);
        assert_eq!(running_y, proof.y_read_sumcheck.mle_eval_claim);
        assert_eq!(sum_a + sum_y, expected_a);

        (lambda, rho, gamma, gamma_z)
    }
}

pub fn base_b_decomp(x: u128, base_b: usize) -> Vec<u64> {
    if x < base_b as u128 {
        return vec![x as u64];
    }
    let mut digits = base_b_decomp(x / base_b as u128, base_b);
    digits.insert(0, (x % base_b as u128) as u64);
    digits
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        falcon::{
            algebraic_check::load_from_test_vectors,
            config::{FalconProofConfig, FalconProofParameterConfig},
            constants::{BETA_SQUARED, BETA_SQUARED_DIGITS, NUM_LIMBS, RADIX},
            lookup_table::{build_decomp_squared_norm_lookup_tables, build_limb_reads},
        },
        field::{FalconOddPrimeTower8, extension_field::ExtensionField, falcon::Fp12289},
    };

    type F = Fp12289;
    type K = FalconOddPrimeTower8;

    fn recombine_limbs(digits: &[u64], base_b: usize) -> u128 {
        digits
            .iter()
            .enumerate()
            .map(|(i, &d)| d as u128 * (base_b as u128).pow(i as u32))
            .sum()
    }

    fn lift_w(w: &[Vec<u64>]) -> Vec<Vec<K>> {
        w.iter()
            .map(|limb| {
                limb.iter()
                    .map(|&x| K::lift(F::from_canonical_u64(x)))
                    .collect()
            })
            .collect()
    }

    fn lift_c(c: &[Vec<i64>]) -> Vec<Vec<K>> {
        c.iter()
            .map(|limb| {
                limb.iter()
                    .map(|&x| {
                        if x >= 0 {
                            K::lift(F::from_canonical_u64(x as u64))
                        } else {
                            -K::lift(F::from_canonical_u64((-x) as u64))
                        }
                    })
                    .collect()
            })
            .collect()
    }

    /// dubious prover lie technique for testing
    enum L2Mutate {
        None,
        WrongAlpha,
        EqEvalClaim,
        MleEvalClaim,
        FirstRoundMsg,
        FinalCEval,
    }

    fn run_l2norm_sc(num_signatures: usize, mutate: L2Mutate) {
        let config = FalconProofConfig::<F>::init_config(512, num_signatures);

        // lookup tables
        let lookup_tables = build_decomp_squared_norm_lookup_tables(&config).unwrap();

        // read test vectors from witness
        let witness = load_from_test_vectors(config.num_signatures);

        // extract s0, s1
        let s0: Vec<F> = witness.s0.iter().flatten().copied().collect();
        let s1: Vec<F> = witness.s1.iter().flatten().copied().collect();

        // limb decomposition
        let a = build_limb_reads(&s0, &s1, &config, &lookup_tables).unwrap();

        // a_k sums over coeff vars
        let mut a_sums = vec![vec![0u64; config.num_limbs]; config.num_signatures];
        for (k, reads) in a.iter().enumerate() {
            for sigma in 0..config.num_signatures {
                let mut sum = 0u64;
                for coeff in 0..(2 * config.ring_degree) {
                    sum += reads[sigma * 2 * config.ring_degree + coeff].to_u64();
                }
                a_sums[sigma][k] = sum;
            }
        }
        let mut beta_squared_digits = base_b_decomp(config.beta_squared, config.radix);
        beta_squared_digits.resize(config.num_limbs, 0);

        // A(k, σ) = Σ_{x,i} ã + slack limb, so the carry identity has no separate w
        let mut a_u64 = vec![vec![0u64; config.num_signatures]; config.num_limbs];
        let mut c_i64 = vec![vec![0i64; config.num_signatures]; config.num_limbs];
        for sigma in 0..config.num_signatures {
            let mut c_in = 0i64;
            for limb in 0..config.num_limbs {
                let beta_limb = beta_squared_digits[limb] as i64;
                let a_limb = a_sums[sigma][limb] as i64;
                let x = a_limb + c_in - beta_limb;
                let slack = (-x).rem_euclid(config.radix as i64) as u64;
                let c_out = (x + slack as i64).div_euclid(config.radix as i64);
                a_u64[limb][sigma] = a_sums[sigma][limb] + slack;
                c_i64[limb][sigma] = c_out;
                c_in = c_out;
            }
            assert_eq!(c_in, 0);
        }

        let a = lift_w(&a_u64);
        let c = lift_c(&c_i64);
        let n_pos = 2 * config.ring_degree;
        let mut a_reads = vec![vec![K::ZERO; config.num_signatures * n_pos]; config.num_limbs];
        for k in 0..config.num_limbs {
            for sigma in 0..config.num_signatures {
                a_reads[k][sigma * n_pos] = a[k][sigma];
            }
        }
        let y_reads = vec![vec![K::ZERO; config.num_signatures * 4]; config.num_limbs];

        // init transcript
        let mut transcript = ProofTranscript::new();

        // squeeze alpha before sc starts
        let alpha = transcript.squeeze_field_vector(config.num_signatures.ilog2() as usize);
        let (mut proof, lambda, rho, _gamma, _gamma_z) = L2NormSumcheckProof::prove(
            &config,
            &a,
            &c,
            &a_reads,
            &y_reads,
            &alpha,
            &mut transcript,
        )
        .unwrap();

        // verify sc (new fresh transcript)
        let mut verifier_transcript = ProofTranscript::new();
        let mut verifier_alpha =
            verifier_transcript.squeeze_field_vector(config.num_signatures.ilog2() as usize);

        match mutate {
            L2Mutate::None => {}
            L2Mutate::WrongAlpha => verifier_alpha[0] += K::ONE,
            L2Mutate::EqEvalClaim => proof.sumcheck.eq_eval_claim += K::ONE,
            L2Mutate::MleEvalClaim => proof.sumcheck.mle_eval_claim += K::ONE,
            L2Mutate::FirstRoundMsg => proof.sumcheck.round_msgs[0][0] += K::ONE,
            L2Mutate::FinalCEval => {
                let last = proof.c_evals.len() - 1;
                proof.c_evals[last] += K::ONE;
            }
        }

        let (verifier_lambda, verifier_rho, _verifier_gamma, _verifier_gamma_z) =
            L2NormSumcheckProof::verify(&config, &verifier_alpha, &proof, &mut verifier_transcript);

        // Invalid mutations panic inside verify above.
        assert_eq!(lambda, verifier_lambda);
        assert_eq!(rho, verifier_rho);
        let verifier_a = &proof.a_evals;
        let verifier_c = &proof.c_evals;

        let eq_rho = tensor_expand(&rho);
        for (k, eval) in verifier_a.iter().enumerate() {
            assert_eq!(*eval, inner_product(&a[k], &eq_rho));
        }
        for (k, eval) in verifier_c.iter().enumerate() {
            assert_eq!(*eval, inner_product(&c[k], &eq_rho));
        }
    }

    #[test]
    fn test_l2_norm_sc_prove_verify_valid() {
        run_l2norm_sc(16, L2Mutate::None);
    }

    #[test]
    #[should_panic]
    fn test_l2_norm_sc_rejects_wrong_alpha() {
        run_l2norm_sc(16, L2Mutate::WrongAlpha);
    }

    #[test]
    #[should_panic]
    fn test_l2_rejects_mutated_eq_eval_claim() {
        run_l2norm_sc(16, L2Mutate::EqEvalClaim);
    }

    #[test]
    #[should_panic]
    fn test_l2_rejects_mutated_mle_eval_claim() {
        run_l2norm_sc(16, L2Mutate::MleEvalClaim);
    }

    #[test]
    #[should_panic]
    fn test_l2_rejects_mutated_first_round_msg() {
        run_l2norm_sc(16, L2Mutate::FirstRoundMsg);
    }

    #[test]
    #[should_panic]
    fn test_l2_rejects_mutated_final_c_eval() {
        run_l2norm_sc(16, L2Mutate::FinalCEval);
    }

    #[test]
    fn test_base_b_decomp_round_trip() {
        assert_eq!(RADIX, 9);
        assert_eq!(NUM_LIMBS, 8);
        assert_eq!(
            recombine_limbs(&base_b_decomp((BETA_SQUARED as u128) - 1, RADIX), RADIX),
            (BETA_SQUARED as u128) - 1
        );
        let mut digits = base_b_decomp(BETA_SQUARED as u128, RADIX);
        digits.resize(NUM_LIMBS, 0);
        assert_eq!(digits, BETA_SQUARED_DIGITS);
        assert_eq!(digits, vec![2, 7, 7, 3, 3, 0, 1, 7]);
        assert_eq!(recombine_limbs(&digits, RADIX), BETA_SQUARED as u128);
    }
}
