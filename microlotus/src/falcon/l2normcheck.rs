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

#[derive(Clone)]
pub struct L2NormSumcheckProof<K: Field> {
    pub sumcheck: EvalSumcheckProof<K>,
    pub w_evals: Vec<K>,
    pub c_evals: Vec<K>,
}

impl<K: Field> L2NormSumcheckProof<K> {
    pub fn prove<F>(
        config: &impl FalconProofParameterConfig<F>,
        a: &[Vec<K>],
        w: &[Vec<K>],
        c: &[Vec<K>],
        alpha: &[K],
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(Self, K, Vec<K>, Vec<K>, K), Error>
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("L2NormSumcheckProof::prove");


        let total_coeffs = 2 * config.ring_degree();
        let log_total_coeffs = total_coeffs.ilog2() as usize;
        let num_signatures = config.num_signatures();
        let mu = num_signatures.ilog2() as usize;
        let num_limbs = config.num_limbs();
        let radix_u = config.radix();

        debug_assert_eq!(alpha.len(), mu);
        debug_assert_eq!(a.len(), num_limbs);
        debug_assert_eq!(w.len(), num_limbs);
        debug_assert_eq!(c.len(), num_limbs);

        // sample batching scalar
        let lambda = transcript.squeeze_field_elm();
        let mut lambda_pows = Vec::with_capacity(num_limbs);
        let mut lambda_pow = K::ONE;
        for _ in 0..num_limbs {
            lambda_pows.push(lambda_pow);
            lambda_pow = lambda_pow * lambda;
        }

        // limb decompose beta^2
        let beta_digits: Vec<K> = base_b_decomp(config.beta_squared() - 1, radix_u)
            .into_iter()
            .map(|d| K::lift(F::from_canonical_u64(d as u64)))
            .collect();

        // radix value over the field
        let radix = K::lift(F::from_canonical_u64(radix_u as u64));

        // linearly combine the polynomials over the sigma variables only
        let mut combined_over_sigma = vec![K::ZERO; num_signatures];
        for sigma in 0..num_signatures {
            // cache carry in from prev limb, zero on first limb
            let mut c_in = K::ZERO;
            // linearly combine
            for k in 0..num_limbs {
                combined_over_sigma[sigma] +=
                    lambda_pows[k] * (w[k][sigma] + c_in - beta_digits[k] - radix * c[k][sigma]);
                c_in = c[k][sigma];
            }
        }

        let eq_alpha = tensor_expand(alpha);


        // linearly combine the polys over x,i,sigma variables
        let mut witness = vec![K::ZERO; num_signatures * total_coeffs];
        let mut transparent = vec![K::ZERO; num_signatures * total_coeffs];
        for sigma in 0..num_signatures {
            for coeff in 0..total_coeffs {
                // batch the a polys w/ lambda pows
                for k in 0..num_limbs {
                    witness[sigma * total_coeffs + coeff] +=
                        lambda_pows[k] * a[k][sigma * total_coeffs + coeff];
                }
                // interpret at collapsing the x, i variables into the first coeff,
                // along w/ the the sigma-only var polys
                if coeff == 0 {
                    witness[sigma * total_coeffs + coeff] += combined_over_sigma[sigma];
                }

                // eq_sigma for all x, i
                transparent[sigma * total_coeffs + coeff] = eq_alpha[sigma];
            }
        }

        // sumcheck (zerocheck) prover over the linearly combined polys
        let mut sc_prover =
            EvalSumcheckProver::new(witness, transparent, K::ZERO, FoldDirection::LowToHigh);

        // sumcheck rounds over the first x, i variables
        let mut running_claim = K::ZERO;

        // sumcheck challenges
        let mut gamma = Vec::with_capacity(log_total_coeffs);
        let mut rho = Vec::with_capacity(mu);
        let mut round_msgs = Vec::with_capacity(log_total_coeffs + mu);

        for round in 0..(log_total_coeffs + mu) {
            // compute round msg and absorb
            let round_msg = sc_prover.round_msg()?;
            transcript.absorb_field_vec(&round_msg);

            // squeeze challenge
            let challenge = transcript.squeeze_field_elm();

            // compute next round claim
            running_claim = check_round_msg_deg_generic(&round_msg, running_claim, challenge, 2);

            // bind variable
            sc_prover.bind_variable(challenge)?;

            // save round msg and challenges
            round_msgs.push(round_msg);
            match round < log_total_coeffs {
                true => gamma.push(challenge),
                false => rho.push(challenge),
            }
        }

        // absorb eq(alpha, rho) eval claim
        // absorb batched a(alpha, rho) eval claims
        let evals = sc_prover.eval_claims()?;
        let eq_alpha_rho = evals[0];
        let eval_claim_rho = evals[1];
        transcript.absorb_field_vec(&[eq_alpha_rho, eval_claim_rho]);

        // eval claims w(rho), c(rho) for each k
        let eq_rho = tensor_expand(&rho);
        let mut w_evals = Vec::with_capacity(num_limbs);
        let mut c_evals = Vec::with_capacity(num_limbs);
        for k in 0..num_limbs {
            w_evals.push(inner_product(&w[k], &eq_rho));
            c_evals.push(inner_product(&c[k], &eq_rho));
        }
        transcript.absorb_field_vec(&w_evals);
        transcript.absorb_field_vec(&c_evals);

        let mut c_in = K::ZERO;
        let mut combined_over_sigma = K::ZERO;
        for k in 0..num_limbs {
            combined_over_sigma +=
                lambda_pows[k] * (w_evals[k] + c_in - beta_digits[k] - radix * c_evals[k]);
            c_in = c_evals[k];
        }

        // terminal_claim - eq_gamma_zero * combined_over_sigma gives
        // the eval of just the a-variables without the sigma-only polys
        // w, c, beta_digits
        let eq_gamma_zero = gamma.iter().fold(K::ONE, |acc, &g| acc * (K::ONE - g));
        let a_eval = eval_claim_rho - eq_gamma_zero * combined_over_sigma;
        transcript.absorb_field_vec(&[a_eval]);

        Ok((
            Self {
                sumcheck: EvalSumcheckProof {
                    round_msgs,
                    eq_eval_claim: eq_alpha_rho,
                    mle_eval_claim: eval_claim_rho,
                },
                w_evals,
                c_evals,
            },
            lambda,
            rho,
            gamma,
            a_eval,
        ))
    }

    /// Returns `(lambda, rho, gamma, a_eval, w_evals, c_evals)`.
    pub fn verify<F>(
        config: &impl FalconProofParameterConfig<F>,
        alpha: &[K],
        proof: &Self,
        transcript: &mut ProofTranscript<K>,
    ) -> (K, Vec<K>, Vec<K>, K, Vec<K>, Vec<K>)
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("L2NormSumcheckProof::verify");

        let log_total_coeffs = (2 * config.ring_degree()).ilog2() as usize;
        let mu = config.num_signatures().ilog2() as usize;
        let num_limbs = config.num_limbs();
        let radix_u = config.radix();
        let num_rounds = log_total_coeffs + mu;

        // proof data are of correct length
        assert_eq!(alpha.len(), mu);
        assert_eq!(proof.w_evals.len(), num_limbs);
        assert_eq!(proof.c_evals.len(), num_limbs);
        assert_eq!(proof.sumcheck.round_msgs.len(), num_rounds);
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

        let mut beta_digits: Vec<K> = base_b_decomp(config.beta_squared() - 1, radix_u)
            .into_iter()
            .map(|d| K::lift(F::from_canonical_u64(d as u64)))
            .collect();
        beta_digits.resize(num_limbs, K::ZERO);
        let radix = K::lift(F::from_canonical_u64(radix_u as u64));

        let mut running_claim = K::ZERO;
        let mut gamma = Vec::with_capacity(log_total_coeffs);
        let mut rho = Vec::with_capacity(mu);
        for (round, msg) in proof.sumcheck.round_msgs.iter().enumerate() {
            transcript.absorb_field_vec(msg);
            let challenge = transcript.squeeze_field_elm();
            running_claim = check_round_msg_deg_generic(msg, running_claim, challenge, 2);
            if round < log_total_coeffs {
                gamma.push(challenge);
            } else {
                rho.push(challenge);
            }
        }

        let expected_eq_alpha_rho = eq_r_eval(alpha, &rho);
        let terminal_claim = proof.sumcheck.mle_eval_claim;
        transcript.absorb_field_vec(&[proof.sumcheck.eq_eval_claim, terminal_claim]);

        assert_eq!(proof.sumcheck.eq_eval_claim, expected_eq_alpha_rho);
        assert_eq!(running_claim, expected_eq_alpha_rho * terminal_claim);

        transcript.absorb_field_vec(&proof.w_evals);
        transcript.absorb_field_vec(&proof.c_evals);

        assert_eq!(*proof.c_evals.last().unwrap(), K::ZERO);

        let mut c_in = K::ZERO;
        let mut combined_over_sigma = K::ZERO;
        for k in 0..num_limbs {
            combined_over_sigma += lambda_pows[k]
                * (proof.w_evals[k] + c_in - beta_digits[k] - radix * proof.c_evals[k]);
            c_in = proof.c_evals[k];
        }

        let eq_gamma_zero = gamma.iter().fold(K::ONE, |acc, &g| acc * (K::ONE - g));
        let a_eval = terminal_claim - eq_gamma_zero * combined_over_sigma;
        transcript.absorb_field_vec(&[a_eval]);

        (
            lambda,
            rho,
            gamma,
            a_eval,
            proof.w_evals.clone(),
            proof.c_evals.clone(),
        )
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
            constants::BETA_SQUARED,
            lookup_table::{build_decomp_squared_norm_lookup_tables, build_limb_reads},
        },
        field::{FalconOddPrimeTower8, extension_field::ExtensionField, falcon::Fp12289},
        pcs::ring_switching::lift_unpacked_mle_coeffs,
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

    fn lift_reads(reads: &[Vec<F>]) -> Vec<Vec<K>> {
        reads
            .iter()
            .map(|r| lift_unpacked_mle_coeffs::<F, K>(r))
            .collect()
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
        let mut beta_squared_digits = base_b_decomp(config.beta_squared - 1, config.radix);
        beta_squared_digits.resize(config.num_limbs, 0);

        // compute slack and carry per digit
        let mut w_u64 = vec![vec![0u64; config.num_signatures]; config.num_limbs];
        let mut c_i64 = vec![vec![0i64; config.num_signatures]; config.num_limbs];
        for sigma in 0..config.num_signatures {
            let mut c_in = 0i64;
            for limb in 0..config.num_limbs {
                let beta_limb = beta_squared_digits[limb] as i64;
                let a_limb = a_sums[sigma][limb] as i64;
                let x = a_limb + c_in - beta_limb;
                let w_limb = (-x).rem_euclid(config.radix as i64) as u64;
                let c_out = (x + w_limb as i64).div_euclid(config.radix as i64);
                w_u64[limb][sigma] = w_limb;
                c_i64[limb][sigma] = c_out;
                c_in = c_out;
            }
            assert_eq!(c_in, 0);
        }

        let a = lift_reads(&a);
        let w = lift_w(&w_u64);
        let c = lift_c(&c_i64);

        // init transcript
        let mut transcript = ProofTranscript::new();

        // squeeze alpha before sc starts
        let alpha = transcript.squeeze_field_vector(config.num_signatures.ilog2() as usize);
        let (mut proof, lambda, rho, gamma, a_eval) =
            L2NormSumcheckProof::prove(&config, &a, &w, &c, &alpha, &mut transcript).unwrap();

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

        let (verifier_lambda, verifier_rho, verifier_gamma, verifier_a, verifier_w, verifier_c) =
            L2NormSumcheckProof::verify(&config, &verifier_alpha, &proof, &mut verifier_transcript);

        // Invalid mutations panic inside verify above.
        assert_eq!(lambda, verifier_lambda);
        assert_eq!(rho, verifier_rho);
        assert_eq!(gamma, verifier_gamma);
        assert_eq!(a_eval, verifier_a);
        assert_eq!(proof.w_evals, verifier_w);
        assert_eq!(proof.c_evals, verifier_c);

        // check evals
        let eq_rho = tensor_expand(&rho);
        let eq_gamma = tensor_expand(&gamma);
        let mut lambda_pows = Vec::with_capacity(config.num_limbs);
        let mut lambda_pow = K::ONE;
        for _ in 0..config.num_limbs {
            lambda_pows.push(lambda_pow);
            lambda_pow = lambda_pow * lambda;
        }

        for (k, eval) in verifier_w.iter().enumerate() {
            assert_eq!(*eval, inner_product(&w[k], &eq_rho));
        }
        for (k, eval) in verifier_c.iter().enumerate() {
            assert_eq!(*eval, inner_product(&c[k], &eq_rho));
        }

        let total_coeffs = 2 * config.ring_degree;
        let mut eq_joint = Vec::with_capacity(config.num_signatures * total_coeffs);
        for sigma in 0..config.num_signatures {
            for coeff in 0..total_coeffs {
                eq_joint.push(eq_rho[sigma] * eq_gamma[coeff]);
            }
        }
        let mut expected_a = K::ZERO;
        for k in 0..config.num_limbs {
            expected_a += lambda_pows[k] * inner_product(&a[k], &eq_joint);
        }
        assert_eq!(verifier_a, expected_a);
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
        assert_eq!(
            recombine_limbs(&base_b_decomp((BETA_SQUARED as u128) - 1, 8), 8),
            (BETA_SQUARED as u128) - 1
        );
    }
}
