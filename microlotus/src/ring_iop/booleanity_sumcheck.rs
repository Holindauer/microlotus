use crate::{
    field::{field::Field, extension_field::ExtensionField},
    sumcheck::{
        sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic},
        bivariate_mlecheck::BivariateMLECheckProver,
    },
    ring_iop::ring_ops::f_circulant_matrix,
    core::{
        transcript::{ProverTranscript, VerifierTranscript}, utils::Error,
        utils::{tensor_expand, inner_product, fold_mle_high_to_low, fold_mle_low_to_high},
    }
};

// Sumcheck for \sum f(x) (f(x) - 1) = 0
// This impl is mostly here for testing, the main purpose is for use in the swifft sumcheck
pub struct BooleanitySumcheck<F: Field> { 
    pub mle: Vec<F>,
    pub fold_direction: FoldDirection,
    round: usize,
}

impl<F: Field> BooleanitySumcheck<F> {
    pub fn new(mle: Vec<F>, fold_direction: FoldDirection) -> Self {
        Self { mle, fold_direction, round: 0 }
    }
}

impl<F: Field> SumcheckProver<F> for BooleanitySumcheck<F> {
    fn execute(&mut self) -> Result<Vec<F>, Error> {
        booleanity_sumcheck_round_msg(&self.mle, self.fold_direction)
    }
    
    fn fold(&mut self, challenge: F) -> Result<(), Error> {
        match self.fold_direction {
            FoldDirection::HighToLow => { fold_mle_high_to_low(&mut self.mle, challenge); }
            FoldDirection::LowToHigh => { fold_mle_low_to_high(&mut self.mle, challenge); }
        }
        self.round += 1;
        Ok(())
    }
    
    fn finalize(self) -> Result<Vec<F>, Error> {
        debug_assert_eq!(self.mle.len(), 1);
        Ok(vec![self.mle[0]])
    }
}

pub fn booleanity_sumcheck_round_msg<F: Field>(mle: &[F], fold_direction: FoldDirection) -> Result<Vec<F>, Error> {
    let cur_len = mle.len();
        let n_half = cur_len >> 1;

        let two = F::ONE + F::ONE;

        let (g_at_0, g_at_1, g_at_alpha) = match fold_direction {
            FoldDirection::HighToLow => {
                let (mut g_at_0, mut g_at_1, mut g_at_alpha) = (F::ZERO, F::ZERO, F::ZERO);
                for i in 0..n_half {
                    let mle_lo = mle[i];
                    let mle_hi = mle[n_half + i];

                    g_at_0 += mle_lo * (mle_lo - F::ONE);
                    g_at_1 += mle_hi * (mle_hi - F::ONE);

                    let mle_alpha = mle_lo + two * (mle_hi - mle_lo);
                    g_at_alpha += mle_alpha * (mle_alpha - F::ONE);
                }

                (g_at_0, g_at_1, g_at_alpha)
            }
            FoldDirection::LowToHigh => {
                let (mut g_at_0, mut g_at_1, mut g_at_alpha) = (F::ZERO, F::ZERO, F::ZERO);
                for i in 0..n_half {
                    let mle_lo = mle[i << 1];
                    let mle_hi = mle[(i << 1) | 1];

                    g_at_0 += mle_lo * (mle_lo - F::ONE);
                    g_at_1 += mle_hi * (mle_hi - F::ONE);

                    let mle_alpha = mle_lo + two * (mle_hi - mle_lo);
                    g_at_alpha += mle_alpha * (mle_alpha - F::ONE);
                }

                (g_at_0, g_at_1, g_at_alpha)
            }
        };

        Ok(vec![g_at_0, g_at_1, g_at_alpha])
}

#[cfg(test)]
#[allow(non_snake_case)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::Fp257, odd_prime_tower::OddPrimeTower16, field::Field},
        core::utils::{tensor_expand, inner_product},
        ring_iop::ring_ops::{circulant_matrix_ring_mul, f_circulant_matrix, ring_mul_negacyclic_ntt},
    };

    type F = Fp257;
    type K = OddPrimeTower16<F>;

    // drives the sumcheck interactive protocol, returning the final round message
    fn drive_booleanity_sumcheck_interactive(prover: BooleanitySumcheck<F>, n_vars: usize, challenges: &[F]) -> F {
        let mut claim = F::ZERO;
        let mut prover = prover;

        for round in 0..n_vars {
            let g = prover.execute().unwrap();
            claim = check_round_msg_consistency_quadratic(&g, claim, challenges[round]);
            prover.fold(challenges[round]).unwrap();
        }

        // final sumcheck check
        let final_msg = prover.finalize().unwrap();
        assert_eq!(final_msg[0] * (final_msg[0] - F::ONE), claim, "final product check failed");

        final_msg[0]
    }

    #[test]
    fn test_booleanity_sumcheck_valid() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let log_n = 4;
        let n = 1 << log_n;

        // valid boolean mle
        let boolean_mle = (0..n).map(|i| if i % 2 == 0 { F::ONE } else { F::ZERO }).collect::<Vec<F>>();

        // setup sumcheck prover
        let mut transcript = ProverTranscript::<F>::new();
        let booleanity_sumcheck: BooleanitySumcheck<F> = BooleanitySumcheck::new(boolean_mle.clone(), FoldDirection::HighToLow);

        let folding_challenges = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let final_claim = drive_booleanity_sumcheck_interactive(booleanity_sumcheck, log_n, &folding_challenges);

        // rev for eval
        let mut rev_folding_challenges = folding_challenges.to_vec();
        rev_folding_challenges.reverse();
        let eq_rev_folding_challenges = tensor_expand(&rev_folding_challenges);
        let eval = inner_product(&boolean_mle, &eq_rev_folding_challenges);

        // check eval claim at the end is correct
        assert_eq!(final_claim, eval);
    }

    #[test]
    #[should_panic]
    fn test_booleanity_sumcheck_invalid() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let log_n = 4;
        let n = 1 << log_n;

        // valid boolean mle
        let boolean_mle = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // setup sumcheck prover
        let mut transcript = ProverTranscript::<F>::new();
        let booleanity_sumcheck: BooleanitySumcheck<F> = BooleanitySumcheck::new(boolean_mle.clone(), FoldDirection::HighToLow);

        let folding_challenges = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let final_claim = drive_booleanity_sumcheck_interactive(booleanity_sumcheck, log_n, &folding_challenges);

        // rev for eval
        let mut rev_folding_challenges = folding_challenges.to_vec();
        rev_folding_challenges.reverse();
        let eq_rev_folding_challenges = tensor_expand(&rev_folding_challenges);
        let eval = inner_product(&boolean_mle, &eq_rev_folding_challenges);

        // check eval claim at the end is correct
        assert_eq!(final_claim, eval);
    }
}