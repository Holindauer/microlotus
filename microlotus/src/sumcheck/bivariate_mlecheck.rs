#[allow(unused_imports)]
#[cfg(feature = "parallel")]
use rayon::prelude::*;

use crate::{
    core::{utils::{fold_mle_high_to_low, fold_mle_low_to_high, Error}, parallel},
    profile, field::field::Field, 
    sumcheck::sumcheck::{SumcheckProver, FoldDirection}
};

/// Bivariate MLECheck prover for the composition A * B
#[derive(Clone, Debug)]
pub struct BivariateMLECheckProver<F: Field> {
    pub mle: Vec<F>,
    pub transparent_mle: Vec<F>,
    pub fold_direction: FoldDirection,
    pub claim: F,
    round: usize,
}

impl<F: Field> BivariateMLECheckProver<F> {
    pub fn new(
        mle: Vec<F>,
        transparent_mle: Vec<F>,
        claim: F, 
        fold_direction: FoldDirection
    ) -> Self {
        profile!("BivariateMLECheckProver::new");
        debug_assert_eq!(mle.len(), transparent_mle.len());

        Self {mle, transparent_mle, fold_direction, claim, round: 0}
    }
    
    pub fn sum_composition(mle: &[F], transparent_mle: &[F]) -> F {
        profile!("BivariateMLECheckProver::sum_composition");

        (0..mle.len()).fold(F::ZERO, |sum, i| sum + mle[i] * transparent_mle[i])
    }
}

impl<F: Field> SumcheckProver<F> for BivariateMLECheckProver<F> {
    
    fn execute(&mut self) -> Result<Vec<F>, Error> {
        profile!("BivariateMLECheckProver::execute");
        
        let cur_len = self.mle.len();
        let n_half = cur_len >> 1;

        let two = F::ONE + F::ONE;
        const MIN_PARALLEL_SIZE: usize = 1 << 12;

        let (g_at_0, g_at_1, g_at_alpha) = match self.fold_direction {
            FoldDirection::HighToLow => {
                if cur_len >= MIN_PARALLEL_SIZE {
                    #[cfg(feature = "parallel")] {
                        (0..n_half)
                            .into_par_iter()
                            .fold(
                                || (F::ZERO, F::ZERO, F::ZERO),
                                |(mut g0, mut g1, mut ga), i| {
                                    profile!("BivariateMLECheckProver::execute_parallel_hot_loop");
                                    
                                    let a_lo = self.mle[i];
                                    let a_hi = self.mle[n_half + i];
                                    let b_lo = self.transparent_mle[i];
                                    let b_hi = self.transparent_mle[n_half + i];

                                    let da = a_hi - a_lo;
                                    let db = b_hi - b_lo;

                                    g0 += a_lo * b_lo;
                                    g1 += a_hi * b_hi;

                                    let a_alpha = a_lo + two * da;
                                    let b_alpha = b_lo + two * db;
                                    ga += a_alpha * b_alpha;

                                    (g0, g1, ga)
                                }
                            )
                            .reduce(
                                || (F::ZERO, F::ZERO, F::ZERO),
                                |(g0_a, g1_a, ga_a), (g0_b, g1_b, ga_b)| {
                                    (g0_a + g0_b, g1_a + g1_b, ga_a + ga_b)
                                }
                            )
                    }
                    #[cfg(not(feature = "parallel"))] {
                        let (mut g_at_0, mut g_at_1, mut g_at_alpha) = (F::ZERO, F::ZERO, F::ZERO);
                        for i in 0..n_half {
                            let a_lo = self.mle[i];
                            let a_hi = self.mle[n_half + i];
                            let b_lo = self.transparent_mle[i];
                            let b_hi = self.transparent_mle[n_half + i];

                            let da = a_hi - a_lo;
                            let db = b_hi - b_lo;

                            g_at_0 += a_lo * b_lo;
                            g_at_1 += a_hi * b_hi;

                            let a_alpha = a_lo + two * da;
                            let b_alpha = b_lo + two * db;
                            g_at_alpha += a_alpha * b_alpha;
                        }
                        (g_at_0, g_at_1, g_at_alpha)
                    }
                } else {
                    let (mut g_at_0, mut g_at_1, mut g_at_alpha) = (F::ZERO, F::ZERO, F::ZERO);
                    for i in 0..n_half {
                        let a_lo = self.mle[i];
                        let a_hi = self.mle[n_half + i];
                        let b_lo = self.transparent_mle[i];
                        let b_hi = self.transparent_mle[n_half + i];

                        let da = a_hi - a_lo;
                        let db = b_hi - b_lo;

                        g_at_0 += a_lo * b_lo;
                        g_at_1 += a_hi * b_hi;

                        let a_alpha = a_lo + two * da;
                        let b_alpha = b_lo + two * db;
                        g_at_alpha += a_alpha * b_alpha;
                    }
                    (g_at_0, g_at_1, g_at_alpha)
                }
            }
            FoldDirection::LowToHigh => {
                if cur_len >= MIN_PARALLEL_SIZE {
                    #[cfg(feature = "parallel")] {
                        (0..n_half)
                            .into_par_iter()
                            .fold(
                                || (F::ZERO, F::ZERO, F::ZERO),
                                |(mut g0, mut g1, mut ga), i| {
                                    profile!("BivariateMLECheckProver::execute_parallel_hot_loop");

                                    let a_lo = self.mle[i << 1];
                                    let a_hi = self.mle[(i << 1) | 1];
                                    let b_lo = self.transparent_mle[i << 1];
                                    let b_hi = self.transparent_mle[(i << 1) | 1];

                                    let da = a_hi - a_lo;
                                    let db = b_hi - b_lo;

                                    g0 += a_lo * b_lo;
                                    g1 += a_hi * b_hi;

                                    let a_alpha = a_lo + two * da;
                                    let b_alpha = b_lo + two * db;
                                    ga += a_alpha * b_alpha;

                                    (g0, g1, ga)
                                }
                            )
                            .reduce(
                                || (F::ZERO, F::ZERO, F::ZERO),
                                |(g0_a, g1_a, ga_a), (g0_b, g1_b, ga_b)| {
                                    (g0_a + g0_b, g1_a + g1_b, ga_a + ga_b)
                                }
                            )
                    }
                    #[cfg(not(feature = "parallel"))] {
                        let (mut g_at_0, mut g_at_1, mut g_at_alpha) = (F::ZERO, F::ZERO, F::ZERO);
                        for i in 0..n_half {                    
                            let a_lo = self.mle[i << 1];
                            let a_hi = self.mle[(i << 1) | 1];
                            let b_lo = self.transparent_mle[i << 1];
                            let b_hi = self.transparent_mle[(i << 1) | 1];

                            let da = a_hi - a_lo;
                            let db = b_hi - b_lo;

                            g_at_0 += a_lo * b_lo;
                            g_at_1 += a_hi * b_hi;

                            let a_alpha = a_lo + two * da;
                            let b_alpha = b_lo + two * db;
                            g_at_alpha += a_alpha * b_alpha;
                        }
                        (g_at_0, g_at_1, g_at_alpha)
                    }
                } else {
                    let (mut g_at_0, mut g_at_1, mut g_at_alpha) = (F::ZERO, F::ZERO, F::ZERO);
                    for i in 0..n_half {                    
                        let a_lo = self.mle[i << 1];
                        let a_hi = self.mle[(i << 1) | 1];
                        let b_lo = self.transparent_mle[i << 1];
                        let b_hi = self.transparent_mle[(i << 1) | 1];

                        let da = a_hi - a_lo;
                        let db = b_hi - b_lo;

                        g_at_0 += a_lo * b_lo;
                        g_at_1 += a_hi * b_hi;

                        let a_alpha = a_lo + two * da;
                        let b_alpha = b_lo + two * db;
                        g_at_alpha += a_alpha * b_alpha;
                    }
                    (g_at_0, g_at_1, g_at_alpha)
                }
            }
        };

        Ok(vec![g_at_0, g_at_1, g_at_alpha])
    }
    
    fn fold(&mut self, challenge: F) -> Result<(), Error> {
        profile!("MleCheckProver::fold");
        
        match self.fold_direction {
            FoldDirection::HighToLow => {
                parallel::maybe_join2(
                    || fold_mle_high_to_low(&mut self.mle, challenge),
                    || fold_mle_high_to_low(&mut self.transparent_mle, challenge),
                );
            }
            FoldDirection::LowToHigh => {
                parallel::maybe_join2(
                    || fold_mle_low_to_high(&mut self.mle, challenge),
                    || fold_mle_low_to_high(&mut self.transparent_mle, challenge),
                );
            }
        }
        
        self.round += 1;
        Ok(())
    }

    
    fn finalize(self) -> Result<Vec<F>, Error> {
        profile!("MleCheckProver::finalize");
        debug_assert_eq!(self.mle.len(), 1);
        debug_assert_eq!(self.transparent_mle.len(), 1);

        Ok(vec![self.mle[0], self.transparent_mle[0]])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::baby_bear::BabyBearField,
        core::{utils::{inner_product, tensor_expand}, test_utils::random_mle},
        sumcheck::sumcheck::check_round_msg_consistency_quadratic,
    };
    use rand::{rngs::StdRng, SeedableRng};

    type F = BabyBearField;

    const NUM_MLES: usize = 2;
    const N_VARS: usize = 8;

    // drives the sumcheck interactive protocol, returning the final round message
    fn drive_sumcheck_interactive(prover: BivariateMLECheckProver<F>, n_vars: usize, challenges: &[F]) -> F {
        let mut claim = prover.claim;
        let mut prover = prover;

        for round in 0..n_vars {
            let g = prover.execute().unwrap();
            let next_claim = check_round_msg_consistency_quadratic(&g, claim, challenges[round]);
            prover.fold(challenges[round]).unwrap();
            claim = next_claim;
        }

        // final sumcheck check
        let final_msg = prover.finalize().unwrap();
        let final_claim = final_msg[0] * final_msg[1];
        assert_eq!(final_claim, claim, "final product check failed");

        final_claim
    }

    fn setup_mlecheck(
        fold_direction: FoldDirection,
        valid_claim: bool,
    ) -> (BivariateMLECheckProver<F>, Vec<Vec<F>>, Vec<F>) {
        let mut rng = StdRng::seed_from_u64(0);

        let composition = (0..NUM_MLES)
            .map(|_| random_mle(&mut rng, N_VARS))
            .collect::<Vec<Vec<F>>>();

        let challenges = (0..N_VARS).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // if the claim is valid, sum correctly, otherwise dubiously modify the claim
        let claim = if valid_claim {
            BivariateMLECheckProver::<F>::sum_composition(&composition[0], &composition[1])
        } else {
            BivariateMLECheckProver::<F>::sum_composition(&composition[0], &composition[1]) + F::ONE
        };

        let prover = BivariateMLECheckProver::new(composition[0].clone(), composition[1].clone(), claim, fold_direction);

        (prover, composition, challenges)
    }

    // manually evaluate the evaluation of the composition at the random point
    fn manual_sum_evaluation(
        composition: &[Vec<F>],
        challenges: &[F],
        fold_direction: FoldDirection,
    ) -> F {
        let challenges_for_eq: Vec<F> = match fold_direction {
            // if we're folding high to low, we need to reverse the challenge order
            FoldDirection::HighToLow => challenges.iter().cloned().rev().collect(),
            FoldDirection::LowToHigh => challenges.iter().cloned().collect(),
        };
        let eq = tensor_expand(&challenges_for_eq);

        // Compute A(r) and B(r) separately, then multiply
        let a_r = inner_product(&eq, &composition[0]);
        let b_r = inner_product(&eq, &composition[1]);
        a_r * b_r
    }

    #[test]
    fn test_mlecheck_high_to_low_valid() {
        let valid_claim = true;
        let (prover, composition, challenges) =
            setup_mlecheck(FoldDirection::HighToLow, valid_claim);
        let final_claim = drive_sumcheck_interactive(prover, N_VARS, &challenges);

        let manual_eval =
            manual_sum_evaluation(&composition, &challenges, FoldDirection::HighToLow);
        assert_eq!(final_claim, manual_eval);
    }

    #[test]
    #[should_panic]
    fn test_mlecheck_high_to_low_invalid() {
        let valid_claim = false;
        let (prover, composition, challenges) =
            setup_mlecheck(FoldDirection::HighToLow, valid_claim);
        let final_claim = drive_sumcheck_interactive(prover, N_VARS, &challenges);

        let manual_eval =
            manual_sum_evaluation(&composition, &challenges, FoldDirection::HighToLow);
        assert_eq!(final_claim, manual_eval);
    }

    #[test]
    fn test_mlecheck_low_to_high_valid() {
        let valid_claim = true;
        let (prover, composition, challenges) =
            setup_mlecheck(FoldDirection::LowToHigh, valid_claim);
        let final_claim = drive_sumcheck_interactive(prover, N_VARS, &challenges);

        let manual_eval =
            manual_sum_evaluation(&composition, &challenges, FoldDirection::LowToHigh);
        assert_eq!(final_claim, manual_eval);
    }

    #[test]
    #[should_panic]
    fn test_mlecheck_low_to_high_invalid() {
        let valid_claim = false;
        let (prover, composition, challenges) =
            setup_mlecheck(FoldDirection::LowToHigh, valid_claim);
        let final_claim = drive_sumcheck_interactive(prover, N_VARS, &challenges);

        let manual_eval =
            manual_sum_evaluation(&composition, &challenges, FoldDirection::LowToHigh);
        assert_eq!(final_claim, manual_eval);
    }
}
