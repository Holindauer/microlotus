use crate::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
    core::{test_utils::random_mle, utils::{tensor_expand, inner_product, Error}, transcript::{ProverTranscript, VerifierTranscript}},
    sumcheck::{sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic}, bivariate_mlecheck::BivariateMLECheckProver},
};
use std::marker::PhantomData;


// algorithm 4: https://eprint.iacr.org/2022/1355.pdf
pub struct HyperPlonkMultiOpen<F: Field> {
    s: F,
    mlecheck_prover: BivariateMLECheckProver<F>,
    log_n_aggregate_mle: usize,
}

impl<F: Field> HyperPlonkMultiOpen<F> {
    /// Assumes the transcript already contains commitments to each polynomial
    pub fn commit(
        polynomials: &Vec<Vec<F>>,
        eval_points: &Vec<Vec<F>>,
        eval_claims: &Vec<F>,
        fold_direction: FoldDirection,
        transcript: &mut ProverTranscript<F>,
    ) -> Self {
        let num_polynomials = polynomials.len();
        let log_num_polynomials = num_polynomials.ilog2() as usize;
        let n = polynomials[0].len();

        let eq_eval_points: Vec<Vec<F>> = 
            eval_points.iter().map(|eval_point| tensor_expand(eval_point)).collect();

        // sample verifier challenges
        let zerocheck_challenge = transcript.sample_field_vector(log_num_polynomials);
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenge);

        // construct aggregate mles
        let mut g_i_b = vec![F::ZERO; num_polynomials * n];
        let mut eq_constructed = vec![F::ZERO; num_polynomials * n];
        for i in 0..num_polynomials {
            for b in 0..n {
                g_i_b[i * n + b] = polynomials[i][b] * eq_zerocheck_challenge[i]; 
                eq_constructed[i * n + b] = eq_eval_points[i][b];
            }
        }

        // sum claim
        let s = (0..num_polynomials)
            .map(|i| eq_zerocheck_challenge[i] * eval_claims[i])
            .fold(F::ZERO, |acc, x| acc + x);

        debug_assert_eq!(inner_product(&g_i_b, &eq_constructed), s);

        let log_n_aggregate_mle = g_i_b.len().ilog2() as usize;

        let mlecheck_prover = BivariateMLECheckProver::new(
            g_i_b, eq_constructed, s, fold_direction);

        Self { s, mlecheck_prover, log_n_aggregate_mle }
    }

    pub fn prove(mut self, transcript: &mut ProverTranscript<F>) -> Result<(F, Vec<F>), Error> {
        let mut claim = self.s;

        let mut challenges = Vec::with_capacity(self.log_n_aggregate_mle);

        for i in 0..self.log_n_aggregate_mle {
            let g = self.execute().unwrap();
            transcript.write_field_vec(&g);

            challenges.push(transcript.sample_field_elm());
            claim = check_round_msg_consistency_quadratic(&g, claim, challenges[i]);
            self.fold(challenges[i]).unwrap();
        }

        // write final sumcheck check to transcript
        let final_msg = self.finalize().unwrap();
        transcript.write_field_vec(&final_msg);

        let final_claim = final_msg[0] * final_msg[1];
        assert_eq!(final_claim, claim, "final product check failed");
        
        Ok((final_claim, challenges))
    }

    pub fn verify(
        eval_claims: &Vec<F>, 
        eq_eval_points: &Vec<Vec<F>>, 
        log_n: usize, 
        log_n_polys: usize, 
        transcript: &mut VerifierTranscript<F>
    ) {
        let num_polynomials = 1 << log_n_polys;
        let n = 1 << log_n;

        let zerocheck_challenge = transcript.sample_field_vector(log_n_polys);
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenge);

        // compute expected sum claim from evals
        let s = (0..num_polynomials)
            .map(|i| eq_zerocheck_challenge[i] * eval_claims[i])
            .fold(F::ZERO, |acc, x| acc + x);

        // construct aggregate eq 
        let mut eq_constructed = vec![F::ZERO; num_polynomials * n];
        for i in 0..num_polynomials {
            for b in 0..n {
                eq_constructed[i * n + b] = eq_eval_points[i][b];
            }
        }
    
        let log_n_aggregate_mle = log_n + log_n_polys;

        let mut challenges = Vec::with_capacity(log_n_aggregate_mle);
        let mut claim = s;
        for i in 0..log_n_aggregate_mle {
            let g = transcript.read_field_vec();
            challenges.push(transcript.sample_field_elm());
            claim = check_round_msg_consistency_quadratic(&g, claim, challenges[i]);
        }

        // evaluate the eq at the challenge
        let eq_challengs = tensor_expand(&challenges);
        let eq_eval = inner_product(&eq_challengs, &eq_constructed);
    }
}

impl<F: Field> SumcheckProver<F> for HyperPlonkMultiOpen<F> {
    fn execute(&mut self) -> Result<Vec<F>, Error> {
        self.mlecheck_prover.execute()
    }
    fn fold(&mut self, challenge: F) -> Result<(), Error> {
        self.mlecheck_prover.fold(challenge)
    }
    fn finalize(self) -> Result<Vec<F>, Error> {
        self.mlecheck_prover.finalize()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        core::{test_utils::random_mle, utils::{tensor_expand, inner_product}},
    };
    use rand::{SeedableRng, rngs::StdRng};

    const LOG_NUM_POLYNOMIALS: usize = 2;
    const NUM_POLYNOMIALS: usize = 1 << LOG_NUM_POLYNOMIALS;
    const LOG_N: usize = 8;
    const N: usize = 1 << LOG_N;

    type F = FermatPrimeField;
    type K = FermatTower<F>;

    #[test]
    fn test() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let polynomials: Vec<Vec<K>> = 
            (0..NUM_POLYNOMIALS).map(|_| random_mle::<K>(&mut rng, LOG_N) ).collect();

        let eval_points: Vec<Vec<K>> = 
            (0..NUM_POLYNOMIALS).map(|_| 
                (0..LOG_N).map(|_| K::random(&mut rng)).collect()
            ).collect();

        let eq_eval_points: Vec<Vec<K>> = 
            eval_points.iter().map(|eval_point| tensor_expand(eval_point)).collect();

        let eval_claims: Vec<K> = 
            eq_eval_points.iter().enumerate().map(|(i, eq_eval_point)| 
                inner_product(eq_eval_point, &polynomials[i])).collect();

        let mut transcript = ProverTranscript::<K>::new(0u64);
        let fold_direction = FoldDirection::HighToLow;

        let hyperplonk_multi_open = HyperPlonkMultiOpen::<K>::commit(
            &polynomials,
            &eval_points,
            &eval_claims,
            fold_direction,
            &mut transcript,
        );

        let (final_claim, challenges) = hyperplonk_multi_open.prove(&mut transcript).unwrap();

        let mut verifier_transcript = transcript.to_verifier();
        HyperPlonkMultiOpen::<K>::verify(
            &eval_claims, &eq_eval_points, LOG_N, LOG_NUM_POLYNOMIALS, &mut verifier_transcript);


        
    }

    #[test]
    fn test_hyperplonk_multi_open_sumcheck_identity() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let polynomials: Vec<Vec<K>> = 
            (0..NUM_POLYNOMIALS).map(|_| random_mle::<K>(&mut rng, LOG_N) ).collect();

        let eval_points: Vec<Vec<K>> = 
            (0..NUM_POLYNOMIALS).map(|_| 
                (0..LOG_N).map(|_| K::random(&mut rng)).collect()
            ).collect();

        let eq_eval_points: Vec<Vec<K>> = 
            eval_points.iter().map(|eval_point| tensor_expand(eval_point)).collect();

        let eval_claims: Vec<K> = 
            eq_eval_points.iter().enumerate().map(|(i, eq_eval_point)| 
                inner_product(eq_eval_point, &polynomials[i])).collect();

        let zerocheck_challenge = (0..NUM_POLYNOMIALS).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenge);

        let mut sum = K::ZERO;
        for i in 0..NUM_POLYNOMIALS {
            let eq_zerocheck_challenge_i = eq_zerocheck_challenge[i];

            let mut inner_sum = K::ZERO;
            for b in 0..N {
                inner_sum += polynomials[i][b] * eq_eval_points[i][b];
            }

            sum += (inner_sum - eval_claims[i]) * eq_zerocheck_challenge_i;
        }

        assert_eq!(sum, K::ZERO);
    }

    #[test]
    fn test_hyperplonk_multi_open_arithmetized_sumcheck_identity() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let polynomials: Vec<Vec<K>> = 
            (0..NUM_POLYNOMIALS).map(|_| random_mle::<K>(&mut rng, LOG_N) ).collect();

        let eval_points: Vec<Vec<K>> = 
            (0..NUM_POLYNOMIALS).map(|_| 
                (0..LOG_N).map(|_| K::random(&mut rng)).collect()
            ).collect();

        let eq_eval_points: Vec<Vec<K>> = 
            eval_points.iter().map(|eval_point| tensor_expand(eval_point)).collect();

        let eval_claims: Vec<K> = 
            eq_eval_points.iter().enumerate().map(|(i, eq_eval_point)| 
                inner_product(eq_eval_point, &polynomials[i])).collect();

        let zerocheck_challenge = (0..LOG_NUM_POLYNOMIALS).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenge); 

        let mut g_i_b = vec![vec![K::ZERO; N]; NUM_POLYNOMIALS];
        for i in 0..NUM_POLYNOMIALS {
            for b in 0..N {
                g_i_b[i][b] = polynomials[i][b] * eq_zerocheck_challenge[i]; 
            }
        }

        let s = (0..NUM_POLYNOMIALS)
            .map(|i| eq_zerocheck_challenge[i] * eval_claims[i])
            .fold(K::ZERO, |acc, x| acc + x);

        let lhs = (0..NUM_POLYNOMIALS).fold(K::ZERO, |acc_i, i| {
            acc_i + (0..N).fold(K::ZERO, |acc_b, b| acc_b + g_i_b[i][b] * eq_eval_points[i][b])
        });

        assert_eq!(lhs - s, K::ZERO);
    }

    #[test]
    fn test_arithmetized_sumcheck_identity() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let polynomials: Vec<Vec<K>> = 
            (0..NUM_POLYNOMIALS).map(|_| random_mle::<K>(&mut rng, LOG_N) ).collect();

        let eval_points: Vec<Vec<K>> = 
            (0..NUM_POLYNOMIALS).map(|_| 
                (0..LOG_N).map(|_| K::random(&mut rng)).collect()
            ).collect();

        let eq_eval_points: Vec<Vec<K>> = 
            eval_points.iter().map(|eval_point| tensor_expand(eval_point)).collect();

        let eval_claims: Vec<K> = 
            eq_eval_points.iter().enumerate().map(|(i, eq_eval_point)| 
                inner_product(eq_eval_point, &polynomials[i])).collect();

        let zerocheck_challenge = (0..LOG_NUM_POLYNOMIALS).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenge); 



        let mut g_i_b = vec![vec![K::ZERO; N]; NUM_POLYNOMIALS];
        for i in 0..NUM_POLYNOMIALS {
            for b in 0..N {
                g_i_b[i][b] = polynomials[i][b] * eq_zerocheck_challenge[i]; 
            }
        }

        let mut eq_constructed = vec![vec![K::ZERO; N]; NUM_POLYNOMIALS];
        for i in 0..NUM_POLYNOMIALS {
            for b in 0..N {
                eq_constructed[i][b] = eq_eval_points[i][b];
            }
        }

        let s = (0..NUM_POLYNOMIALS)
            .map(|i| eq_zerocheck_challenge[i] * eval_claims[i])
            .fold(K::ZERO, |acc, x| acc + x);

        let mut sum = K::ZERO;
        for i in 0..NUM_POLYNOMIALS {
            for b in 0..N {
                sum += g_i_b[i][b] * eq_constructed[i][b];
            }
        }

        assert_eq!(sum, s);
    }
}