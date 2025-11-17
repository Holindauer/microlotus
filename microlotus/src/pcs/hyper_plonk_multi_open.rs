use crate::{
    field::field::Field,
    pcs::pcs::PCSProver,
    iopp::merkle_tree::MerkleTree,
    core::utils::{tensor_expand, inner_product, fold_mle_low_to_high, eq_r_eval, Error},
    sumcheck::sumcheck::{check_round_msg_consistency_quadratic},
};
use std::marker::PhantomData;
use rand::{rngs::StdRng, SeedableRng};

/// Algorithm 4 of https://eprint.iacr.org/2022/1355.pdf
pub struct HyperPlonkMultiOpen<'a, F, MT, PCS> 
where 
    F: Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, F, MT>,
{
    _phantom: PhantomData<&'a (F, MT, PCS)>,
}

impl<'a, F, MT, PCS> HyperPlonkMultiOpen<'a, F, MT, PCS>
where 
    F: Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, F, MT>,
{
    pub fn new(
        eval_claims: Vec<F>, 
        mles: Vec<Vec<F>>, 
        eval_points: Vec<Vec<F>>
    ) -> Self {
        debug_assert_eq!(eval_claims.len(), mles.len());
        debug_assert!(eval_claims.len().is_power_of_two());

        let num_mles = eval_claims.len();
        let log_num_mles = num_mles.ilog2() as usize;
        let log_size_mles = mles[0].len().ilog2() as usize;

        // this should be sampled from transcript
        let mut rng = StdRng::seed_from_u64(0u64);
        let t = (0..log_num_mles).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_t = tensor_expand(&t);
        
        let mut s = F::ZERO;
        for h_i in 0..num_mles {
            s += eq_t[h_i] * eval_claims[h_i];
        }

        // scale mles by eq_t and aggregate
        let mut scaled_mles = mles.clone();
        for i in 0..num_mles {
            for coeff in &mut scaled_mles[i] {
                *coeff *= eq_t[i]; 
            }
        }

        // tensor expand each eval point
        let eq_eval_points = (0..eval_points.len()).map(
            |i| tensor_expand(&eval_points[i])).collect::<Vec<Vec<F>>>();

        let aggregate_mle = Self::aggregate_mles(&scaled_mles);
        let aggregate_eq = Self::aggregate_mles(&eq_eval_points);

        let mut aggregate_mle_fold = aggregate_mle.clone();
        let mut aggegate_eq_fold = aggregate_eq.clone();

        let folding_challenges =  (0..(log_num_mles + log_size_mles)).map(
            |_| F::random(&mut rng)).collect::<Vec<F>>();


        let mut zerocheck_claim = s;
        for i in 0..(log_num_mles + log_size_mles) {
            println!("round {}", i);

            let g = Self::execute(&aggregate_mle_fold, &aggegate_eq_fold).unwrap();
            
            // check consistency
            zerocheck_claim = check_round_msg_consistency_quadratic(&g, zerocheck_claim, folding_challenges[i]);

            fold_mle_low_to_high(&mut aggegate_eq_fold, folding_challenges[i]);
            fold_mle_low_to_high(&mut aggregate_mle_fold, folding_challenges[i]);
        }

        // TODO opening check logic goes here...

        Self { _phantom: PhantomData }
    }

    /// For example w/ 4 mles
    /// r(x, 0, 0) = a(x)
    /// r(x, 0, 1) = b(x)
    /// r(x, 1, 0) = c(x)
    /// r(x, 1, 1) = d(x)
    fn aggregate_mles<K: Field>(mles: &Vec<Vec<K>>) -> Vec<K> {
        let n_vars = mles[0].len().ilog2() as usize;
        let mut r = vec![K::ZERO; 1 << (n_vars + 2)];
        for x in 0..(1 << n_vars) {
            let base = x << 2;
            for i in 0..mles.len() {
                r[base + i] = mles[i][x]
            }
        }
        r
    }

        
    fn execute(mle: &[F], transparent_mle: &[F]) -> Result<Vec<F>, Error> {
        
        let cur_len = mle.len();
        let n_half = cur_len >> 1;

        let (mut g_at_0, mut g_at_1, mut g_at_2) = (F::ZERO, F::ZERO, F::ZERO);
        let two = F::ONE + F::ONE;


        for i in 0..n_half  {              
            let a_lo = mle[i << 1];
            let a_hi = mle[(i << 1) | 1];
            let b_lo = transparent_mle[i << 1];
            let b_hi = transparent_mle[(i << 1) | 1];

            let da = a_hi - a_lo;
            let db = b_hi - b_lo;

            g_at_0 += a_lo * b_lo;
            g_at_1 += a_hi * b_hi;

            let a_two = a_lo + two * da;
            let b_two = b_lo + two * db;
            g_at_2 += a_two * b_two;
        }

        Ok(vec![g_at_0, g_at_1, g_at_2])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{baby_bear::BabyBearField, field::Field},
        core::{utils::{inner_product, tensor_expand, eq_r_eval}, test_utils::random_mle},
        iopp::{merkle_tree::{MerkleTreeKeccak, KeccakDigest}, random_foldable_code::RandomFoldableCode},
        pcs::{basefold::{Basefold, verify_basefold_non_interactive_proof, check_fri_sumcheck_consistency}, pcs::PCSProver},
        core::transcript::{ProverTranscript, VerifierTranscript},
    };
    use rand::{rngs::StdRng, SeedableRng};

    type F = BabyBearField;
    type MT = MerkleTreeKeccak;

    const NUM_FRI_QUERIES: usize = 4;
    const LOG_N: usize = 4;
    const INV_LOG_RATE: usize = 2;
    const RFC_SEED: u64 = 0;
    const NUM_OPENINGS: usize = 4;


    fn run_basefold_prove_and_verify(valid_proof: bool) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mle = random_mle::<F>(&mut rng, LOG_N);

        let eval_points = (0..NUM_OPENINGS).map(
            |_| (0..LOG_N).map(|_| F::random(&mut rng)).collect::<Vec<F>>()
        ).collect::<Vec<Vec<F>>>();

        let mles = (0..NUM_OPENINGS).map(|_| mle.clone()).collect::<Vec<Vec<F>>>();

        let eval_claims = (0..NUM_OPENINGS).map(
            |i| inner_product(&tensor_expand(&eval_points[i]), &mles[i])
        ).collect::<Vec<F>>();

        let multi_open_prover = HyperPlonkMultiOpen::<'_, F, MT, Basefold<F, MT>>::new(
            eval_claims,
            mles,
            eval_points
        );
    }

    #[test]
    fn test_basefold_non_interactive_valid_proof() {
        run_basefold_prove_and_verify(true);
    }

    // #[test]
    // #[should_panic]
    // fn test_basefold_non_interactive_invalid_proof() {
    //     run_basefold_prove_and_verify(false);
    // }
}
