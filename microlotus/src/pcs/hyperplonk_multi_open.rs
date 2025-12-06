use crate::{
    field::field::Field,
    core::{utils::{tensor_expand, inner_product, Error}, transcript::{ProverTranscript, VerifierTranscript}},
    iopp::merkle_tree::MerkleTree, pcs::pcs::BatchedPCSProver,
    sumcheck::{
        sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic}, 
        bivariate_mlecheck::BivariateMLECheckProver
    }, 
    pcs::batched_basefold::BatchedBasefold,
};
use std::marker::PhantomData;

/// Multi-open routine from Hyperplonk, described in:
/// algorithm 4: https://eprint.iacr.org/2022/1355.pdf
/// 
/// Enables multiple, potentially distinct mles to be opened at multiple
/// potentially distinct evaluation points. At a high leve, we represent
/// each mle eval as a constaint, and prove a zerocheck that each constraint
/// is satisfied. 
/// 
/// The protocol flow assumes that a batched basefold commitment has already been
/// made to each polynomial and exists within the transcript. Then, calling new()
/// will set up the multi-open constraint mles and zerocheck. Calling prove() will
/// then run the sumcheck and return the challenges. After this, the prover should 
/// call one of the provided prove_openings_ functions to prove the individual openings
/// from the suffix of multi-open zerocheck challenges. That is, commitment and openings
/// must be sandwhiched between the multi-open sumcheck. The verify pattern is the same.
pub struct HyperPlonkMultiOpen<'a, F, MT, BatchedPCS> 
where 
    F: Field,
    MT: MerkleTree,
    BatchedPCS: BatchedPCSProver<'a, F, MT>,
{
    s: F,
    mlecheck_prover: BivariateMLECheckProver<F>,
    log_n_aggregate_mle: usize,
    _phantom: PhantomData<(&'a BatchedPCS, MT, F)>,
}

impl<'a, F, MT, BatchedPCS> HyperPlonkMultiOpen<'a, F, MT, BatchedPCS> 
where 
    F: Field,
    MT: MerkleTree,
    BatchedPCS: BatchedPCSProver<'a, F, MT>,
{
    /// Sets up the multi-open constraint mles and zerocheck. Uses batched fri
    /// (witin batched basefold) to commit and open each polynomial at its point.
    /// Assumes the transcript already contains commitments to each polynomial
    pub fn new(
        polynomials: &Vec<Vec<F>>,
        eval_points: &Vec<Vec<F>>,
        eval_claims: &Vec<F>,
        fold_direction: FoldDirection,
        transcript: &mut ProverTranscript<F>,
    ) -> Self {
        let num_polynomials = polynomials.len();
        let log_num_polynomials = num_polynomials.ilog2() as usize;
        let n = polynomials[0].len();

        // tensor expand eval points
        let eq_eval_points: Vec<Vec<F>> = 
            eval_points.iter().map(|eval_point| tensor_expand(eval_point)).collect();

        // sample zerocheck challenges
        let zerocheck_challenge = transcript.sample_field_vector(log_num_polynomials);
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenge);

        // construct aggregate mles
        let mut g_i_b = vec![F::ZERO; num_polynomials * n];
        let mut eq_constructed = vec![F::ZERO; num_polynomials * n];
        for i in 0..num_polynomials {
            for b in 0..n {
                g_i_b[b * num_polynomials + i] = polynomials[i][b] * eq_zerocheck_challenge[i];
                eq_constructed[b * num_polynomials + i] = eq_eval_points[i][b];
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

        Self { s, mlecheck_prover, log_n_aggregate_mle, _phantom: PhantomData }
    }

    // NOTE: openings must be proven after this sumcheck
    pub fn prove(mut self, transcript: &mut ProverTranscript<F>) -> Result<(F, Vec<F>), Error> {
        let mut challenges = Vec::with_capacity(self.log_n_aggregate_mle);

        // run sumcheck
        let mut claim = self.s;
        for i in 0..self.log_n_aggregate_mle {
            let g = self.execute().unwrap();
            transcript.write_field_vec(&g);

            challenges.push(transcript.sample_field_elm());
            claim = check_round_msg_consistency_quadratic(&g, claim, challenges[i]);

            self.fold(challenges[i]).unwrap();
        }

        // write final sumcheck check to transcript
        let final_msg = self.mlecheck_prover.finalize().unwrap();
        transcript.write_field_vec(&final_msg);

        // sumcheck eval reduction
        let final_claim = final_msg[0] * final_msg[1];
        debug_assert_eq!(final_claim, claim);
        
        Ok((final_claim, challenges))
    }

    // NOTE: openings must be verified after this sumcheck
    pub fn verify(
        eval_claims: &Vec<F>, 
        eq_eval_points: &Vec<Vec<F>>, 
        log_n: usize, 
        log_n_polys: usize, 
        transcript: &mut VerifierTranscript<F>
    )  -> Result<(F, Vec<F>, Vec<F>), Error>
    {
        let num_polynomials = 1 << log_n_polys;
        let n = 1 << log_n;
        let log_n_aggregate_mle = log_n + log_n_polys;

        // sample zerocheck challenges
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
                // i=low bits, b=high bits
                eq_constructed[b * num_polynomials + i] = eq_eval_points[i][b];
            }
        }

        // verify sumcheck
        let mut folding_challenges = Vec::with_capacity(log_n_aggregate_mle);
        let mut claim = s;
        for i in 0..log_n_aggregate_mle {
            let g = transcript.read_field_vec();
            folding_challenges.push(transcript.sample_field_elm());
            claim = check_round_msg_consistency_quadratic(&g, claim, folding_challenges[i]);
        }

        // reverse because we pushed challenges in rev order
        let mut point = folding_challenges.clone();
        point.reverse();

        // reconstruct eq_constructed
        let mut eq_constructed = vec![F::ZERO; num_polynomials * n];
        for i in 0..num_polynomials {
            for b in 0..n {
                eq_constructed[b * num_polynomials + i] = eq_eval_points[i][b];
            }
        }

        // compute eq_constructed(a1 || a2)
        let eq_a1_cat_a2 = tensor_expand(&point);
        let eq_constructed_a1_cat_a2 = inner_product(&eq_a1_cat_a2, &eq_constructed);

        // check final sumcheck claim matches expected
        let final_msg = transcript.read_field_vec();
        let final_claim = final_msg[0] * eq_constructed_a1_cat_a2; // g(a1 || a2) * eq_constructed(a1 || a2)
        assert_eq!(final_claim, claim);

        // Here we invoke remark 3.3 of Hyperplonk regarding batch openings https://eprint.iacr.org/2022/1355.pdf
        // These are the claimed openings of the individual polynomials being opened at the a2 suffix of the multi
        // open challenges. We use them to construct the sum claim from remark 3.3 that the individual openings
        // are consistent with the overall g eval at (a1, a2)
        //
        // ! There openings openings must be proven too. Here, we just check they are consistent with the g eval at 
        // (a1, a2) by checking the g' eval. 
        let claimed_evals_at_multi_open_challenges_suffix = transcript.read_field_vec();
 
        // get a1 suffix
        let (a1, _) = point.split_at(log_n_polys); // a1 = i prefix, a2 = b suffix
        let eq_a1 = tensor_expand(a1);

        // compute g'(a2) = \sum_{i/in 0..k} eq(<i>, a1) * eq(t, <i>) * f_i(a2)
        // this should be algebraically equivalent to g(a1 || a2) from remark 3.3
        let mut g_prime = F::ZERO;
        for i in 0..(1 << log_n_polys) {
            g_prime += eq_a1[i] * eq_zerocheck_challenge[i] * claimed_evals_at_multi_open_challenges_suffix[i];
        }

        // verify consistency with g(a1 || a2)
        assert_eq!(g_prime, final_msg[0]);

        Ok((final_claim, folding_challenges, claimed_evals_at_multi_open_challenges_suffix))
    }
}

impl<'a, F, MT, BatchedPCS> SumcheckProver<F> for HyperPlonkMultiOpen<'a, F, MT, BatchedPCS> 
where 
    F: Field,
    MT: MerkleTree,
    BatchedPCS: BatchedPCSProver<'a, F, MT>,
{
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

/// This is a bit of a round-about way to accomplish remark 3.3 of https://eprint.iacr.org/2022/1355.pdf 
/// without a homomorphic commitment scheme using the batched fri technique from https://eprint.iacr.org/2023/1071.pdf
/// because each of the polynomials are opened at the same point, we use a sumcheck to batch their openings
/// then we run fri on that aggregate linear combo, relating it to the original unaggrated mles.
fn prove_multi_open_sumcheck_eval_reductions<F: Field, MT: MerkleTree>(
    multi_open_challenges: &Vec<F>, 
    polynomials: Vec<Vec<F>>, 
    batched_pcs: BatchedBasefold<F, MT>,
    transcript: &mut ProverTranscript<F>
) -> Result<(Vec<F>, Vec<F>), Error> 
{
    let n_polynomials = polynomials.len();
    let log_n_polynomials = n_polynomials.ilog2() as usize;

    // reverse because we pushed challenges in rev order
    let mut point = multi_open_challenges.clone();
    point.reverse();

    let (_, a2) = point.split_at(log_n_polynomials);
    let eq_a2 = tensor_expand(a2);

    let evals_at_a2: Vec<F> = (0..n_polynomials)
        .map(|i| inner_product(&eq_a2, &polynomials[i]))
        .collect();

    transcript.write_field_vec(&evals_at_a2);

    let mut batched_pcs = batched_pcs;
    batched_pcs.setup_sumcheck(evals_at_a2.clone(), polynomials, eq_a2.clone());
    batched_pcs.prove(transcript)?;

    Ok((a2.to_vec(), evals_at_a2))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        core::{test_utils::random_mle, utils::{tensor_expand, inner_product, eq_r_eval}},
        iopp::{merkle_tree::MerkleTreeKeccak, random_foldable_code::RandomFoldableCode, fri::DEFAULT_ORACLE_SKIP},
        pcs::{
            batched_basefold::{BatchedBasefold, verify_batched_basefold_non_interactive_proof},
            basefold::check_fri_sumcheck_consistency, pcs::BatchedPCSProver
        }
    };
    use rand::{SeedableRng, rngs::StdRng};

    const LOG_NUM_POLYNOMIALS: usize = 2;
    const NUM_POLYNOMIALS: usize = 1 << LOG_NUM_POLYNOMIALS;
    const LOG_N: usize = 8;
    const N: usize = 1 << LOG_N;
    const RFC_SEED: u64 = 0;
    const INV_LOG_RATE: usize = 1;
    const NUM_FRI_QUERIES: usize = 10;

    type F = FermatPrimeField;
    type K = FermatTower<F>;
    type MT = MerkleTreeKeccak;

    // multi open input setup
    fn setup_inputs(rng: &mut StdRng) -> (Vec<Vec<K>>, Vec<Vec<K>>, Vec<Vec<K>>, Vec<K>) {
        let polynomials: Vec<Vec<K>> = 
            (0..NUM_POLYNOMIALS).map(|_| random_mle::<K>(rng, LOG_N) ).collect();

        let eval_points: Vec<Vec<K>> = 
            (0..NUM_POLYNOMIALS).map(|_| 
                (0..LOG_N).map(|_| K::random(rng)).collect()
            ).collect();

        let eq_eval_points: Vec<Vec<K>> = 
            eval_points.iter().map(|eval_point| tensor_expand(eval_point)).collect();

        let eval_claims: Vec<K> = 
            eq_eval_points.iter().enumerate().map(|(i, eq_eval_point)| 
                inner_product(eq_eval_point, &polynomials[i])).collect();

        (polynomials, eval_points, eq_eval_points, eval_claims)
    }

    #[test]
    fn test_multi_open_basefold_non_interactive() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let (polynomials, eval_points, eq_eval_points, eval_claims) = setup_inputs(&mut rng);

        // setup
        let mut transcript = ProverTranscript::<K>::new(0u64);
        let fold_direction = FoldDirection::HighToLow;
        let encoding_scheme = RandomFoldableCode::new(INV_LOG_RATE, RFC_SEED);

        // commit to each polynomial separely w/ batched basefold
        let mut batched_pcs = BatchedBasefold::<K, MT>::new(
            LOG_N, INV_LOG_RATE, NUM_FRI_QUERIES, DEFAULT_ORACLE_SKIP);

        // commit to each polynomial using batched fri
        batched_pcs.commit(&polynomials, &encoding_scheme, &mut transcript).unwrap();

        // setup multi open prover
        let hyperplonk_multi_open = HyperPlonkMultiOpen::<K, MT, BatchedBasefold<K, MT>>::new(
            &polynomials, &eval_points, &eval_claims, fold_direction, &mut transcript,
        );

        // prove multi open sumcheck
        let (_, multi_open_challenges) = hyperplonk_multi_open.prove(&mut transcript).unwrap();

        // prove sumcheck eval reduction
        let (a2, evals_at_a2) = prove_multi_open_sumcheck_eval_reductions(
            &multi_open_challenges, polynomials, batched_pcs, &mut transcript,
        ).unwrap();

        let mut verifier_transcript = transcript.to_verifier();

        // read batched basefold aggregated commitments
        let (unaggregated_poly_commitments, aggregate_commitment, lambda_powers) = 
            BatchedBasefold::<'_, K, MT>::read_aggregate_commitment(
                NUM_POLYNOMIALS, &mut verifier_transcript).unwrap();

        // verify multi openings
        let (final_claim, folding_challenges, claimed_evals_at_a2) = HyperPlonkMultiOpen::<K, MT, BatchedBasefold<K, MT>>::verify(
            &eval_claims, 
            &eq_eval_points, 
            LOG_N, 
            LOG_NUM_POLYNOMIALS, 
            &mut verifier_transcript
        ).unwrap();

        // verify batched basefold openings
        let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) = verify_batched_basefold_non_interactive_proof(
            &unaggregated_poly_commitments,
            aggregate_commitment,
            lambda_powers,
            claimed_evals_at_a2,
            LOG_N,
            INV_LOG_RATE,
            NUM_POLYNOMIALS,
            NUM_FRI_QUERIES,
            DEFAULT_ORACLE_SKIP,
            &encoding_scheme,
            &mut verifier_transcript,
        ).unwrap();   

        // fri folds high to low atm so we need to reverse the challenges
        let mut rev_basefold_challenges: Vec<K> = basefold_challenges.to_vec();
        rev_basefold_challenges.reverse();

        let eq_at_r = eq_r_eval(&a2, &rev_basefold_challenges);

        check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);
    }

    #[test]
    fn test_hyperplonk_multi_open_sumcheck_identity() {
        let mut rng = StdRng::seed_from_u64(0u64);
        let (polynomials, _, eq_eval_points, eval_claims) = setup_inputs(&mut rng);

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
        let (polynomials, _, eq_eval_points, eval_claims) = setup_inputs(&mut rng);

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

        let (polynomials, eval_points, eq_eval_points, eval_claims) = setup_inputs(&mut rng);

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