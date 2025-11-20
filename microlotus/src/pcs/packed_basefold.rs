use crate::{
    field::{field::Field, extension_field::ExtensionField},
    sumcheck::{packed_sumcheck::{PackedSumcheck, invert_powers_of_elements_in_mle_over_univariate_extension_field}, sumcheck::{SumcheckProver, check_round_msg_consistency_quadratic, FoldDirection}},
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::{Error, tensor_expand, fold_mle_high_to_low}},
    iopp::{fri::{FRI, FRIProver}, merkle_tree::MerkleTree, random_foldable_code::RandomFoldableCode},
    pcs::ring_switching::pack_mle,
};

use rand::{rngs::StdRng, SeedableRng};

pub struct PackedBasefold<'a, F, K, MT: MerkleTree> 
where
    F: Field,
    K: ExtensionField<F>,
    MT: MerkleTree,
{
    packed_sumcheck: Option<PackedSumcheck<F, K>>,
    fri: Option<FRI<'a, K, MT>>,
    eval_claim: Option<F>,
    eval_point: Option<Vec<F>>,
    packed_log_n: usize,
    inv_log_rate: usize,
    num_fri_queries: usize,
}

impl<'a, F, K, MT: MerkleTree> PackedBasefold<'a, F, K, MT>
where
    F: Field,
    K: ExtensionField<F>,
    MT: MerkleTree,
{
    pub fn new(
        packed_log_n: usize, 
        inv_log_rate: usize, 
        num_fri_queries: usize, 
        fri_folding_arities: Option<Vec<usize>>,
        encoding_scheme: &'a RandomFoldableCode<K>,
    ) -> Self {
        let fri = FRI::new(packed_log_n, inv_log_rate, fri_folding_arities, encoding_scheme);
        Self { packed_sumcheck: None, fri: Some(fri), eval_claim: None, eval_point: None, packed_log_n, inv_log_rate, num_fri_queries }
    }

    pub fn commit(&mut self, packed_mle: &Vec<K>, transcript: &mut ProverTranscript<K>) -> Result<(), Error> {
        self.fri.as_mut().unwrap().commit(packed_mle, transcript)?;
        Ok(())
    }

    // Method to set the eval claim and initialize sumcheck after the fact
    pub fn setup_sumcheck(&mut self, eval_claim: F, packed_mle: Vec<K>, packed_eq: Vec<K>) {
        assert!(self.eval_claim.is_none(), "eval claim already set");
        assert!(self.packed_sumcheck.is_none(), "sumcheck already initialized");
        
        self.eval_claim = Some(eval_claim);
        self.packed_sumcheck = Some(PackedSumcheck::new(packed_mle, packed_eq, eval_claim, FoldDirection::HighToLow));
    }

    pub fn set_eval_point(&mut self, eval_point: Vec<F>) {
        self.eval_point = Some(eval_point);
    }

    pub fn prove_non_interactive(
        mut self, 
        transcript: &mut ProverTranscript<K>
    ) -> Result<(), Error> {
        let mut rng = StdRng::seed_from_u64(0);
        let folding_challenges: Vec<K> = (0..self.packed_log_n).map(|_| K::random(&mut rng)).collect::<Vec<_>>();

        let mut packed_sumcheck = self.packed_sumcheck.take().unwrap();
        let mut fri = self.fri.take().unwrap();

        let mut claim = packed_sumcheck.packed_claim();

        for round in 0..self.packed_log_n {
            let g = packed_sumcheck.execute()?;

            let next_claim = check_round_msg_consistency_quadratic(&g, claim, folding_challenges[round]);

            packed_sumcheck.fold(folding_challenges[round])?;
            fri.fold(folding_challenges[round], transcript)?;

            claim = next_claim;
        }

        fri.prove_queries(self.num_fri_queries, transcript)?;

        let fri_final_oracle = fri.round_codewords.last().expect("codeword not found")[0];


        // final sumcheck check
        let final_msg = packed_sumcheck.finalize()?;
        let final_claim = final_msg[0] * final_msg[1];
        assert_eq!(final_claim, claim, "final product check failed");

        println!("fri_final_oracle: {:?}\n", fri_final_oracle);
        println!("claim: {:?}\n", claim);
        println!("final_claim: {:?}\n", final_claim);
        println!("final msg: {:?}\n", final_msg);

        // // verify FRI/sumcheck consistency
        // // Compute packed eq MLE from eval_point and fold it with challenges
        // let eval_point = self.eval_point.unwrap();
        // let eq_eval_point = tensor_expand(&eval_point);
        // let mut packed_eq_negative_powers = pack_mle(&eq_eval_point);
        // let three_inv = (F::ONE + F::ONE + F::ONE).invert();
        // invert_powers_of_elements_in_mle_over_univariate_extension_field(
        //     &mut packed_eq_negative_powers, three_inv);
        
        // // Fold the packed eq MLE with the folding challenges (high to low)
        // for &challenge in &folding_challenges {
        //     fold_mle_high_to_low(&mut packed_eq_negative_powers, challenge);
        // }
        // assert_eq!(packed_eq_negative_powers.len(), 1);
        // let eq_at_r = packed_eq_negative_powers[0];
        
        // assert_eq!(fri_final_oracle * eq_at_r, claim);

        // verify FRI/sumcheck consistency
        let eval_point = self.eval_point.unwrap();
        let eq_eval_point = tensor_expand(&eval_point);

        // packed eq in the *standard* (positive-power) basis
        let mut packed_eq = pack_mle(&eq_eval_point);

        // Fold the packed eq MLE with the folding challenges (high to low)
        for &challenge in &folding_challenges {
            fold_mle_high_to_low(&mut packed_eq, challenge);
        }
        assert_eq!(packed_eq.len(), 1);
        let eq_at_r = packed_eq[0];

        println!("eq_at_r: {:?}\n", eq_at_r);
        println!("final fri final oracle: {:?}\n", fri_final_oracle);
        println!("fri_final_oracle * eq_at_r: {:?}\n", fri_final_oracle * eq_at_r);

        // Composition check: fri_final_oracle should be the value of the folded
        // composition polynomial built using a and b_neg (from PackedSumcheck).
        assert_eq!(fri_final_oracle * eq_at_r, claim);


        Ok(())
    }

    fn verify_non_interactive(self, transcript: &mut VerifierTranscript<K>) {
    // -> Result<(), Error> {
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{fermat::FermatPrimeField, univariate_extension::UnivariateExtension, extension_field::ExtensionField, field::Field},
        pcs::ring_switching::{unpack_mle, lift_unpacked_mle_coeffs, pack_mle},
        core::{utils::{inner_product, tensor_expand, eq_r_eval}, test_utils::random_mle, transcript::ProverTranscript},
        sumcheck::{sumcheck::{check_round_msg_consistency_quadratic, FoldDirection, SumcheckProver}, packed_sumcheck::{PackedSumcheck, invert_powers_of_elements_in_mle_over_univariate_extension_field}},
        iopp::{merkle_tree::MerkleTreeKeccak, random_foldable_code::RandomFoldableCode, fri::{FRI, FRIProver}},
    };
    use rand::{rngs::StdRng, SeedableRng};

    // K = Z_{257}[X]/(X^16-3), degree 16 extension of Z_{257} w/ |K|>2^128
    type F = FermatPrimeField;
    type K = UnivariateExtension<F>; 
    type MT = MerkleTreeKeccak;

    const KAPPA: usize = K::LOG_DEGREE;
    const RELATIVE_DEGREE: usize = 1 << KAPPA;
    const UNPACKED_LOG_N: usize = 8;
    const PACKED_LOG_N: usize = UNPACKED_LOG_N - KAPPA;

    const INV_LOG_RATE: usize = 1;
    const RFC_SEED: u64 = 0;
    const NUM_FRI_QUERIES: usize = 4;


    fn prove_packed_basefold_non_interactive(valid_claim: bool) {
        let mut rng = StdRng::seed_from_u64(0);

        // in a valid zerocheck, the unpacked mle is the zero polynomial
        let packed_mle = random_mle::<K>(&mut rng, PACKED_LOG_N);
        let unpacked_mle = unpack_mle(&packed_mle);

        let eval_point: Vec<F> = (0..UNPACKED_LOG_N).map(|_| F::random(&mut rng)).collect::<Vec<_>>();
        let eq_eval_point: Vec<F> = tensor_expand(&eval_point);
        let packed_eq_eval_point: Vec<K> = pack_mle(&eq_eval_point);
        
        let eval_claim = inner_product(&eq_eval_point, &unpacked_mle);

        let encoding_scheme: RandomFoldableCode<K> = RandomFoldableCode::new(PACKED_LOG_N, INV_LOG_RATE, RFC_SEED);
        let mut transcript = ProverTranscript::<K>::new(RFC_SEED);
        let mut packed_basefold_prover = PackedBasefold::<'_, F, K, MT>::new(
            PACKED_LOG_N, 
            INV_LOG_RATE, 
            NUM_FRI_QUERIES, 
            None, 
            &encoding_scheme
        );

        packed_basefold_prover.commit(&packed_mle, &mut transcript).unwrap();

        packed_basefold_prover.setup_sumcheck(
            eval_claim, 
            packed_mle, 
            packed_eq_eval_point
        );

        packed_basefold_prover.set_eval_point(eval_point);

        packed_basefold_prover.prove_non_interactive(&mut transcript).unwrap();

        // // invert univariate extension field elm powers in packed zerocheck challenge eq mle
        // let three_inv = (F::ONE + F::ONE + F::ONE).invert();
        // let mut packed_eq_zerocheck_challenges_negative_powers = packed_eq_zerocheck_challenges.clone();
        // invert_powers_of_elements_in_mle_over_univariate_extension_field(
        //     &mut packed_eq_zerocheck_challenges_negative_powers, three_inv);

        // // packed sum over challenges
        // let packed_sum_negative_powers: K = inner_product(&packed_mle, &packed_eq_zerocheck_challenges_negative_powers);
        // let constant_term_sum_negative_powers = packed_sum_negative_powers.first_basis_element();

        // assert_eq!(constant_term_sum_negative_powers, F::ZERO);

        // let mut packed_sumcheck_prover = PackedSumcheck::new(
        //     packed_mle.clone(),
        //     packed_eq_zerocheck_challenges,
        //     F::ZERO,
        //     FoldDirection::HighToLow
        // );

        // let encoding_scheme: RandomFoldableCode<K> = RandomFoldableCode::new(PACKED_LOG_N, INV_LOG_RATE, RFC_SEED);
        // let mut fri: FRI<'_, K, MT> = FRI::new(
        //     PACKED_LOG_N, 
        //     INV_LOG_RATE, 
        //     None, 
        //     &encoding_scheme
        // );

        // let mut transcript = ProverTranscript::<K>::new(RFC_SEED);
        // fri.commit(&packed_mle, &mut transcript).unwrap();

        // let folding_challenges: Vec<K> = (0..PACKED_LOG_N).map(|_| K::random(&mut rng)).collect::<Vec<_>>();
        // let mut claim = K::ZERO;
        // for round in 0..PACKED_LOG_N {
        //     let g = packed_sumcheck_prover.execute().unwrap();


        //     let next_claim = check_round_msg_consistency_quadratic(&g, claim, folding_challenges[round]);


        //     packed_sumcheck_prover.fold(folding_challenges[round]).unwrap();
        //     fri.fold(folding_challenges[round], &mut transcript).unwrap();


        //     claim = next_claim;
        // }

        // fri.prove_queries(NUM_FRI_QUERIES, &mut transcript).unwrap();

        // let fri_final_oracle = fri.round_codewords.last().expect("codeword not found")[0];


        // // final sumcheck check
        // let final_msg = packed_sumcheck_prover.finalize().unwrap();
        // let final_claim = final_msg[0] * final_msg[1];
        // assert_eq!(final_claim, claim, "final product check failed");

        // // verify FRI/sumcheck consistency
        // let eq_at_r = eq_r_eval(&folding_challenges, &lifted_zerocheck_challenges);
        // let compose = fri_final_oracle; 
        // assert_eq!(compose * eq_at_r, claim);
    }

    #[test]
    fn test_packed_basefold_non_interactive_valid() {
        prove_packed_basefold_non_interactive(true);
    }

    #[test]
    #[should_panic]
    fn test_packed_basefold_non_interactive_invalid() {
        prove_packed_basefold_non_interactive(false);
    }

    fn run_packed_basefold_prove_and_verify(valid_claim: bool) {
        let mut rng = StdRng::seed_from_u64(0);

        // in a valid zerocheck, the unpacked mle is the zero polynomial
        let packed_mle = match valid_claim {
            true => (0..(1 << PACKED_LOG_N)).map(|_| K::ZERO).collect::<Vec<_>>(),
            false => random_mle::<K>(&mut rng, PACKED_LOG_N),
        };
        let unpacked_mle = unpack_mle(&packed_mle);

        // ! Can we sample the zerocheck evaluation point from the base field and retain soundness?
        // ! For this packing routine to work algebraically, this must be done. But we will need to 
        // ! investigate if this is still sound.
        let zerocheck_challenges: Vec<F> = (0..UNPACKED_LOG_N).map(|_| F::random(&mut rng)).collect::<Vec<_>>();
        let lifted_zerocheck_challenges: Vec<K> = lift_unpacked_mle_coeffs(&zerocheck_challenges);
        let eq_zerocheck_challenges: Vec<F> = tensor_expand(&zerocheck_challenges);
        let packed_eq_zerocheck_challenges: Vec<K> = pack_mle(&eq_zerocheck_challenges);
        
        // overall zerocheck sum
        let sum_over_base_field = inner_product(&eq_zerocheck_challenges, &unpacked_mle);
        assert_eq!(sum_over_base_field, F::ZERO);

        // invert univariate extension field elm powers in packed zerocheck challenge eq mle
        let three_inv = (F::ONE + F::ONE + F::ONE).invert();
        let mut packed_eq_zerocheck_challenges_negative_powers = packed_eq_zerocheck_challenges.clone();
        invert_powers_of_elements_in_mle_over_univariate_extension_field(
            &mut packed_eq_zerocheck_challenges_negative_powers, three_inv);

        // packed sum over challenges
        let packed_sum_negative_powers: K = inner_product(&packed_mle, &packed_eq_zerocheck_challenges_negative_powers);
        let constant_term_sum_negative_powers = packed_sum_negative_powers.first_basis_element();

        assert_eq!(constant_term_sum_negative_powers, F::ZERO);

        let mut packed_sumcheck_prover = PackedSumcheck::new(
            packed_mle.clone(),
            packed_eq_zerocheck_challenges,
            F::ZERO,
            FoldDirection::HighToLow
        );

        let encoding_scheme: RandomFoldableCode<K> = RandomFoldableCode::new(PACKED_LOG_N, INV_LOG_RATE, RFC_SEED);
        let mut fri: FRI<'_, K, MT> = FRI::new(
            PACKED_LOG_N, 
            INV_LOG_RATE, 
            None, 
            &encoding_scheme
        );

        let mut transcript = ProverTranscript::<K>::new(RFC_SEED);
        fri.commit(&packed_mle, &mut transcript).unwrap();

        let folding_challenges: Vec<K> = (0..PACKED_LOG_N).map(|_| K::random(&mut rng)).collect::<Vec<_>>();
        let mut claim = K::ZERO;
        for round in 0..PACKED_LOG_N {
            let g = packed_sumcheck_prover.execute().unwrap();

            let next_claim = check_round_msg_consistency_quadratic(&g, claim, folding_challenges[round]);

            packed_sumcheck_prover.fold(folding_challenges[round]).unwrap();
            fri.fold(folding_challenges[round], &mut transcript).unwrap();

            claim = next_claim;
        }

        fri.prove_queries(NUM_FRI_QUERIES, &mut transcript).unwrap();

        let fri_final_oracle = fri.round_codewords.last().expect("codeword not found")[0];


        // final sumcheck check
        let final_msg = packed_sumcheck_prover.finalize().unwrap();
        let final_claim = final_msg[0] * final_msg[1];
        assert_eq!(final_claim, claim, "final product check failed");

        // verify FRI/sumcheck consistency
        let eq_at_r = eq_r_eval(&folding_challenges, &lifted_zerocheck_challenges);
        assert_eq!(fri_final_oracle * eq_at_r, claim);
    }

    #[test]
    fn test_interleaving_valid_zerocheck() {
        run_packed_basefold_prove_and_verify(true);
    }

    #[test]
    #[should_panic]
    fn test_interleaving_invalid_zerocheck() {
        run_packed_basefold_prove_and_verify(false);
    }
}