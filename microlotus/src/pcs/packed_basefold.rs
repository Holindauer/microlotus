#[cfg(test)]
mod tests {
    use crate::{
        field::{fermat::FermatPrimeField, univariate_extension::UnivariateExtension, extension_field::ExtensionField, field::Field},
        pcs::{ring_switching::{unpack_mle, lift_unpacked_mle_coeffs, ring_switch_eq_indicator, pack_mle}, fri_binius::FRIBinius, tensor_algebra::TensorAlgebra},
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

    #[test]
    fn test_relative_degree() {
        assert_eq!(RELATIVE_DEGREE, 1 << KAPPA);
    }

    fn run_interleaving_idea(valid_claim: bool) {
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
        let compose = fri_final_oracle; 
        assert_eq!(compose * eq_at_r, claim);
    }

    #[test]
    fn test_interleaving_valid_zerocheck() {
        run_interleaving_idea(true);
    }

    #[test]
    #[should_panic]
    fn test_interleaving_invalid_zerocheck() {
        run_interleaving_idea(false);
    }

    #[test]
    fn test_packed_basefold() {
        let mut rng = StdRng::seed_from_u64(0);

        let packed_mle: Vec<K> = random_mle::<K>(&mut rng, PACKED_LOG_N);
        let unpacked_mle: Vec<F> = unpack_mle(&packed_mle);
        let lifted_unpacked_mle: Vec<K> = lift_unpacked_mle_coeffs(&unpacked_mle);

        let eval_point: Vec<K> = (0..UNPACKED_LOG_N).map(|_| K::random(&mut rng)).collect::<Vec<_>>();
        
        let eval_claim = inner_product(&eval_point, &lifted_unpacked_mle);

        let eval_point_upper = &eval_point[K::LOG_DEGREE..];
        let eval_point_lower = &eval_point[..K::LOG_DEGREE];

        let s_hat_v: Vec<K> = FRIBinius::<'_, F, K, MT>::compute_s_hat_v(
            &unpacked_mle, &eval_point_upper, UNPACKED_LOG_N);

        let s_hat_u = TensorAlgebra::<F>::from_row_representation(s_hat_v, RELATIVE_DEGREE)
            .decompose_transpose_recombine::<K>();

        let batching_scalars: Vec<K> = (0..KAPPA).map(|_| K::random(&mut rng)).collect();
        let eq_batching_scalars = tensor_expand(&batching_scalars);

        let verifier_computed_sumcheck_claim = inner_product(&s_hat_u, &eq_batching_scalars);

        let rs_eq_mle = ring_switch_eq_indicator(&eval_point_upper, &batching_scalars);



        // let packed_sumcheck_prover = 
        //     PackedSumcheck::new(
        //         packed_mle, 
        //         packed_mle, 
        //         verifier_computed_sumcheck_claim, 
        //         FoldDirection::HighToLow
        //     );



        

    }


}