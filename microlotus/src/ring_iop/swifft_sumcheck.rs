use crate::{
    field::{field::Field, extension_field::ExtensionField, fermat::Fp257, odd_prime_tower::OddPrimeTower16},
    sumcheck::{
        sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic},
        bivariate_mlecheck::BivariateMLECheckProver,
    },
    ring_iop::{ring_ops::f_circulant_matrix, booleanity_sumcheck::booleanity_sumcheck_round_msg},
    core::{
        transcript::{ProverTranscript, VerifierTranscript}, utils::Error,
        utils::{tensor_expand, inner_product, fold_mle_low_to_high},
    },
    pcs::{
        batched_fri_binius::{BatchedFRIBinius, verify_batched_fri_binius_non_interactive}, 
        pcs::BatchedPCSProver, 
        ring_switching::{pack_mle, lift_unpacked_mle_coeffs}
    },
    iopp::{rfc_prebuilt_table::RandomFoldableCode, merkle_tree::MerkleTreeKeccak},
    profile,
};
use std::marker::PhantomData;
use rand::{rngs::StdRng, SeedableRng};
use std::time::Instant;

const SWIFFT_LOG_N: usize = 6;
const SWIFFT_LOG_M: usize = 4;
const SWIFFT_M: usize = 1 << SWIFFT_LOG_M;
const SWIFFT_N: usize = 1 << SWIFFT_LOG_N;

const SWIFFT_LOG_N_PACKED: usize = SWIFFT_LOG_N - K::LOG_DEGREE;

type F = Fp257;
type K = OddPrimeTower16<F>;

type MT = MerkleTreeKeccak;

pub struct SWIFFTCheck<F: Field, K: ExtensionField<F>> { 
    batched_initial_sumcheck_claim: K,
    alpha: Vec<K>,
    batched_ring_mul_sumcheck_provers: Vec<BivariateMLECheckProver<K>>,
    batching_scalars_ring_mul: Vec<K>,
    batching_scalars_booleanity: Vec<K>,
    input_batched_pcs: BatchedFRIBinius<F, K, MT>,
    multipliers_batched_pcs: BatchedFRIBinius<F, K, MT>,
    output_batched_pcs: BatchedFRIBinius<F, K, MT>,
    lifted_multipliers: Vec<Vec<K>>,
    output_evals_at_alpha: Vec<K>,
    n: usize,
    log_n: usize,
    m: usize,
    _phantom: PhantomData<(F, K)>,
}

impl <F: Field, K: ExtensionField<F>> SWIFFTCheck<F, K> {
    /// Commits to each of the m swifft input, output, and multiplier mles (m of each)
    /// ! should thhis be called commit with all the other stuff that happens inside?
    pub fn commit(
        swifft_input: Vec<Vec<F>>,
        swifft_fixed_multipliers: Vec<Vec<F>>,
        swifft_output: Vec<Vec<F>>,
        inv_log_rate: usize,
        num_fri_queries: usize,
        oracle_skip_arity: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
    ) -> Self {
        profile!("SWIFFTCheck::commit");

        let m = swifft_input.len();
        let n = swifft_input[0].len();
        let log_n = n.ilog2() as usize;

        // pack mles
        let packed_input = swifft_input.iter().map(|in_i| pack_mle(in_i)).collect::<Vec<Vec<K>>>();
        let packed_multipliers = swifft_fixed_multipliers.iter().map(|fm_i| pack_mle(fm_i)).collect::<Vec<Vec<K>>>();
        let packed_output = swifft_output.iter().map(|out_i| pack_mle(out_i)).collect::<Vec<Vec<K>>>();

        // init batched pcs provers for input, fixed multipliers, and output respectively
        let mut input_batched_pcs = BatchedFRIBinius::<F, K, MT>::new(log_n, inv_log_rate, num_fri_queries, oracle_skip_arity);
        let mut multipliers_batched_pcs = BatchedFRIBinius::<F, K, MT>::new(log_n, inv_log_rate, num_fri_queries, oracle_skip_arity);
        let mut output_batched_pcs = BatchedFRIBinius::<F, K, MT>::new(log_n, inv_log_rate, num_fri_queries, oracle_skip_arity);
        
        // commit to packed input mles
        input_batched_pcs.commit(&packed_input, &encoding_scheme, transcript).unwrap();
        multipliers_batched_pcs.commit(&packed_multipliers, &encoding_scheme, transcript).unwrap();
        output_batched_pcs.commit(&packed_output, &encoding_scheme, transcript).unwrap();

        // set mles internally in the provers (doesnt write to transcript)
        input_batched_pcs.set_mles(packed_input);
        multipliers_batched_pcs.set_mles(packed_multipliers);
        output_batched_pcs.set_mles(packed_output);

        // sample verifier challenge
        let alpha = transcript.sample_field_vector(log_n);
        let eq_alpha = tensor_expand(&alpha);

        // compute -1 circulant matrix of each ring elm in a_vec
        let mut e_As = Vec::with_capacity(m);
        for i in 0..m {
            e_As.push(Self::compute_e_A(&swifft_fixed_multipliers[i], &eq_alpha));
        }

        // sample batching scalars for both the m ring mul sumchecks and m booleanity checks
        let batching_scalars_ring_mul = transcript.sample_field_vector(m);
        let batching_scalars_booleanity = transcript.sample_field_vector(m);

        // lift coefficients to K
        let mut lifted_input: Vec<Vec<K>> = Vec::with_capacity(m);
        let mut lifted_output: Vec<Vec<K>> = Vec::with_capacity(m);
        let mut lifted_multipliers: Vec<Vec<K>> = Vec::with_capacity(m);
        for i in 0..m {
            lifted_input.push(lift_unpacked_mle_coeffs(&swifft_input[i]));
            lifted_output.push(lift_unpacked_mle_coeffs(&swifft_output[i]));
            lifted_multipliers.push(lift_unpacked_mle_coeffs(&swifft_fixed_multipliers[i]));
        }

        let output_evals_at_alpha = (0..m).map(
            |i| inner_product(&lifted_output[i], &eq_alpha)
        ).collect::<Vec<K>>();

        // compute batched claim for the m batched ring-mul sumchecks and
        // the m booleanity sumchecks on b... Also collect each individual claim...
        let mut batched_initial_sumcheck_claim = K::ZERO;
        let mut unbatched_claims = Vec::with_capacity(m);
        for i in 0..m {
            unbatched_claims.push(inner_product(&lifted_output[i], &eq_alpha));
            batched_initial_sumcheck_claim += batching_scalars_ring_mul[i] * unbatched_claims[i];
            // expected booleanity sumcheck claims are zero, so no need to acc into the aggregate claim
        }

        // write batched claim to transcript
        transcript.write_field_elm(batched_initial_sumcheck_claim);

        // init degree 2 sumcheck provers for each ring mul. The round msg internal to these 
        // sumchecks will be used for the ring mul sumchecks. The booleanity sumcheck will 
        // take advantage of the folding that happens in these sumchecks to compute the round 
        // msg of the booleanity sumcheck, but we dont need to explicitly fold outsde of here,
        // because we can just treat them as virtual polynomials 
        let batched_ring_mul_sumcheck_provers: Vec<BivariateMLECheckProver<K>> = e_As
            .into_iter()
            .zip(lifted_input.into_iter())
            .zip(unbatched_claims.into_iter())
            .map(|((e_A, input_lifted), claim)| {
                BivariateMLECheckProver::new(e_A, input_lifted, claim, FoldDirection::LowToHigh)
            })
            .collect();


        Self {
            batched_initial_sumcheck_claim,
            batched_ring_mul_sumcheck_provers,
            batching_scalars_ring_mul,
            batching_scalars_booleanity,
            input_batched_pcs,
            multipliers_batched_pcs,
            output_batched_pcs,
            alpha,
            output_evals_at_alpha,
            log_n,
            m,
            n,
            lifted_multipliers,
            _phantom: PhantomData,
        }
    }

    pub fn prove(
        mut self, 
        encoding_scheme: &RandomFoldableCode<K>, 
        transcript: &mut ProverTranscript<K>
    ) -> Result<(), Error>  { 
        profile!("SWIFFTCheck::prove");

        let (
            first_sumcheck_final_claim, 
            second_sumcheck_final_claim, 
            eval_claims_input, 
            eval_claims_fixed_multipliers, 
            beta, 
            gamma
        ) = self.prove_sumcheck(transcript)?;

        self.prove_openings(
            first_sumcheck_final_claim, 
            second_sumcheck_final_claim, 
            eval_claims_input, 
            eval_claims_fixed_multipliers, 
            beta, 
            gamma,
            encoding_scheme, 
            transcript
        )?;

        Ok(())
    }

    pub fn prove_sumcheck(
        &mut self, 
        transcript: &mut ProverTranscript<K>
    ) -> Result<(K, K, Vec<K>, Vec<K>, Vec<K>, Vec<K>), Error> {
        profile!("SWIFFTCheck::prove_sumcheck");
        
        // batched sumcheck claim for ring mul + booleanity sumchecks
        let mut batched_sumcheck_claim = self.batched_initial_sumcheck_claim;

        // run first batched sumcheck for ring mul + booleanity sumchecks
        let mut beta = Vec::with_capacity(self.log_n);
        for round in 0..self.log_n {

            // init batched round message
            let mut batched_round_msg = vec![K::ZERO; 3];

            // batch round msgs for the ring mul sumchecks
            for i in 0..self.m {
                let round_msg_i = self.batched_ring_mul_sumcheck_provers[i].execute().unwrap();
                batched_round_msg[0] += self.batching_scalars_ring_mul[i] * round_msg_i[0];
                batched_round_msg[1] += self.batching_scalars_ring_mul[i] * round_msg_i[1];
                batched_round_msg[2] += self.batching_scalars_ring_mul[i] * round_msg_i[2];
            }

            // also batch in the booleanity sumcheck round msgs
            for i in 0..self.m {
                let booleanity_round_msg = booleanity_sumcheck_round_msg(
                    &self.batched_ring_mul_sumcheck_provers[i].transparent_mle,  // transparent mle is the second mle, this name should be changed..
                    FoldDirection::LowToHigh
                )?;

                batched_round_msg[0] += self.batching_scalars_booleanity[i] * booleanity_round_msg[0];
                batched_round_msg[1] += self.batching_scalars_booleanity[i] * booleanity_round_msg[1];
                batched_round_msg[2] += self.batching_scalars_booleanity[i] * booleanity_round_msg[2];
            }

            // write aggr round msg to transcript
            transcript.write_field_vec(&batched_round_msg);

            // sample folding challenge
            beta.push(transcript.sample_field_elm());

            // compute next round claim
            batched_sumcheck_claim = check_round_msg_consistency_quadratic(
                &batched_round_msg, batched_sumcheck_claim, beta[round]);

            // fold each mle
            for i in 0..self.m {
                self.batched_ring_mul_sumcheck_provers[i].fold(beta[round]).unwrap();
            }
        }

        // compute the final claim and expose the fully folded mles for proving the openings


        // here we compute the reduction claimed by the prover after running all m+m sumchecks
        // this loop does a linear combo of each claim w/ its batching scalar for both the 
        // booleanity sumcheck and the ring muls
        let mut first_sumcheck_final_claim = K::ZERO;
        let mut first_sumcheck_fully_folded_mles = Vec::with_capacity(self.m);

        // these are proven by the second sumcheck reduction, so these arent opened directly
        let mut eval_claims_e_A_beta = Vec::with_capacity(self.m);

        for (i, mut prover) in self.batched_ring_mul_sumcheck_provers.drain(..).enumerate() {
            debug_assert_eq!(prover.mle.len(), 1);

            let final_msg = prover.finalize()?;   // e_A(alpha, beta), b(beta)
        
            eval_claims_e_A_beta.push(final_msg[0]);


            // ring mul
            first_sumcheck_final_claim += self.batching_scalars_ring_mul[i] * final_msg[0] * final_msg[1];
            // booleanity 
            first_sumcheck_final_claim += self.batching_scalars_booleanity[i] * (final_msg[1] * (final_msg[1] - K::ONE));
            // collect
            first_sumcheck_fully_folded_mles.push(final_msg);

        }

        debug_assert_eq!(first_sumcheck_final_claim, batched_sumcheck_claim);

        // write claims e_A(beta) to transcript
        transcript.write_field_vec(&eval_claims_e_A_beta);



        // Next, in order to convince the verifier that the e_A polynomials are correctly 
        // computed from a, we engage in another sumcheck to relate to a


        // construct -1 circulant mat of eq_beta
        let eq_beta = tensor_expand(&beta);
        let eq_alpha = tensor_expand(&self.alpha);
        let eq_beta_neg_one_circulant_matrix: Vec<Vec<K>> = f_circulant_matrix(&eq_beta, -K::ONE);

        // d = Z_{-1}(eq_beta)^T * eq_alpha
        let mut d = vec![K::ZERO; self.n];
        for row in 0..self.n {
            for col in 0..self.n {
                d[row] += eq_beta_neg_one_circulant_matrix[col][row] * eq_alpha[col]; // transpose
            }
        }


        // sample batching scalars for the second sumcheck
        let mut batching_scalars_second_sumcheck = transcript.sample_field_vector(self.m);

        // compute claim for the second sumcheck
        let mut second_sumcheck_claim = K::ZERO;
        for i in 0..self.m {
            second_sumcheck_claim += batching_scalars_second_sumcheck[i] * first_sumcheck_fully_folded_mles[i][0];
        }

        transcript.write_field_elm(second_sumcheck_claim);

        let mut gamma = Vec::with_capacity(self.log_n);

        let mut lifted_multipliers = self.lifted_multipliers.clone(); // ! remove clone at some point

        for round in 0..self.log_n {
            let mut batched_round_msg = vec![K::ZERO; 3];
            for i in 0..self.m {
                let second_sumcheck_round_msg = Self::round_msg_sumcheck_2(
                    &d, 
                    &lifted_multipliers[i], 
                    FoldDirection::LowToHigh
                )?;

                batched_round_msg[0] += batching_scalars_second_sumcheck[i] * second_sumcheck_round_msg[0];
                batched_round_msg[1] += batching_scalars_second_sumcheck[i] * second_sumcheck_round_msg[1];
                batched_round_msg[2] += batching_scalars_second_sumcheck[i] * second_sumcheck_round_msg[2];
            }

            transcript.write_field_vec(&batched_round_msg);

            // sample folding challenge
            gamma.push(transcript.sample_field_elm());

            // compute next round claim
            second_sumcheck_claim = check_round_msg_consistency_quadratic(
                &batched_round_msg, 
                second_sumcheck_claim, 
                gamma[round]
            );

            fold_mle_low_to_high(&mut d, gamma[round]);
            for i in 0..self.m {
                fold_mle_low_to_high(&mut lifted_multipliers[i], gamma[round]);
            }
        }


        let mut second_sumcheck_final_claim = K::ZERO;
        debug_assert_eq!(d.len(), 1);
        for i in 0..self.m {
            debug_assert_eq!(lifted_multipliers[i].len(), 1);
            second_sumcheck_final_claim += 
                batching_scalars_second_sumcheck[i] * 
                lifted_multipliers[i][0] * 
                d[0]
        }

        debug_assert_eq!(
            second_sumcheck_final_claim, 
            second_sumcheck_claim,
            "second sumcheck final claim batching inconsistent"
        );

        let mut second_sumcheck_fully_folded_mles = lifted_multipliers;

        // gather claimed openings for input at beta
        let mut eval_claims_input_at_beta = Vec::with_capacity(self.m);
        for i in 0..self.m {
            eval_claims_input_at_beta.push(first_sumcheck_fully_folded_mles[i][1]);  // second pos is bin input evals
        }

        // gather claimed openings for fixed multipliers at gamma
        let mut eval_claims_fixed_multipliers_at_gamma = Vec::with_capacity(self.m);
        for i in 0..self.m {
            eval_claims_fixed_multipliers_at_gamma.push(second_sumcheck_fully_folded_mles[i][0]);  // first pos is fixed multiplier evals
        }

        Ok((
            first_sumcheck_final_claim,
            second_sumcheck_final_claim, 
            eval_claims_input_at_beta,
            eval_claims_fixed_multipliers_at_gamma,
            beta,
            gamma
        ))
    }

    fn round_msg_sumcheck_2(d: &[K], multipliers: &[K], fold_direction: FoldDirection) -> Result<Vec<K>, Error> {
        profile!("SWIFFTCheck::round_msg_sumcheck_2");
        
        let cur_len = d.len();
        let n_half = cur_len >> 1;

        let two = K::ONE + K::ONE;

        let (g_at_0, g_at_1, g_at_alpha) = match fold_direction {
            FoldDirection::HighToLow => {
                let (mut g_at_0, mut g_at_1, mut g_at_alpha) = (K::ZERO, K::ZERO, K::ZERO);
                for i in 0..n_half {
                    let d_lo = d[i];
                    let d_hi = d[n_half + i];
                    
                    let multiplier_lo = multipliers[i];
                    let multiplier_hi = multipliers[n_half + i];

                    let da = d_hi - d_lo;
                    let db = multiplier_hi - multiplier_lo;

                    g_at_0 += d_lo * multiplier_lo;
                    g_at_1 += d_hi * multiplier_hi;

                    let d_alpha = d_lo + two * da;
                    let multiplier_alpha = multiplier_lo + two * db;
                    g_at_alpha += d_alpha * multiplier_alpha;
                }

                (g_at_0, g_at_1, g_at_alpha)
            }
            FoldDirection::LowToHigh => {
                let (mut g_at_0, mut g_at_1, mut g_at_alpha) = (K::ZERO, K::ZERO, K::ZERO);
                for i in 0..n_half {            
                    let d_lo = d[i << 1];
                    let d_hi = d[(i << 1) | 1];
                    let multiplier_lo = multipliers[i << 1];
                    let multiplier_hi = multipliers[(i << 1) | 1];

                    let da = d_hi - d_lo;
                    let db = multiplier_hi - multiplier_lo;

                    g_at_0 += d_lo * multiplier_lo;
                    g_at_1 += d_hi * multiplier_hi;

                    let d_alpha = d_lo + two * da;
                    let multiplier_alpha = multiplier_lo + two * db;
                    g_at_alpha += d_alpha * multiplier_alpha;
                }

                (g_at_0, g_at_1, g_at_alpha)
            }
        };

        Ok(vec![g_at_0, g_at_1, g_at_alpha])
    }
    
    pub fn prove_openings(
        mut self, 
        first_sumcheck_final_claim: K,
        second_sumcheck_final_claim: K,
        eval_claims_input_at_beta: Vec<K>,
        eval_claims_fixed_multipliers_at_gamma: Vec<K>,
        beta: Vec<K>,
        gamma: Vec<K>,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        profile!("SWIFFTCheck::prove_openings");

        // gather eval claims for the binary input mles (// ! this is a bit inneficient, there is a better api)
        self.input_batched_pcs.set_eval_claims(eval_claims_input_at_beta);
        self.input_batched_pcs.set_eval_point(beta);
        self.input_batched_pcs.prove(encoding_scheme, transcript).unwrap();

        // prove openings for the fixed multipliers at gamma
        self.multipliers_batched_pcs.set_eval_claims(eval_claims_fixed_multipliers_at_gamma);
        self.multipliers_batched_pcs.set_eval_point(gamma);
        self.multipliers_batched_pcs.prove(encoding_scheme, transcript).unwrap();

        self.output_batched_pcs.set_eval_claims(self.output_evals_at_alpha);
        self.output_batched_pcs.set_eval_point(self.alpha);
        self.output_batched_pcs.prove(encoding_scheme, transcript).unwrap();

        Ok(())
    }



    pub fn verify(
        transcript: &mut VerifierTranscript<K>,
        log_n: usize, 
        m: usize, 
        encoding_scheme: &RandomFoldableCode<K>,
        inv_log_rate: usize,
        oracle_skip_arity: usize,
        num_fri_queries: usize,
    ) -> Result<(), Error> {
        profile!("SWIFFTCheck::verify");

        let n = 1 << log_n;

        // read batched commit to binary input mles
        let (
            unbatched_input_commits, 
            batched_input_commits, 
            batching_scalars_input
        ) = BatchedFRIBinius::<F, K, MT>::read_aggregate_commitment(m, transcript).unwrap();

        // read batched commit to fixed multipliers mles
        let (
            unbatched_multipliers_commits, 
            batched_multipliers_commits, 
            batching_scalars_multipliers
        ) = BatchedFRIBinius::<F, K, MT>::read_aggregate_commitment(m, transcript).unwrap();

        // read batched commit to output mles
        let (
            unbatched_output_commits, 
            batched_output_commits, 
            batching_scalars_output
        ) = BatchedFRIBinius::<F, K, MT>::read_aggregate_commitment(m, transcript).unwrap();
        
        // read alpha 
        let alpha = transcript.sample_field_vector(log_n);

        // read batching scalars for the ring mul sumchecks and booleanity sumchecks
        let batching_scalars_ring_mul = transcript.sample_field_vector(m);
        let batching_scalars_booleanity = transcript.sample_field_vector(m);

        // read batched claim for the first sumcheck
        let initial_first_sumcheck_batched_claim = transcript.read_field_elm();
        let mut first_sumcheck_batched_claim = initial_first_sumcheck_batched_claim;

        // check batched sumcheck
        let mut beta = Vec::with_capacity(log_n);
        for round in 0..log_n {
            // read batched round msg
            let batched_round_msg = transcript.read_field_vec();

            // gather folding challenges
            beta.push(transcript.sample_field_elm());
        
            // check round msg consistency
            first_sumcheck_batched_claim = check_round_msg_consistency_quadratic(
                &batched_round_msg, first_sumcheck_batched_claim, beta[round]
            );
        }

        // read eval claims for each e_A(beta) 
        // these are claims reduced to by the next sumcheck reduction 
        let eval_claims_e_A_beta = transcript.read_field_vec();

        // sample batching scalars for the second sumcheck
        let mut batching_scalars_second_sumcheck = transcript.sample_field_vector(m);

        // get batched claim for the second sumcheck
        let second_batched_sumcheck_initial_claim = transcript.read_field_elm();
        let mut second_batched_sumcheck_claim = second_batched_sumcheck_initial_claim;

        // verify second sumcheck
        let mut gamma = Vec::with_capacity(log_n);
        for round in 0..log_n {

            // read batched round msg
            let batched_round_msg = transcript.read_field_vec();

            // gather folding challenges
            gamma.push(transcript.sample_field_elm());

            // check round msg consistency
            second_batched_sumcheck_claim = check_round_msg_consistency_quadratic(
                &batched_round_msg, second_batched_sumcheck_claim, gamma[round]
            );
        }


        // verify openings of binary input mles at beta
        let (verified_input_eval_claims, verified_input_eval_point) = 
            verify_batched_fri_binius_non_interactive::<F, K, MT>(
                &unbatched_input_commits, 
                batched_input_commits, 
                batching_scalars_input, 
                transcript, 
                encoding_scheme, 
                inv_log_rate, 
                oracle_skip_arity, 
                num_fri_queries
            ).unwrap();

        // check the eval point is as expected
        assert_eq!(verified_input_eval_point, beta);

        // verify openings of fixed multipliers mles at gamma
        let (verified_multipliers_eval_claims, verified_multipliers_eval_point) = 
        verify_batched_fri_binius_non_interactive::<F, K, MT>(
            &unbatched_multipliers_commits, 
            batched_multipliers_commits, 
            batching_scalars_multipliers, 
            transcript, 
            encoding_scheme, 
            inv_log_rate, 
            oracle_skip_arity, 
            num_fri_queries
        ).unwrap();
    
        // check the eval point is as expected
        assert_eq!(verified_multipliers_eval_point, gamma);

        // verify openings of output mles at alpha
        let (verified_output_eval_claims, verified_output_eval_point) = 
            verify_batched_fri_binius_non_interactive::<F, K, MT>(
                &unbatched_output_commits, 
                batched_output_commits, 
                batching_scalars_output, 
                transcript, 
                encoding_scheme, 
                inv_log_rate, 
                oracle_skip_arity, 
                num_fri_queries
            ).unwrap();

        // check the eval point is as expected
        assert_eq!(verified_output_eval_point, alpha);




        let mut first_sumcheck_final_claim_reconstructed_from_openings = K::ZERO;
        for i in 0..m {
            // batch in ring mul sc
            first_sumcheck_final_claim_reconstructed_from_openings += 
                batching_scalars_ring_mul[i] * 
                eval_claims_e_A_beta[i] * 
                verified_input_eval_claims[i];
            
            // batch in booleanity sc
            first_sumcheck_final_claim_reconstructed_from_openings += 
                batching_scalars_booleanity[i] * 
                (verified_input_eval_claims[i] * (verified_input_eval_claims[i] - K::ONE));
        }

        assert_eq!(
            first_sumcheck_final_claim_reconstructed_from_openings, 
            first_sumcheck_batched_claim
        );

        


        let eq_beta = tensor_expand(&beta);
        let eq_alpha = tensor_expand(&alpha);
        let eq_gamma = tensor_expand(&gamma);

        // construct -1 circulant mat of eq_beta
        let eq_beta_neg_one_circulant_matrix: Vec<Vec<K>> = f_circulant_matrix(&eq_beta, -K::ONE);

        // d = Z_{-1}(eq_beta)^T * eq_alpha
        let mut d = vec![K::ZERO; n];
        for row in 0..n {
            for col in 0..n {
                d[row] += eq_beta_neg_one_circulant_matrix[col][row] * eq_alpha[col]; // transpose
            }
        }

        let d_at_gamma = inner_product(&d, &eq_gamma);

        let mut second_sumcheck_final_claim_reconstructed_from_openings = K::ZERO;
        for i in 0..m {
            second_sumcheck_final_claim_reconstructed_from_openings += 
                batching_scalars_second_sumcheck[i] * 
                verified_multipliers_eval_claims[i] * 
                d_at_gamma;
        }

        assert_eq!(
            second_sumcheck_final_claim_reconstructed_from_openings, 
            second_batched_sumcheck_claim
        );


        let mut first_sumcheck_intial_claim_reconstructed_from_openings = K::ZERO;
        for i in 0..m {
            first_sumcheck_intial_claim_reconstructed_from_openings += 
                batching_scalars_ring_mul[i] * 
                verified_output_eval_claims[i];

        }

        assert_eq!(
            first_sumcheck_intial_claim_reconstructed_from_openings, 
            initial_first_sumcheck_batched_claim
        );


        // check the initial claim of the second sumcheck matches the 
        // claimed e_A(beta) s 
        let mut second_init_reconstructed = K::ZERO;
        for i in 0..m {
            second_init_reconstructed +=
                batching_scalars_second_sumcheck[i] *
                eval_claims_e_A_beta[i];
        }
        assert_eq!(
            second_init_reconstructed, 
            second_batched_sumcheck_initial_claim
        );
        
        

        Ok(())
    }


    // e_A = Z_{-1}(a).T * [eq(i, alpha)]_{i \in \{0,1\}^v}
    fn compute_e_A(a: &[F], eq_alpha: &[K]) -> Vec<K> {
        profile!("SWIFFTCheck::compute_e_A");

        let e_A_neg_one_circulant_mat: Vec<Vec<F>> = f_circulant_matrix(a, -F::ONE);
       
        let mut e_A = vec![K::ZERO; a.len()];
        for row in 0..a.len() {
            for col in 0..a.len() {
                e_A[row] += K::lift(e_A_neg_one_circulant_mat[col][row]) * eq_alpha[col];
            }
        }

        e_A
    }
}


/// SWIFFT Hash Input
pub fn binary_input(rng: &mut StdRng) -> Vec<Vec<F>> {
    let mut input = vec![];
    for i in 0..SWIFFT_M {
        let mut ring_element = Vec::with_capacity(SWIFFT_N);
        for j in 0..SWIFFT_N {
            match j % 2 {
                0 => ring_element.push(F::ONE),
                1 => ring_element.push(F::ZERO),
                _ => unreachable!(),
            }
        }
        input.push(ring_element);
    }
    input
}

/// example swifft fixed multipliers
pub fn fixed_multipliers(rng: &mut StdRng) -> Vec<Vec<F>> {
    let mut fixed_multipliers = Vec::with_capacity(SWIFFT_M);
    for i in 0..SWIFFT_M {
        fixed_multipliers.push(
            (0..SWIFFT_N).map(|_| F::random(rng)).collect::<Vec<F>>());
    }
    fixed_multipliers
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{fermat::Fp257, odd_prime_tower::OddPrimeTower16},
        core::utils::{tensor_expand, inner_product}, ring_iop::ntt::N,
        ring_iop::ring_ops::{circulant_matrix_ring_mul, f_circulant_matrix, ring_mul_negacyclic_ntt},
    };

    const NUM_FRI_QUERIES: usize = 100;
    const ORACLE_SKIP_ARITY: usize = 1;
    const INV_LOG_RATE: usize = 1;

    #[test]
    fn test_swifft_sumcheck() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let fixed_multipliers = fixed_multipliers(&mut rng);
        let binary_input = binary_input(&mut rng);

        // swifft output 
        let mut output = Vec::with_capacity(SWIFFT_M);
        for i in 0..SWIFFT_M {
            output.push(
                circulant_matrix_ring_mul(&binary_input[i], &fixed_multipliers[i]));
        }

        let mut transcript = ProverTranscript::<K>::new();
        let encoding_scheme = RandomFoldableCode::new(SWIFFT_LOG_N_PACKED, 1, &mut rng);

        let swifft_check = SWIFFTCheck::commit(
            binary_input,
            fixed_multipliers,
            output,
            INV_LOG_RATE,
            NUM_FRI_QUERIES,
            ORACLE_SKIP_ARITY,
            &encoding_scheme,
            &mut transcript, 
        );

        swifft_check.prove(&encoding_scheme, &mut transcript).unwrap();

        let mut verifier_transcript = transcript.to_verifier();

        SWIFFTCheck::verify(
            &mut verifier_transcript,
            SWIFFT_LOG_N, 
            SWIFFT_M, 
            &encoding_scheme, 
            INV_LOG_RATE, 
            ORACLE_SKIP_ARITY, 
            NUM_FRI_QUERIES,
        ).unwrap();
    }

    #[test]
    fn test_swifft_m() {
        assert_eq!(SWIFFT_M, 16);
    }

    #[test]
    fn test_swifft_n() {
        assert_eq!(SWIFFT_N, 64);
    }
}