use crate::{
    field::{field::Field, extension_field::ExtensionField, fermat::Fp257, odd_prime_tower::OddPrimeTower16},
    sumcheck::{
        sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic},
        bivariate_mlecheck::BivariateMLECheckProver,
    },
    ring_iop::{ring_ops::f_circulant_matrix, booleanity_sumcheck::booleanity_sumcheck_round_msg},
    core::{
        transcript::{ProverTranscript, VerifierTranscript}, utils::Error,
        utils::{tensor_expand, inner_product},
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
    aggregate_sumcheck_claim: K,
    batching_scalars_ring_mul: Vec<K>,
    batching_scalars_booleanity: Vec<K>,
    sumcheck_provers: Vec<BivariateMLECheckProver<K>>,
    batched_pcs: BatchedFRIBinius<F, K, MT>,
    log_n: usize,
    m: usize,
    _phantom: PhantomData<(F, K)>,
}

// TODO, determine how to commit to the fixed multipliers
// ! the verifier needs some kind of oracle access to e_A

impl <F: Field, K: ExtensionField<F>> SWIFFTCheck<F, K> {
    pub fn commit(
        input: Vec<Vec<F>>,
        output: Vec<Vec<F>>,
        fixed_multipliers: Vec<Vec<F>>,
        transcript: &mut ProverTranscript<K>,
        encoding_scheme: &RandomFoldableCode<K>,
        num_fri_queries: usize,
        oracle_skip_arity: usize,
        inv_log_rate: usize,
    ) -> Self {
        profile!("SWIFFTCheck::commit");

        let m = input.len();
        let n = input[0].len();
        let log_n = n.ilog2() as usize;

        // pack and commit to the binary input mles
        let packed_input = input.iter().map(|input_i| pack_mle(input_i)).collect::<Vec<Vec<K>>>();
        let mut batched_pcs = BatchedFRIBinius::<F, K, MT>::new(log_n, inv_log_rate, num_fri_queries, oracle_skip_arity);
        batched_pcs.commit(&packed_input, &encoding_scheme, transcript).unwrap();
        batched_pcs.set_mles(packed_input);

        // sample verifier challenge
        let alpha = transcript.sample_field_vector(log_n);
        let eq_alpha = tensor_expand(&alpha);

        // compute -1 circulant matrix of each ring elm in a_vec
        let time_start = Instant::now();
        let mut e_As = Vec::with_capacity(m);
        for i in 0..m {
            e_As.push(Self::compute_e_A(&fixed_multipliers[i], &eq_alpha));
        }
        let time_end = Instant::now();
        println!("Time taken to compute e_As: {:?}", time_end.duration_since(time_start));

        // sample batching scalars for both the m ring mul sumchecks and m booleanity checks
        let batching_scalars_ring_mul = transcript.sample_field_vector(m);
        let batching_scalars_booleanity = transcript.sample_field_vector(m);

        // lift coefficients to K
        let mut lifted_input_vec: Vec<Vec<K>> = Vec::with_capacity(m);
        let mut lifted_output_vec: Vec<Vec<K>> = Vec::with_capacity(m);
        for i in 0..m {
            lifted_input_vec.push(lift_unpacked_mle_coeffs(&input[i]));
            lifted_output_vec.push(lift_unpacked_mle_coeffs(&output[i]));
        }

        // compute aggregate claims... (also unnagragated)
        let mut aggregate_sumcheck_claim = K::ZERO;
        let mut unaggreagated_claims = Vec::with_capacity(m);
        for i in 0..m {
            unaggreagated_claims.push(inner_product(&lifted_output_vec[i], &eq_alpha));
            aggregate_sumcheck_claim += batching_scalars_ring_mul[i] * unaggreagated_claims[i];

            // booleanity sumcheck should be zero, so no need to acc into the aggregate claim
        }

        // write aggregate claim to transcript
        transcript.write_field_elm(aggregate_sumcheck_claim);

        // init degree 2 sumcheck provers for each ring mul. The round msg internal to these 
        // sumchecks will be used for the ring mul sumchecks. The booleanity sumcheck will 
        // take advantage of the folding that happens in these sumchecks to compute the round 
        // msg of the booleanity sumcheck, but we dont need to explicitly fold those as 
        // seperate polys, and can instead just treat as virtual polys.
        let sumcheck_provers: Vec<BivariateMLECheckProver<K>> = e_As
            .into_iter()
            .zip(lifted_input_vec.into_iter())
            .zip(unaggreagated_claims.into_iter())
            .map(|((e_A, input_lifted), claim)| {
                BivariateMLECheckProver::new(e_A, input_lifted, claim, FoldDirection::LowToHigh)
            })
            .collect();

        Self {
            batched_pcs,
            sumcheck_provers,
            batching_scalars_ring_mul,
            batching_scalars_booleanity,
            aggregate_sumcheck_claim,
            log_n,
            m,
            _phantom: PhantomData
        }
    }

    pub fn prove(mut self, encoding_scheme: &RandomFoldableCode<K>, transcript: &mut ProverTranscript<K>) -> Result<(Vec<Vec<K>>, Vec<K>), Error> {
        profile!("SWIFFTCheck::prove");

        let (final_claim, fully_folded_mles, folding_challenges) = 
            self.prove_sumcheck(transcript)?;

        self.prove_openings(
            final_claim,
            &fully_folded_mles, 
            &folding_challenges, 
            encoding_scheme, 
            transcript
        )?;

        Ok((fully_folded_mles, folding_challenges))
    }


    pub fn verify(
        log_n: usize, 
        m: usize, 
        transcript: &mut VerifierTranscript<K>,
        encoding_scheme: &RandomFoldableCode<K>,
        inv_log_rate: usize,
        oracle_skip_arity: usize,
        num_fri_queries: usize,


        fully_folded_mles: Vec<Vec<K>>,  // ! This should not be passed in! Remove once possible
    ) -> Result<(), Error> {
        profile!("SWIFFTCheck::verify");

        // read batched commit 
        let (unaggregated_poly_commitments, aggregate_commitment, pcs_batching_scalars) = 
            BatchedFRIBinius::<F, K, MT>::read_aggregate_commitment(m, transcript).unwrap();

        // read verifier challenges
        let alpha = transcript.sample_field_vector(log_n);

        // sample batching scalars for both the m ring mul sumchecks and m booleanity checks
        let batching_scalars_ring_mul = transcript.sample_field_vector(m);
        let batching_scalars_booleanity = transcript.sample_field_vector(m);

        // read aggregate claim
        let mut aggregate_claim = transcript.read_field_elm();
        
        // check batched sumcheck
        let mut folding_challenges = Vec::with_capacity(log_n);
        for round in 0..log_n {
            // round msg
            let aggregate_round_msg = transcript.read_field_vec();

            // gather folding challenges
            folding_challenges.push(transcript.sample_field_elm());
        
            // check round msg consistency
            aggregate_claim = check_round_msg_consistency_quadratic(
                &aggregate_round_msg, aggregate_claim, folding_challenges[round]);
        }



        // ! TODO figure out how to open e_A

        
        // verify input msg openings...
        let (verified_eval_claims, verified_eval_point) = 
            verify_batched_fri_binius_non_interactive::<F, K, MT>(
                &unaggregated_poly_commitments, 
                aggregate_commitment, 
                pcs_batching_scalars,
                transcript, 
                encoding_scheme,
                inv_log_rate, 
                oracle_skip_arity, 
                num_fri_queries
            ).unwrap();


        // reconstruct final claim from openings
        let mut final_claim_reconstructed = K::ZERO;
        for i in 0..m {
            final_claim_reconstructed += batching_scalars_ring_mul[i] * fully_folded_mles[i][0] * fully_folded_mles[i][1];
            final_claim_reconstructed += batching_scalars_booleanity[i] * (fully_folded_mles[i][1] * (fully_folded_mles[i][1] - K::ONE));
        }
        
        assert_eq!(aggregate_claim, final_claim_reconstructed);
        
        Ok(())
    }

    pub fn prove_openings(
        mut self, 
        final_claim: K,
        fully_folded_mles: &Vec<Vec<K>>,
        folding_challenges: &Vec<K>,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>
    ) -> Result<(), Error> {
        profile!("SWIFFTCheck::prove_openings");

        // gather eval claims for the binary input mles (// ! this is a bit inneficient, there is a better api)
        let mut eval_claims_binary_input = Vec::with_capacity(SWIFFT_M);
        for i in 0..self.m {
            eval_claims_binary_input.push(fully_folded_mles[i][1]);  // second pos is bin input eval
        }

        self.batched_pcs.set_eval_claims(eval_claims_binary_input);
        self.batched_pcs.set_eval_point(folding_challenges.clone());
        self.batched_pcs.prove(&encoding_scheme, transcript).unwrap();

        Ok(())
    }

    pub fn prove_sumcheck(&mut self, transcript: &mut ProverTranscript<K>) -> Result<(K, Vec<Vec<K>>, Vec<K>), Error> {
        profile!("SWIFFTCheck::prove_sumcheck");
        

        let mut aggregate_claim = self.aggregate_sumcheck_claim;

        let mut folding_challenges = Vec::with_capacity(self.log_n);
        for round in 0..self.log_n {

            let mut aggregate_round_msg = vec![K::ZERO; 3];

            // aggregate round msgs for the ring mul sumchecks
            for i in 0..self.m {
                let round_msg_i = self.sumcheck_provers[i].execute().unwrap();
                aggregate_round_msg[0] += self.batching_scalars_ring_mul[i] * round_msg_i[0];
                aggregate_round_msg[1] += self.batching_scalars_ring_mul[i] * round_msg_i[1];
                aggregate_round_msg[2] += self.batching_scalars_ring_mul[i] * round_msg_i[2];
            }

            // also aggregate in the booleanity sumcheck round msg
            for i in 0..self.m {
                let booleanity_round_msg = 
                    booleanity_sumcheck_round_msg(&self.sumcheck_provers[i].transparent_mle, FoldDirection::LowToHigh)?;

                aggregate_round_msg[0] += self.batching_scalars_booleanity[i] * booleanity_round_msg[0];
                aggregate_round_msg[1] += self.batching_scalars_booleanity[i] * booleanity_round_msg[1];
                aggregate_round_msg[2] += self.batching_scalars_booleanity[i] * booleanity_round_msg[2];
            }

            // write aggr round msg to transcript
            transcript.write_field_vec(&aggregate_round_msg);

            // sample folding challenge
            folding_challenges.push(transcript.sample_field_elm());

            // compute next round claim
            aggregate_claim = check_round_msg_consistency_quadratic(
                &aggregate_round_msg, 
                aggregate_claim, 
                folding_challenges[round]
            );

            // fold each mle
            for i in 0..self.m {
                self.sumcheck_provers[i].fold(folding_challenges[round]).unwrap();
            }
        }

        // compute the final claim and expose the fully folded mles for proving the openings
        let mut final_claim = K::ZERO;
        let mut fully_folded_mles = Vec::with_capacity(self.m);
        for (i, mut prover) in self.sumcheck_provers.drain(..).enumerate() {
            debug_assert_eq!(prover.mle.len(), 1);

            let final_msg = prover.finalize()?;   // e_A(alpha, fold_challenges), b(fold_challenges)
        
            // ring mul
            final_claim += self.batching_scalars_ring_mul[i] * final_msg[0] * final_msg[1];

            // booleanity 
            final_claim += self.batching_scalars_booleanity[i] * (final_msg[1] * (final_msg[1] - K::ONE));

            // collect
            fully_folded_mles.push(final_msg);
        }

        debug_assert_eq!(final_claim, aggregate_claim);

        Ok((final_claim, fully_folded_mles, folding_challenges))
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
            output,
            fixed_multipliers,
            &mut transcript, 
            &encoding_scheme,
            NUM_FRI_QUERIES,
            ORACLE_SKIP_ARITY,
            INV_LOG_RATE
        );

        let (fully_folded_mles, folding_challenges) = 
            swifft_check.prove(&encoding_scheme, &mut transcript).unwrap();

        let mut verifier_transcript = transcript.to_verifier();

        SWIFFTCheck::verify(
            SWIFFT_LOG_N, 
            SWIFFT_M, 
            &mut verifier_transcript, 
            &encoding_scheme, 
            INV_LOG_RATE, 
            ORACLE_SKIP_ARITY, 
            NUM_FRI_QUERIES,
            fully_folded_mles,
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