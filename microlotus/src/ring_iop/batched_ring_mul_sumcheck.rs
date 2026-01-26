// use crate::{
//     field::{field::Field, extension_field::ExtensionField},
//     sumcheck::{
//         sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic},
//         bivariate_mlecheck::BivariateMLECheckProver,
//     },
//     ring_iop::ring_ops::f_circulant_matrix,
//     core::{
//         transcript::{ProverTranscript, VerifierTranscript}, utils::Error,
//         utils::{tensor_expand, inner_product},
//     }
// };
// use std::marker::PhantomData;

// pub struct BatchedRingMulSumcheck<F: Field, K: ExtensionField<F>> { 
//     aggregate_claim: K,
//     sumcheck_provers: Vec<BivariateMLECheckProver<K>>,
//     batching_scalars: Vec<K>,
//     log_n: usize,
//     m: usize,
//     _phantom: PhantomData<(F, K)>,
// }

// impl <F: Field, K: ExtensionField<F>> BatchedRingMulSumcheck<F, K> {
//     /// for each i, a_i * b_i = c_i  (ring elements)
//     pub fn new(
//         a_vec: Vec<Vec<F>>,
//         b_vec: Vec<Vec<F>>,
//         c_vec: Vec<Vec<F>>,
//         transcript: &mut ProverTranscript<K>
//     ) -> Self {
//         let m = a_vec.len();
//         let n = a_vec[0].len();
//         let log_n = n.ilog2() as usize;

//         // verifier challenge
//         let alpha = transcript.sample_field_vector(log_n);
//         let eq_alpha = tensor_expand(&alpha);

//         // compute -1 circulant matrix of each ring elm in a_vec
//         let mut e_As = Vec::with_capacity(m);
//         for i in 0..m {
//             let a_i_neg_one_circulant_mat: Vec<Vec<F>> = f_circulant_matrix(&a_vec[i], -F::ONE);
        
//             // e_A = Z_{-1}(a).T * [eq(i, alpha)]_{i \in \{0,1\}^v}
//             let mut e_A = vec![K::ZERO; n];
//             for row in 0..n {
//                 for col in 0..n {
//                     e_A[row] += K::lift(a_i_neg_one_circulant_mat[col][row]) * eq_alpha[col];
//                 }
//             }
//             e_As.push(e_A);
//         }

//         // sample batching scalars for the sumcheck of m ring muls
//         let batching_scalars = transcript.sample_field_vector(m);

//         // lift b, c coefficients to K
//         let mut lifted_b_vec = Vec::with_capacity(m);
//         let mut lifted_c_vec = Vec::with_capacity(m);
//         for i in 0..m {
//             lifted_b_vec.push(b_vec[i].iter().map(|&b_i| K::lift(b_i)).collect::<Vec<K>>());
//             lifted_c_vec.push(c_vec[i].iter().map(|&c_i| K::lift(c_i)).collect::<Vec<K>>());
//         }

//         // compute aggregate and unaggreagated claims
//         let mut aggregate_claim = K::ZERO;
//         let mut unaggreagated_claims = Vec::with_capacity(m);
//         for i in 0..m {
//             unaggreagated_claims.push(inner_product(&lifted_c_vec[i], &eq_alpha));
//             aggregate_claim += batching_scalars[i] * unaggreagated_claims[i];
//         }

//         transcript.write_field_elm(aggregate_claim);

//         // sumcheck provers for each ring mul
//         let sumcheck_provers: Vec<BivariateMLECheckProver<K>> = e_As
//             .into_iter()
//             .zip(lifted_b_vec.into_iter())
//             .zip(unaggreagated_claims.into_iter())
//             .map(|((e_A, b_lifted), claim)| {
//                 BivariateMLECheckProver::new(e_A, b_lifted, claim, FoldDirection::LowToHigh)
//             })
//             .collect();

//         Self { 
//             aggregate_claim, 
//             sumcheck_provers,
//             batching_scalars,
//             log_n,
//             m,
//             _phantom: PhantomData 
//         }
//     }

//     pub fn prove(mut self, transcript: &mut ProverTranscript<K>) -> Result<(K, Vec<Vec<K>>, Vec<K>), Error> {
//         let mut aggregate_claim = self.aggregate_claim;

//         let mut folding_challenges = Vec::with_capacity(self.log_n);
//         for round in 0..self.log_n {

//             // compute round msg
//             let mut aggregate_round_msg = vec![K::ZERO; 3];
//             for i in 0..self.m {
//                 let round_msg_i = self.sumcheck_provers[i].execute().unwrap();
//                 aggregate_round_msg[0] += self.batching_scalars[i] * round_msg_i[0];
//                 aggregate_round_msg[1] += self.batching_scalars[i] * round_msg_i[1];
//                 aggregate_round_msg[2] += self.batching_scalars[i] * round_msg_i[2];
//             }

//             // write aggr round msg to transcript
//             transcript.write_field_vec(&aggregate_round_msg);

//             // sample folding challenge
//             folding_challenges.push(transcript.sample_field_elm());

//             // compute next round claim
//             aggregate_claim = check_round_msg_consistency_quadratic(
//                 &aggregate_round_msg, 
//                 aggregate_claim, 
//                 folding_challenges[round]
//             );

//             // fold each mle
//             for i in 0..self.m {
//                 self.sumcheck_provers[i].fold(folding_challenges[round]).unwrap();
//             }
//         }


//         let mut fully_folded_mles = Vec::with_capacity(self.m);

//         // after all rounds:
//         let mut final_claim = K::ZERO;
//         for (i, mut prover) in self.sumcheck_provers.into_iter().enumerate() {
//             let mle = prover.mle.clone();             
//             let final_msg = prover.finalize()?;   
        
//             final_claim += self.batching_scalars[i] * final_msg[0] * final_msg[1];
//             fully_folded_mles.push(final_msg);
//         }


//         debug_assert_eq!(final_claim, aggregate_claim);


//         Ok((final_claim, fully_folded_mles, folding_challenges))
//     }

//     // requires eval claim reduction to be checked afterwards...
//     pub fn verify(log_n: usize, m: usize, transcript: &mut VerifierTranscript<K>) -> Result<(K, Vec<K>, Vec<K>), Error> {

//         // read verifier challenges
//         let alpha = transcript.sample_field_vector(log_n);
//         let batching_scalars = transcript.sample_field_vector(m);
//         let mut aggregate_claim = transcript.read_field_elm();

//         // check sumcheck
//         let mut folding_challenges = Vec::with_capacity(log_n);
//         for round in 0..log_n {
//             let aggregate_round_msg = transcript.read_field_vec();
//             folding_challenges.push(transcript.sample_field_elm());

//             // check round msg consistency
//             aggregate_claim = check_round_msg_consistency_quadratic(&aggregate_round_msg, aggregate_claim, folding_challenges[round]);
//         }

//         Ok((aggregate_claim, alpha, folding_challenges))
//     }
// }


// #[cfg(test)]
// #[allow(non_snake_case)]
// mod tests {
//     use super::*;
//     use rand::{rngs::StdRng, SeedableRng};
//     use crate::{
//         field::{fermat::Fp257, odd_prime_tower::OddPrimeTower16},
//         core::utils::{tensor_expand, inner_product}, ring_iop::ntt::N,
//         ring_iop::ring_ops::{circulant_matrix_ring_mul, f_circulant_matrix, ring_mul_negacyclic_ntt},
//     };

//     type F = Fp257;
//     type K = OddPrimeTower16<F>;

//     const SWIFFT_LOG_N: usize = 6;
//     const SWIFFT_LOG_M: usize = 4;
//     const SWIFFT_M: usize = 1 << SWIFFT_LOG_M;
//     const SWIFFT_N: usize = 1 << SWIFFT_LOG_N;

//     /// SWIFFT Hash Input
//     fn binary_input(rng: &mut StdRng) -> Vec<Vec<F>> {
//         let mut input = vec![];
//         for i in 0..SWIFFT_M {
//             let mut ring_element = Vec::with_capacity(SWIFFT_N);
//             for j in 0..SWIFFT_N {
//                 match j % 2 {
//                     0 => ring_element.push(F::ONE),
//                     1 => ring_element.push(F::ZERO),
//                     _ => unreachable!(),
//                 }
//             }
//             input.push(ring_element);
//         }
//         input
//     }

//     /// SWIFFT Fixed Multipliers
//     fn fixed_multipliers(rng: &mut StdRng) -> Vec<Vec<F>> {
//         let mut fixed_multipliers = Vec::with_capacity(SWIFFT_M);
//         for i in 0..SWIFFT_M {
//             let mut fixed_multiplier = Vec::with_capacity(SWIFFT_N);
//             for j in 0..SWIFFT_N {
//                 fixed_multiplier.push(F::random(rng));
//             }
//             fixed_multipliers.push(fixed_multiplier);
//         }
//         fixed_multipliers
//     }

//     #[test]
//     fn test_batched_ring_mul() {
//         let mut rng = StdRng::seed_from_u64(0u64);

//         let binary_input = binary_input(&mut rng);
//         let fixed_multipliers = fixed_multipliers(&mut rng);

//         // true individual ring muls 
//         let mut ring_products = Vec::with_capacity(SWIFFT_M);
//         for i in 0..SWIFFT_M {
//             ring_products.push(
//                 circulant_matrix_ring_mul(&binary_input[i], &fixed_multipliers[i])
//             );
//         }

//         // setup sumcheck 
//         let mut transcript = ProverTranscript::<K>::new();
//         let mut batched_sumcheck_prover = BatchedRingMulSumcheck::new(
//             binary_input.clone(),
//             fixed_multipliers.clone(),
//             ring_products.clone(),
//             &mut transcript
//         );

//        let (final_claim, fully_folded_mles, folding_challenges) = 
//             batched_sumcheck_prover.prove(&mut transcript).unwrap();

//         let mut verifier_transcript = transcript.to_verifier();

//         let (aggregate_claim, alpha, folding_challenges) = 
//             BatchedRingMulSumcheck::verify(SWIFFT_LOG_N, SWIFFT_M, &mut verifier_transcript).unwrap();
//     }

//     #[test]
//     fn test_batched_algebra() {
//         let mut rng = StdRng::seed_from_u64(0u64);

//         let binary_input = binary_input(&mut rng);
//         let fixed_multipliers = fixed_multipliers(&mut rng);
//         assert_eq!(binary_input.len(), SWIFFT_M);
//         assert_eq!(fixed_multipliers.len(), SWIFFT_M);

//         // true individual ring muls 
//         let mut ring_products = Vec::with_capacity(SWIFFT_M);
//         for i in 0..SWIFFT_M {
//             let c = circulant_matrix_ring_mul(&binary_input[i], &fixed_multipliers[i]);
//             ring_products.push(c);
//         }

//         // verifier challenge
//         let alpha = (0..SWIFFT_LOG_N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
//         let eq_alpha = tensor_expand(&alpha);

//         // compute -1 circulant matrix of fixed each ring elm in fixed multipliers
//         let mut e_As = Vec::with_capacity(SWIFFT_M);
//         for i in 0..SWIFFT_M {
//             let fixed_multipliers_neg_one_circulant_mat: Vec<Vec<F>> = f_circulant_matrix(&fixed_multipliers[i], -F::ONE);

//             // e_A = Z_{-1}(a).T * [eq(i, alpha)]_{i \in \{0,1\}^v}
//             let mut e_A = vec![F::ZERO; N];
//             for row in 0..N {
//                 for col in 0..N {
//                     e_A[row] += fixed_multipliers_neg_one_circulant_mat[col][row] * eq_alpha[col];
//                 }
//             }

//             e_As.push(e_A);
//         }

//         // sample batching scalars for the sumcheck of m ring muls
//         let batching_scalars = (0..SWIFFT_M).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

//         // true individual ring product evals
//         let mut individual_product_claims = Vec::with_capacity(SWIFFT_M);
//         for i in 0..SWIFFT_M {
//             individual_product_claims.push(inner_product(&ring_products[i], &eq_alpha));
//         }

//         // compute aggregate claim for the batched sumcheck
//         let mut aggregate_claim = F::ZERO;
//         for i in 0..SWIFFT_M {
//             aggregate_claim += batching_scalars[i] * individual_product_claims[i];
//         }

//         let mut claim = aggregate_claim;

//         let mut sumcheck_provers = Vec::with_capacity(SWIFFT_M);
//         for i in 0..SWIFFT_M {
//             sumcheck_provers.push(
//                 BivariateMLECheckProver::new(
//                     e_As[i].clone(), 
//                     binary_input[i].clone(), 
//                     individual_product_claims[i], 
//                     FoldDirection::LowToHigh)
//                 );
//         }

//         let folding_challenges = (0..SWIFFT_LOG_N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

//         for round in 0..SWIFFT_LOG_N {
//             println!("round = {:?}", round);
//             // let individual_round_msgs = 
//             // prover.execute().unwrap();


//             let mut aggregate_round_msg = vec![F::ZERO; 3];

//             for i in 0..SWIFFT_M {
//                 let round_msg_i = sumcheck_provers[i].execute().unwrap();
//                 // transcript.write_field_vec(&g);

//                 aggregate_round_msg[0] += batching_scalars[i] * round_msg_i[0];
//                 aggregate_round_msg[1] += batching_scalars[i] * round_msg_i[1];
//                 aggregate_round_msg[2] += batching_scalars[i] * round_msg_i[2];
//             }


//             claim = check_round_msg_consistency_quadratic(&aggregate_round_msg, claim, folding_challenges[round]);


//             for i in 0..SWIFFT_M {
//                 sumcheck_provers[i].fold(folding_challenges[round]).unwrap();
//             }
//         }



//         let mut final_msgs = Vec::with_capacity(SWIFFT_M);
//         for i in 0..SWIFFT_M {
//             final_msgs.push(sumcheck_provers[i].clone().finalize().unwrap());
//         }

//         let mut final_claim = F::ZERO;
//         for i in 0..SWIFFT_M {
//             final_claim += batching_scalars[i] * final_msgs[i][0] * final_msgs[i][1];
//         }

//         assert_eq!(final_claim, claim, "final product check failed");
//     }

// }