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

// pub struct RingMulSumcheck<F: Field,K: ExtensionField<F>> { 
//     log_n: usize,
//     sumcheck_prover: BivariateMLECheckProver<K>,
//     _phantom: PhantomData<(F, K)>,
// }

// #[allow(non_snake_case)]
// impl<F: Field, K: ExtensionField<F>> RingMulSumcheck<F, K> {
//     /// a, b, c are ring elements 
//     /// c = ab
//     pub fn new(
//         a: Vec<F>, 
//         b: Vec<F>,
//         c: Vec<F>, 
//         transcript: &mut ProverTranscript<K>
//     ) -> Self {
//         debug_assert_eq!(a.len(), b.len());

//         let n = a.len();

//         let b_lifted = (0..n).map(|i| K::lift(b[i])).collect::<Vec<K>>();
//         let c_lifted = (0..n).map(|i| K::lift(c[i])).collect::<Vec<K>>();

//         // let n = N as usize;
//         let n = a.len();
//         let log_n = n.ilog2() as usize;

//         // verifier challenge
//         let alpha = transcript.sample_field_vector(log_n);
//         let eq_alpha = tensor_expand(&alpha);

//         // build -1 circulant matrix of a
//         let neg_one_circulant_matrix: Vec<Vec<F>> = f_circulant_matrix(&a, -F::ONE);

//         // e_A = Z_{-1}(a).T * [eq(i, alpha)]_{i \in \{0,1\}^v}
//         let mut e_A = vec![K::ZERO; n];
//         for row in 0..n {
//             for col in 0..n {
//                 e_A[row] += K::lift(neg_one_circulant_matrix[col][row]) * eq_alpha[col];
//             }
//         }

//         // claim = c(alpha) 
//         let claim = inner_product(&c_lifted, &eq_alpha);

//         // write claim to transcript
//         transcript.write_field_elm(claim);

//         // init degree 2 sumcheck prover
//         let sumcheck_prover = BivariateMLECheckProver::new(
//             e_A, b_lifted, claim, FoldDirection::LowToHigh);

//         Self { log_n, sumcheck_prover, _phantom: PhantomData }
//     }

//     pub fn prove(mut self, transcript: &mut ProverTranscript<K>) -> Result<ProverTranscript<K>, Error> {
//         let mut claim = self.sumcheck_prover.claim;
//         let mut beta = Vec::with_capacity(self.log_n);

//         for round in 0..self.log_n {
//             // round msg
//             let g = self.sumcheck_prover.execute().unwrap();
//             transcript.write_field_vec(&g);

//             // sample folding challenge
//             beta.push(transcript.sample_field_elm());

//             // compute next round claim
//             claim = check_round_msg_consistency_quadratic(&g, claim, beta[round]);

//             // fold
//             self.sumcheck_prover.fold(beta[round]).unwrap();
//         }

//         // final sumcheck check
//         let final_msg = self.sumcheck_prover.finalize().unwrap();
//         let final_claim = final_msg[0] * final_msg[1];
//         debug_assert_eq!(final_claim, claim, "final product check failed");



//         // // construct d
//         // let eq_beta = tensor_expand(&beta);
//         // let eq_beta_neg_one_circulant_matrix: Vec<Vec<F>> = f_circulant_matrix(&eq_beta, -F::ONE);

//         // // d = Z_{-1}(eq_beta)^T * eq_alpha
//         // let mut d = vec![F::ZERO; n];
//         // for row in 0..n {
//         //     for col in 0..n {
//         //         d[row] += eq_beta_neg_one_circulant_matrix[col][row] * eq_alpha[col]; // transpose
//         //     }
//         // }



//         Ok(transcript.clone())
//     }

//     /// ! We probably need to sort out what needs to be committed for this? .. but for now this will just verify the sumcheck ...
//     pub fn verify(log_n: usize, transcript: &mut VerifierTranscript<K>) -> Result<(K, Vec<K>, Vec<K>), Error> {

//         let alpha = transcript.sample_field_vector(log_n);

//         let mut claim = transcript.read_field_elm();

//         let mut folding_challenges = Vec::with_capacity(log_n);
//         for round in 0..log_n {
//             let g = transcript.read_field_vec();
//             folding_challenges.push(transcript.sample_field_elm());
//             claim = check_round_msg_consistency_quadratic(&g, claim, folding_challenges[round]);
//         }

//         Ok((claim, alpha, folding_challenges))
//     }
// }


#[cfg(test)]
#[allow(non_snake_case)]
mod tests {
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{field::Field, fermat::Fp257},
        core::utils::{tensor_expand, inner_product}, ring_iop::ntt::{N, OMEGA_N, OMEGA_2N, matmul},
        ring_iop::ring_ops::{circulant_matrix_ring_mul, f_circulant_matrix, ring_mul_negacyclic_ntt},
        sumcheck::{sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic}, bivariate_mlecheck::BivariateMLECheckProver},
    };

    type F = Fp257;
    // type K = OddPrimeTower16<F>;

    // fn run_ring_mul_iop(valid_claim: bool) {
    //     let mut rng = StdRng::seed_from_u64(0u64);

    //     // two ring elements
    //     let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
    //     let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

    //     let log_n = a.len().ilog2() as usize;

    //     // c = ab
    //     let c: Vec<F> = match valid_claim {
    //         true => circulant_matrix_ring_mul(&a, &b),
    //         false => (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>()
    //     };

    //     // init prover
    //     let mut transcript = ProverTranscript::<K>::new();
    //     let ring_mul_sumcheck = RingMulSumcheck::new(a.clone(), b.clone(), c.clone(), &mut transcript);

    //     // prove
    //     let transcript = ring_mul_sumcheck.prove(&mut transcript).unwrap();

    //     // verify
    //     let mut verifier_transcript = transcript.to_verifier();
    //     let (claim, alpha, folding_challenges) = 
    //         RingMulSumcheck::verify(log_n, &mut verifier_transcript).unwrap();

    //     // next check that final claim is consistent w/ the actual eval
    //     let eq_alpha = tensor_expand(&alpha);
    //     let eq_folding_challenges = tensor_expand(&folding_challenges);

    //     // build -1 circulant matrix of a
    //     let neg_one_circulant_matrix: Vec<Vec<F>> = f_circulant_matrix(&a, -F::ONE);
    
    //     // e_A = Z_{-1}(a).T * [eq(i, alpha)]_{i \in \{0,1\}^v}
    //     let mut e_A = vec![K::ZERO; N];
    //     for row in 0..N {
    //         for col in 0..N {
    //             e_A[row] += K::lift(neg_one_circulant_matrix[col][row]) * eq_alpha[col];
    //         }
    //     }
        
    //     // evaluate e_A at folding challenges
    //     let e_A_at_folding_challenges = inner_product(&e_A, &eq_folding_challenges);

    //     // evaluate b at folding challenges
    //     let b_lifted = (0..N).map(|i| K::lift(b[i])).collect::<Vec<K>>();
    //     let b_at_folding_challenges = inner_product(&b_lifted, &eq_folding_challenges);

    //     // check that the sumcheck claim is consistent with the actual eval
    //     assert_eq!(e_A_at_folding_challenges * b_at_folding_challenges, claim);
    // }

    // #[test] fn test_ring_mul_iop_valid() { run_ring_mul_iop(true); }
    // #[test] #[should_panic] fn test_ring_mul_iop_invalid() { run_ring_mul_iop(false); }
    

    #[test]
    fn test_ring_multiplications_match() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // compute c = a*b both ways
        let c_by_ntt = ring_mul_negacyclic_ntt(a.clone(), b.clone());
        let a_times_b = circulant_matrix_ring_mul(&a, &b);

        assert_eq!(a_times_b, c_by_ntt);
    }

    #[test]
    fn test_ring_mul_iop_algebra() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let n = N as usize;
        let log_n = n.ilog2() as usize;

        // two ring elements and their product c = ab
        let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let c: Vec<F> = circulant_matrix_ring_mul(&a, &b);

        // first verifier challenge
        let alpha = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_alpha = tensor_expand(&alpha);

        // e_A = Z_{-1}(a).T * [eq(i, alpha)]_{i \in \{0,1\}^v}
        let mut e_A = vec![F::ZERO; N];
        let neg_one_circulant_matrix: Vec<Vec<F>> = f_circulant_matrix(&a, -F::ONE);
        for row in 0..N {
            for col in 0..N {
                e_A[row] += neg_one_circulant_matrix[col][row] * eq_alpha[col];
            }
        }

        // sumcheck folding challenges (this would be sampled during the sumcheck in a real impl)
        let beta = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        
        // claim = c(alpha)
        let initial_claim = inner_product(&c, &eq_alpha);

        let mut claim = initial_claim;

        // init ring mul sumcheck prover
        let mut ring_mul_sumcheck_prover = BivariateMLECheckProver::new(
            e_A.clone(), 
            b.clone(), 
            claim, 
            FoldDirection::LowToHigh
        );

        // run ring mul sumcheck
        for round in 0..log_n {
            let g = ring_mul_sumcheck_prover.execute().unwrap();
            claim = check_round_msg_consistency_quadratic(&g, claim, beta[round]);
            ring_mul_sumcheck_prover.fold(beta[round]).unwrap();
        }

        // final sumcheck check
        let first_final_msg = ring_mul_sumcheck_prover.finalize().unwrap();
        let final_claim = first_final_msg[0] * first_final_msg[1];
        assert_eq!(final_claim, claim, "final product check failed");

        // construct -1 circulant mat of eq_beta
        let eq_beta = tensor_expand(&beta);
        let eq_beta_neg_one_circulant_matrix: Vec<Vec<F>> = f_circulant_matrix(&eq_beta, -F::ONE);

        // d = Z_{-1}(eq_beta)^T * eq_alpha
        let mut d = vec![F::ZERO; N];
        for row in 0..N {
            for col in 0..N {
                d[row] += eq_beta_neg_one_circulant_matrix[col][row] * eq_alpha[col]; // transpose
            }
        }
    
        let mut claim_2 = first_final_msg[0];

        let mut second_sumcheck_prover = BivariateMLECheckProver::new(
            a.clone(),
            d.clone(),
            claim_2,
            FoldDirection::LowToHigh
        );

        // folding challenges for the second sumcheck
        let gamma = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        for round in 0..log_n {
            let g = second_sumcheck_prover.execute().unwrap();
            claim_2 = check_round_msg_consistency_quadratic(&g, claim_2, gamma[round]);
            second_sumcheck_prover.fold(gamma[round]).unwrap();
        }

        // final sumcheck check
        let second_final_msg = second_sumcheck_prover.finalize().unwrap();
        let second_final_claim = second_final_msg[0] * second_final_msg[1];
        assert_eq!(second_final_claim, claim_2, "second final product check failed");


        let eq_gamma = tensor_expand(&gamma);

        let c_alpha_opening = inner_product(&c, &eq_alpha);
        let b_at_beta_opening = inner_product(&b, &eq_beta);
        let a_at_gamma_opening = inner_product(&a, &eq_gamma);

        // verifier computes this
        let d_at_gamma_opening = inner_product(&d, &eq_gamma); 

        assert_eq!(c_alpha_opening, initial_claim, "c(alpha) opening failed");
        assert_eq!(b_at_beta_opening, first_final_msg[1], "b(beta) opening failed");
        assert_eq!(a_at_gamma_opening, second_final_msg[0], "a(gamma) opening failed");
        assert_eq!(d_at_gamma_opening, second_final_msg[1], "d(gamma) opening failed");
    }

    pub fn omega_n_powers(n: usize, omega_n: F) -> Vec<F> {
        (0..n).map(|i| omega_n.power(i as u32)).collect::<Vec<F>>()
    }

    pub fn omega_n_inv_powers(n: usize, omega_n: F) -> Vec<F> {
        omega_n_powers(n, omega_n.invert())
    }

    pub fn ntt_matrix(n: usize, omega_n_powers: &Vec<F>) -> Vec<F> {
        let mut ntt_matrix = vec![vec![F::ZERO; n]; n];
        for i in 0..n {
            for j in 0..n {
                ntt_matrix[i][j] = omega_n_powers[(i * j) % n];
            }
        }
        ntt_matrix.into_iter().flatten().collect::<Vec<F>>()
    }

    pub fn intt_matrix(n: usize, omega_n_inv_powers: &Vec<F>, n_inv_field_elm: F) -> Vec<F> {
        let mut intt_matrix = vec![vec![F::ZERO; n]; n];
        for i in 0..n {
            for j in 0..n {
                intt_matrix[i][j] = omega_n_inv_powers[(i * j) % n] * n_inv_field_elm;
            }
        }
        intt_matrix.into_iter().flatten().collect::<Vec<F>>()
    }

    #[test]
    fn test_ntt_intt_matmul_is_identity() {
        // precompute root of unity powers
        let omega_n_powers = omega_n_powers(N, OMEGA_N);
        let omega_n_inv_powers = omega_n_inv_powers(N, OMEGA_N);

        let ntt_matrix_flattened = ntt_matrix(N, &omega_n_powers);
        let intt_matrix_flattened = intt_matrix(N, &omega_n_inv_powers, Fp257(N as u16).invert());

        let I = matmul(&ntt_matrix_flattened, &intt_matrix_flattened, N, N, N);

        // check NTT * INTT = I
        for i in 0..N {
            for j in 0..N {
                if i == j {assert_eq!(I[i * N + j], F::ONE); } 
                else { assert_eq!(I[i * N + j], F::ZERO); }
            }
        }
    }

    #[test]
    fn test_neg_one_circulant_matmul_mle_matches_direct_computation() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let c: Vec<F> = circulant_matrix_ring_mul(&a, &b);


        // omega 2n powers twist vector are the same as (-1)^(i/n) when n = 64
        let eta = (0..N).map(|i| OMEGA_2N.power(i as u32)).collect::<Vec<F>>();
        assert_eq!(OMEGA_2N.power(N as u32), -F::ONE);


        let omega_n_powers = omega_n_powers(N, OMEGA_N);
        let omega_n_inv_powers = omega_n_inv_powers(N, OMEGA_N);

        let ntt_matrix = ntt_matrix(N, &omega_n_powers);
        let intt_matrix = intt_matrix(N, &omega_n_inv_powers, Fp257(N as u16).invert());


        let a_twist = a.iter().enumerate().map(|(i, x)| *x * eta[i]).collect::<Vec<F>>();
        let b_twist = b.iter().enumerate().map(|(i, x)| *x * eta[i]).collect::<Vec<F>>();


        let a_twist_ntt = matmul(&ntt_matrix, &a_twist, N, N, 1);
        let b_twist_ntt = matmul(&ntt_matrix, &b_twist, N, N, 1);

        let a_b_freq_hadamard = (0..N).map(|i| a_twist_ntt[i] * b_twist_ntt[i]).collect::<Vec<F>>();
        let a_b_freq_hadamard_intt = matmul(&intt_matrix, &a_b_freq_hadamard, N, N, 1);

        // untwist
        let a_b_freq_hadamard_intt_untwist = a_b_freq_hadamard_intt.iter().enumerate().map(|(i, x)| *x * eta[i].invert()).collect::<Vec<F>>();
        assert_eq!(a_b_freq_hadamard_intt_untwist, c);
    }

    #[test]
    fn test_new_approach() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let n = N as usize;
        let log_n = n.ilog2() as usize;

        let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let c: Vec<F> = circulant_matrix_ring_mul(&a, &b);

        let alpha = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_alpha = tensor_expand(&alpha);

        // A_alpha = Z_{-1}(a).T * [eq(i, alpha)]_{i \in \{0,1\}^v}
        let mut A_alpha = vec![F::ZERO; N];
        let neg_one_circulant_matrix: Vec<Vec<F>> = f_circulant_matrix(&a, -F::ONE);
        for row in 0..N {
            for col in 0..N {
                A_alpha[row] += neg_one_circulant_matrix[col][row] * eq_alpha[col];
            }
        }

        let beta = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        
        let c_alpha = inner_product(&c, &eq_alpha);

        // sumcheck 1 (ring mul)
        let mut claim = c_alpha;
        let mut ring_mul_sumcheck_prover = BivariateMLECheckProver::new(A_alpha.clone(), b.clone(), claim, FoldDirection::LowToHigh);
        for round in 0..log_n {
            let g = ring_mul_sumcheck_prover.execute().unwrap();
            claim = check_round_msg_consistency_quadratic(&g, claim, beta[round]);
            ring_mul_sumcheck_prover.fold(beta[round]).unwrap();
        }

        // final sumcheck check
        let first_final_msg = ring_mul_sumcheck_prover.finalize().unwrap();
        assert_eq!(first_final_msg[0] * first_final_msg[1], claim, "final product check failed");


        let e_A = first_final_msg[0];








        // construct -1 circulant mat of eq_beta
        let eq_beta = tensor_expand(&beta);
        let eq_beta_neg_one_circulant_matrix: Vec<Vec<F>> = f_circulant_matrix(&eq_beta, -F::ONE);

        // d = Z_{-1}(eq_beta)^T * eq_alpha
        let mut d = vec![F::ZERO; N];
        for row in 0..N {
            for col in 0..N {
                d[row] += eq_beta_neg_one_circulant_matrix[col][row] * eq_alpha[col]; // transpose
            }
        }


        assert_eq!(e_A, (0..N).fold(F::ZERO, |acc, i| acc + d[i] * a[i]));



        let mut claim_2 = e_A;

        let mut second_sumcheck_prover = BivariateMLECheckProver::new(
            a.clone(), d.clone(), e_A, FoldDirection::LowToHigh);

        // folding challenges for the second sumcheck
        let gamma = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        for round in 0..log_n {
            let g = second_sumcheck_prover.execute().unwrap();
            claim_2 = check_round_msg_consistency_quadratic(&g, claim_2, gamma[round]);
            second_sumcheck_prover.fold(gamma[round]).unwrap();
        }

        // final sumcheck check
        let second_final_msg = second_sumcheck_prover.finalize().unwrap();
        let second_final_claim = second_final_msg[0] * second_final_msg[1];
        assert_eq!(second_final_claim, claim_2, "second final product check failed");


        // let eq_gamma = tensor_expand(&gamma);

        // let c_alpha_opening = inner_product(&c, &eq_alpha);
        // let b_at_beta_opening = inner_product(&b, &eq_beta);
        // let a_at_gamma_opening = inner_product(&a, &eq_gamma);

        // // verifier computes this
        // let d_at_gamma_opening = inner_product(&d, &eq_gamma); 

        // assert_eq!(c_alpha_opening, initial_claim, "c(alpha) opening failed");
        // assert_eq!(b_at_beta_opening, first_final_msg[1], "b(beta) opening failed");
        // assert_eq!(a_at_gamma_opening, second_final_msg[0], "a(gamma) opening failed");
        // assert_eq!(d_at_gamma_opening, second_final_msg[1], "d(gamma) opening failed");

    }
}