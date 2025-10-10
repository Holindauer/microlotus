#[cfg(test)]
mod tests {
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        circuit::example_circuit,
        fri::{FRI, FRIProver},
        random_foldable_code::RandomFoldableCode,
        merkle_tree::MerkleTreeKeccak,
        transcript::ProverTranscript,
        utils::{tensor_expand, inner_product, fold_mle_low_to_high},
        mlecheck::MleCheckProver,
        sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic},
    };

    type F= FermatTower<FermatPrimeField>;

    const LOG_INV_RATE: usize = 1;
    const NUM_FRI_QUERIES: usize = 10;

    /// The polynomial f(x) =  q_l(x) * z_A(x) + q_r(x) * z_B(x) + q_o(x) * z_C(x) + q_m(x) * z_A(x) * z_B(x) + q_c(x)
    /// is degree <= 3 in each variable due to the multiplication gate, which multiplies 3 multilinears q_m * z_A * z_B
    /// This means to uniquely define the sumcheck round message, the prover needs to send at least 4 coefficients 
    /// to the verifier.
    /// 
    /// The univariate round message g, cannot be the pointwise product of mle coefficients, because the combination
    /// is only linear in terms of each multiplicative term. To avoid cross product shenanigans, we need to multiply
    /// intenral to the round message computation at each pair, then create the linear combination of terms.
    ///
    /// The round message polynomial is returned as a vector univariate lagrange coefficients
    /// 
    /// currently set up for low to high folding
    #[allow(non_snake_case)]
    fn round_message(z_A: &[F], z_B: &[F], z_C: &[F], q_l: &[F], q_r: &[F], q_o: &[F], q_m: &[F], q_c: &[F]) -> Vec<F> {
        let n_half = z_A.len() >> 1;

        let (mut g0, mut g1, mut g2, mut g3) = (F::ZERO, F::ZERO, F::ZERO, F::ZERO);
        let (two, three) = (F::ONE + F::ONE, F::ONE + F::ONE + F::ONE);
        for i in 0..n_half {

            let (lo_idx, hi_idx) = (2*i, 2*i + 1);

            // get lagrange coefficientss of each mle at hypercube vertices 2i and 2i+1 (hi/lo pairs)
            let (z_A_lo, z_A_hi) = (z_A[lo_idx], z_A[hi_idx]);
            let (z_B_lo, z_B_hi) = (z_B[lo_idx], z_B[hi_idx]);
            let (z_C_lo, z_C_hi) = (z_C[lo_idx], z_C[hi_idx]);
            let (q_l_lo, q_l_hi) = (q_l[lo_idx], q_l[hi_idx]);
            let (q_r_lo, q_r_hi) = (q_r[lo_idx], q_r[hi_idx]);
            let (q_o_lo, q_o_hi) = (q_o[lo_idx], q_o[hi_idx]);
            let (q_m_lo, q_m_hi) = (q_m[lo_idx], q_m[hi_idx]);
            let (q_c_lo, q_c_hi) = (q_c[lo_idx], q_c[hi_idx]);

            // Form the multiplicative terms of f independently, then combine linearly
            //
            // f(x) =  q_l(x) * z_A(x) + q_r(x) * z_B(x) + q_o(x) * z_C(x) + q_m(x) * z_A(x) * z_B(x) + q_c(x)
            //
            // computing evaluations at 0,1 is straightforward because the mle is in fixed canonical basis
            //
            // to compute the evaluations at 2,3, which are off the cube, we must interpolate each mle at 
            // the challenge value, then combine the product of each to form the full evaluation

            // g_left(x) = \sum_{x \in \{0, 1\}} q_l(z, x) * z_A(z, x)            
            let g_left_at_0 = q_l_lo * z_A_lo;
            let g_left_at_1 = q_l_hi * z_A_hi;
            let g_left_at_2 = (q_l_lo + two * (q_l_hi - q_l_lo)) * (z_A_lo + two * (z_A_hi - z_A_lo)); // degree <= 2 
            let g_left_at_3 = (q_l_lo + three * (q_l_hi - q_l_lo)) * (z_A_lo + three * (z_A_hi - z_A_lo));

            // g_right(x) = \sum_{x \in \{0, 1\}} q_r(z, x) * z_B(z, x)
            let g_right_at_0 = q_r_lo * z_B_lo;
            let g_right_at_1 = q_r_hi * z_B_hi;
            let g_right_at_2 = (q_r_lo + two * (q_r_hi - q_r_lo)) * (z_B_lo + two * (z_B_hi - z_B_lo)); // degree <= 2 
            let g_right_at_3 = (q_r_lo + three * (q_r_hi - q_r_lo)) * (z_B_lo + three * (z_B_hi - z_B_lo));

            // g_out(x) = \sum_{x \in \{0, 1\}} q_o(z, x) * z_C(z, x)
            let g_out_at_0 = q_o_lo * z_C_lo;
            let g_out_at_1 = q_o_hi * z_C_hi;
            let g_out_at_2 = (q_o_lo + two * (q_o_hi - q_o_lo)) * (z_C_lo + two * (z_C_hi - z_C_lo)); // degree <= 2 
            let g_out_at_3 = (q_o_lo + three * (q_o_hi - q_o_lo)) * (z_C_lo + three * (z_C_hi - z_C_lo));
            
            // g_mult(x) = \sum_{x \in \{0, 1\}} q_m(z, x) * z_A(z, x) * z_B(z, x)
            let g_mult_at_0 = q_m_lo * z_A_lo * z_B_lo;
            let g_mult_at_1 = q_m_hi * z_A_hi * z_B_hi;
            let g_mult_at_2 = (q_m_lo + two * (q_m_hi - q_m_lo)) * (z_A_lo + two * (z_A_hi - z_A_lo)) * (z_B_lo + two * (z_B_hi - z_B_lo)); // degree <= 3
            let g_mult_at_3 = (q_m_lo + three * (q_m_hi - q_m_lo)) * (z_A_lo + three * (z_A_hi - z_A_lo)) * (z_B_lo + three * (z_B_hi - z_B_lo));

            // g_const(x) = \sum_{x \in \{0, 1\}} q_c(z, x)
            let g_const_at_0 = q_c_lo; 
            let g_const_at_1 = q_c_hi;
            let g_const_at_2 = q_c_lo + two * (q_c_hi - q_c_lo); // degree <= 1
            let g_const_at_3 = q_c_lo + three * (q_c_hi - q_c_lo); 

            // The overall g(x) is the linear combination g_left(x) + g_right(x) + g_out(x) + g_mult(x) + g_const(x)
            // once we have constructed the mutliplicative terms, then we can combine them linearly
            g0 += g_left_at_0 + g_right_at_0 + g_out_at_0 + g_mult_at_0 + g_const_at_0;
            g1 += g_left_at_1 + g_right_at_1 + g_out_at_1 + g_mult_at_1 + g_const_at_1;
            g2 += g_left_at_2 + g_right_at_2 + g_out_at_2 + g_mult_at_2 + g_const_at_2;
            g3 += g_left_at_3 + g_right_at_3 + g_out_at_3 + g_mult_at_3 + g_const_at_3;
        }

        vec![g0, g1, g2, g3]
    }

    #[test]
    fn test_sumcheck_folding() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_circuit::<F>();


        // z is the multilinear extension of the witness and IO lookup table
        let z = circuit.z.clone();

        let m = circuit.A.len(); // num constraints
        let n = circuit.z.len(); // num witness elms + io

        let s = m.ilog2() as usize;
        let s_prime = n.ilog2() as usize;
        assert_eq!(z.len(), 1 << s_prime);
        
        // Make sure both axes are powers of two
        assert_eq!(m, 1 << s);
        assert_eq!(n, 1 << s_prime);
        
        // z_A, z_B, z_C are mle of Az, Bz, Cz
        let mut z_A = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + circuit.A[i][j] * z[j])).collect::<Vec<F>>();
        let mut z_B = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + circuit.B[i][j] * z[j])).collect::<Vec<F>>();
        let mut z_C = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + circuit.C[i][j] * z[j])).collect::<Vec<F>>();


        // The polynomial f(x) =  q_l(x) * z_A(x) + q_r(x) * z_B(x) + q_o(x) * z_C(x) + q_m(x) * z_A(x) * z_B(x) + q_c(x)
        // is degree <= 3 in each variable due to the multiplication gate, which multiplies 3 multilinears q_m * z_A * z_B
        // This means to uniquely define the sumcheck round message, the prover needs to send at least 4 coefficients 
        // to the verifier.
        
        
        // let mut f = vec![];
        // for x in 0..(1 << s) {
        //     let f_x = circuit.q_l[x] * z_A[x] +
        //         circuit.q_r[x] * z_B[x] +
        //         circuit.q_o[x] * z_C[x] +
        //         circuit.q_m[x] * z_A[x] * z_B[x] +
        //         circuit.q_c[x];
        //     f.push(f_x);
        // }

        let mut q_l = circuit.q_l.clone();
        let mut q_r = circuit.q_r.clone();
        let mut q_o = circuit.q_o.clone();
        let mut q_m = circuit.q_m.clone();
        let mut q_c = circuit.q_c.clone();


        // verifier samples tau \in F^s
        let tau = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_tau = tensor_expand(&tau);
        
        // sanity check
        assert_eq!(F::ONE, eq_tau.iter().copied().fold(F::ZERO, |a,b| a + b));

        // folding challenges
        let r = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // compute z_A(r), z_B(r), z_C(r), q_l(r), q_r(r), q_o(r), q_m(r), q_c(r)
        for i in 0..s {

            fold_mle_low_to_high(&mut z_A, r[i]);
            fold_mle_low_to_high(&mut z_B, r[i]);
            fold_mle_low_to_high(&mut z_C, r[i]);
            fold_mle_low_to_high(&mut q_l, r[i]);
            fold_mle_low_to_high(&mut q_r, r[i]);
            fold_mle_low_to_high(&mut q_o, r[i]);
            fold_mle_low_to_high(&mut q_m, r[i]);
            fold_mle_low_to_high(&mut q_c, r[i]);
        }
        for folded in [z_A, z_B, z_C, q_l, q_r, q_o, q_m, q_c] {
            assert_eq!(folded.len(), 1);
        }

        // // run sumcheck on f eq_tau with claim = 0, folding challenges r
        // let mut sumcheck = MleCheckProver::new(f.clone(), eq_tau.clone(), F::ZERO, FoldDirection::LowToHigh);
        // let mut claim = sumcheck.claim;
        // let r = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        // for round in 0..s {
        //     let g = sumcheck.execute().unwrap();
        //     claim = check_round_msg_consistency_quadratic(&g, claim, r[round]);
        //     sumcheck.fold(r[round]).unwrap();
        // }
    }

    #[allow(non_snake_case)]
    #[test]
    fn test_speedy_spartan() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_circuit::<F>();

        // z is the multilinear extension of the witness and IO lookup table
        let z = circuit.z.clone();

        let m = circuit.A.len(); // num constraints
        let n = circuit.z.len(); // num witness elms + io

        let s = m.ilog2() as usize;
        let s_prime = n.ilog2() as usize;
        assert_eq!(z.len(), 1 << s_prime);
        
        // Make sure both axes are powers of two
        assert_eq!(m, 1 << s);
        assert_eq!(n, 1 << s_prime);
        
        // z_A, z_B, z_C are mle of Az, Bz, Cz
        let z_A = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + circuit.A[i][j] * z[j])).collect::<Vec<F>>();
        let z_B = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + circuit.B[i][j] * z[j])).collect::<Vec<F>>();
        let z_C = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + circuit.C[i][j] * z[j])).collect::<Vec<F>>();

        // ! TODO fix
        // f(x) =  q_l(x) ◦ z_A(x) + q_r(x) ◦ z_B(x) + q_o(x) ◦ z_C(x) + q_m(x) ◦ z_A(x) ◦ z_B(x) + q_c(x)
        let mut f = vec![];
        for x in 0..(1 << s) {
            let f_x = circuit.q_l[x] * z_A[x] +
                circuit.q_r[x] * z_B[x] +
                circuit.q_o[x] * z_C[x] +
                circuit.q_m[x] * z_A[x] * z_B[x] +
                circuit.q_c[x];
            f.push(f_x);
        }

        // the prover commits to the witness w, say there is no public io, all private
        let mut transcript = ProverTranscript::<F>::new(0u64);
        let encoding_scheme: RandomFoldableCode<F> = 
            RandomFoldableCode::new(s_prime, LOG_INV_RATE, &mut rng);
        let mut fri: FRI<F, MerkleTreeKeccak> = FRI::new(s_prime, LOG_INV_RATE, &encoding_scheme);

        fri.commit(&z, &mut transcript).unwrap(); // TODO actually use FRI...

        // verifier samples tau \in F^s
        let tau = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_tau = tensor_expand(&tau);
        
        // sanity check
        let one_tau = eq_tau.iter().copied().fold(F::ZERO, |a,b| a + b);
        assert_eq!(one_tau, F::ONE);

        // sanity check that f(tau) = 0
        let f_tau = inner_product(&f, &eq_tau);
        assert_eq!(f_tau, F::ZERO);

        // run sumcheck on f eq_tau with claim = 0, folding challenges r
        let mut sumcheck = MleCheckProver::new(f.clone(), eq_tau.clone(), F::ZERO, FoldDirection::LowToHigh);
        let mut claim = sumcheck.claim;
        let r = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        for round in 0..s {
            let g = sumcheck.execute().unwrap();
            claim = check_round_msg_consistency_quadratic(&g, claim, r[round]);
            sumcheck.fold(r[round]).unwrap();
        }

        // final sumcheck check
        let final_msg = sumcheck.finalize().unwrap();
        let final_claim = final_msg[0] * final_msg[1];
        assert_eq!(final_claim, claim, "final product check failed");

        // verifier checks sumcheck claim against oracle query of f(tau) here from fri... (performative for test)
        
        let eq_r = tensor_expand(&r);
        let eq_tau_of_r = inner_product(&eq_tau, &eq_r);
        let f_of_r = inner_product(&f, &eq_r);

        // The final_msg supposedly contains the evaluations of f(r) and eq(tau, r)
        // check that this matches the actual evaluation of f(tau)
        assert_eq!(f_of_r, final_msg[0]);
        assert_eq!(eq_tau_of_r, final_msg[1]);

        // And check the zerocheck assertion that f(tau) * eq(tau, r) = c = 0
        assert_eq!(final_claim, f_of_r * eq_tau_of_r);

        // ! this may change after the sumcheck update since we are not directly 
        // !computing f as a table in mle form upfront for the sumcheck
        // assert_eq!(final_claim, F::ZERO); 



        // ! step 4

        // reconstruct the final sumcheck eval explicitly using the eval of 
        // f, z_A, z_B, z_C, and q_l, q_r, q_o, q_m, q_c at r

        let v_l = inner_product(&circuit.q_l, &eq_r);   // q_l(r)
        let v_r = inner_product(&circuit.q_r, &eq_r);   // q_r(r)
        let v_o = inner_product(&circuit.q_o, &eq_r);   // q_o(r)
        let v_m = inner_product(&circuit.q_m, &eq_r);   // q_m(r)
        let v_c = inner_product(&circuit.q_c, &eq_r);   // q_c(r)

        let vA = inner_product(&z_A, &eq_r);            // \tilde z_A(r)
        let vB = inner_product(&z_B, &eq_r);            // \tilde z_B(r)
        let vC = inner_product(&z_C, &eq_r);            // \tilde z_C(r)

        let e = eq_tau_of_r;

        // sanity check, inner product eq matchs explicit construction
        assert_eq!(e, (0..s).fold(F::ONE, |acc, i| acc * ((F::ONE - r[i])*(F::ONE - tau[i]) + r[i] * tau[i])));

        // !   5) Verifier’s consistency check:
        // !   c == e * (v_l * vA + v_r * vB + v_o * vC + v_m * vA * vB + v_c)
        // !
        // ! NOTE this will fail if you use the standard mlecheck prover from the mlecheck 
        // ! modulue because it is setup for a sumcheck on 2 multilinears, however, in the
        // ! plonkish constraint context that speedy spartain uses, the polynomial the sumcheck
        // ! is run on.
        // ! 
        // ! In order for this to work, we need to set up a sumcheck to independently fold all
        // ! polynomials in the plonkish circuit context independently. Then construct the round
        // ! message for each according to each of the partially folded mles.
        // !
        // ! This is because, generally, the evaluation of an mle resulting from the pointwise 
        // ! multiplication of multiple mles is not the same as the product of the evaluations of 
        // ! each mle independently.
        let rhs = e * (v_l * vA + v_r * vB + v_o * vC + v_m * vA * vB + v_c);
        // assert_eq!(final_claim, rhs, "Step-5 consistency check failed");
    }
}