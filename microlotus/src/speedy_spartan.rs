#[cfg(test)]
mod tests {
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        circuit::example_circuit,
        utils::{tensor_expand, inner_product, fold_mle_low_to_high},
    };

    type F= FermatTower<FermatPrimeField>;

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

    // Lagrange basis on points 0,1,2,3
    // L0(r) = (r-1)(r-2)(r-3) / ((0-1)(0-2)(0-3)) = (r-1)(r-2)(r-3) / (-6)
    // L1(r) =  r(r-2)(r-3)   / ((1-0)(1-2)(1-3)) =  r(r-2)(r-3)   / ( 2)
    // L2(r) =  r(r-1)(r-3)   / ((2-0)(2-1)(2-3)) =  r(r-1)(r-3)   / (-2)
    // L3(r) =  r(r-1)(r-2)   / ((3-0)(3-1)(3-2)) =  r(r-1)(r-2)   / ( 6)
    #[inline(always)]
    pub fn lagrange_cubic<F: Field>(r: F) -> (F, F, F, F) {
        let (one, two, three) = (F::ONE, F::ONE + F::ONE, F::ONE + F::ONE + F::ONE);     
        let six  = three + three;

        let l0 = (r - one) * (r - two) * (r - three) * (-six.invert());
        let l1 = r * (r - two) * (r - three) * two.invert(); 
        let l2 = r * (r - one) * (r - three) * (-two.invert());
        let l3 = r * (r - one) * (r - two) * six.invert();

        (l0, l1, l2, l3)
    }

    // Sum-check round message consistency for a degree ≤ 3 sumcheck product
    // The first two coefficients are the even/odd evaluations at the first var
    // The last two are extrapolated evals off the cube at 2,3
    #[inline(always)]
    pub fn check_round_msg_consistency_cubic<F: Field>(g: &[F], claim: F, challenge: F) -> F {
        assert_eq!(g.len(), 4);

        assert_eq!(g[0] + g[1], claim, "sumcheck round msg inconsistent");

        // Interpolate g(r) from lagrange coefficients
        let (l0, l1, l2, l3) = lagrange_cubic::<F>(challenge);
        g[0] * l0 + g[1] * l1 + g[2] * l2 + g[3] * l3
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
        let mut z_A = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + circuit.A[i][j] * z[j])).collect::<Vec<F>>();
        let mut z_B = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + circuit.B[i][j] * z[j])).collect::<Vec<F>>();
        let mut z_C = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + circuit.C[i][j] * z[j])).collect::<Vec<F>>();
        
        // The polynomial f(x) =  q_l(x) * z_A(x) + q_r(x) * z_B(x) + q_o(x) * z_C(x) + q_m(x) * z_A(x) * z_B(x) + q_c(x)
        // is degree <= 3 in each variable due to the multiplication gate, which multiplies 3 multilinears q_m * z_A * z_B
        // This means to uniquely define the sumcheck round message, the prover needs to send at least 4 coefficients 
        // to the verifier.
        let mut initial_claim = F::ZERO;
        for x in 0..(1 << s) {
            let f_x = circuit.q_l[x] * z_A[x] +
                circuit.q_r[x] * z_B[x] +
                circuit.q_o[x] * z_C[x] +
                circuit.q_m[x] * z_A[x] * z_B[x] +
                circuit.q_c[x];
            initial_claim += f_x;
        }

        // The plonkish circuit is valid, so the initial claim should be 0
        assert_eq!(initial_claim, F::ZERO);

        let mut q_l = circuit.q_l.clone();
        let mut q_r = circuit.q_r.clone();
        let mut q_o = circuit.q_o.clone();
        let mut q_m = circuit.q_m.clone();
        let mut q_c = circuit.q_c.clone();

        // verifier samples zerocheck challenge tau \in F^s
        let tau = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let mut eq_tau = tensor_expand(&tau);        

        // folding challenges
        let r = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_r = tensor_expand(&r);

        // compute the true evaluations of each mle comprising f
        let z_A_at_r = inner_product(&z_A, &eq_r);
        let z_B_at_r = inner_product(&z_B, &eq_r);
        let z_C_at_r = inner_product(&z_C, &eq_r);
        let q_l_at_r = inner_product(&q_l, &eq_r);
        let q_r_at_r = inner_product(&q_r, &eq_r);
        let q_o_at_r = inner_product(&q_o, &eq_r);
        let q_m_at_r = inner_product(&q_m, &eq_r);
        let q_c_at_r = inner_product(&q_c, &eq_r);
        
        // sanity check
        assert_eq!(F::ONE, eq_tau.iter().copied().fold(F::ZERO, |a,b| a + b));
        assert_eq!(F::ONE, eq_r.iter().copied().fold(F::ZERO, |a,b| a + b));

        // compute z_A(r), z_B(r), z_C(r), q_l(r), q_r(r), q_o(r), q_m(r), q_c(r)
        let mut claim = initial_claim;
        for i in 0..s {
            // compute the round message
            let g = round_message(&z_A, &z_B, &z_C, &q_l, &q_r, &q_o, &q_m, &q_c);
            claim = check_round_msg_consistency_cubic(&g, claim, r[i]);

            // fold each mle
            fold_mle_low_to_high(&mut z_A, r[i]);
            fold_mle_low_to_high(&mut z_B, r[i]);
            fold_mle_low_to_high(&mut z_C, r[i]);
            fold_mle_low_to_high(&mut q_l, r[i]);
            fold_mle_low_to_high(&mut q_r, r[i]);
            fold_mle_low_to_high(&mut q_o, r[i]);
            fold_mle_low_to_high(&mut q_m, r[i]);
            fold_mle_low_to_high(&mut q_c, r[i]);
            fold_mle_low_to_high(&mut eq_tau, r[i]);
        }
        for folded in [&eq_tau, &z_A, &z_B, &z_C, &q_l, &q_r, &q_o, &q_m, &q_c] {
            assert_eq!(folded.len(), 1);
        }

        // this combination is made of the direct evaluations of each mle at r
        let f_at_r_true = q_l_at_r * z_A_at_r + q_r_at_r * z_B_at_r + q_o_at_r * z_C_at_r + q_m_at_r * z_A_at_r * z_B_at_r + q_c_at_r;

        // this combination is the same combination of the purported evaluations of each mle at r 
        // of which the sumcheck prover spits out at the end of the protocol
        // 
        // In speedy spartan chapter 9, this is the c value the prover sends 
        let final_sumcheck_claim = q_l[0] * z_A[0] + q_r[0] * z_B[0] + q_o[0] * z_C[0] + q_m[0] * z_A[0] * z_B[0] + q_c[0];

        // check that the true evaluation of f at r matches the purported evaluation
        assert_eq!(
            f_at_r_true, 
            final_sumcheck_claim
        );

        // Also check the zerocheck claim f(tau) * eq(tau, r) = final_sumcheck_claim * eq(tau, r)
        // The speedy spartan verifier rejects the proof if this equality does not hold
        assert_eq!(f_at_r_true * eq_tau[0], final_sumcheck_claim * eq_tau[0]);
    }
}