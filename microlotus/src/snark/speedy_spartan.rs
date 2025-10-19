use crate::{
    field::{Field, extension_field::ExtensionField},
    sumcheck::sumcheck::{check_round_msg_consistency_quadratic, check_round_msg_consistency_quartic},
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::{Error, tensor_expand, fold_mle_low_to_high, inner_product}},
    iopp::{merkle_tree::{MerkleTree, KeccakDigest}, random_foldable_code::RandomFoldableCode},
    snark::{shout::{round_message_k_variables, round_message_j_variables}, preprocessor::PreprocessedCircuit},
    pcs::pcs::PCSProver,
    profile,
};

/// SpeedySpartan SNARK prover trait
#[allow(non_snake_case)]
pub trait SpeedySpartanProver<'a, F, K, MT, PCS> 
where 
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    fn commit(
        witness: Vec<K>,
        inv_log_rate: usize,
        random_foldable_code: &'a RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
        num_fri_queries: usize,
    ) -> Self; 

    fn prove_opening( 
        eval_claim: K,
        mle: Vec<K>, 
        eval_point: &Vec<K>,
        pcs_prover: PCS,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error>;

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_opening(
        eval_point: &Vec<K>,
        log_n: usize,
        num_fri_queries: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut VerifierTranscript<K>,
        commitment: KeccakDigest
    ) -> Result<K, Error>;

    /// The polynomial f(x) =  q_l(x) * z_A(x) + q_r(x) * z_B(x) + q_o(x) * z_C(x) + q_m(x) * z_A(x) * z_B(x) + q_c(x)
    /// is degree <= 3 in each variable due to the multiplication gate, which multiplies 3 multilinears q_m * z_A * z_B
    /// This means to uniquely define the sumcheck round message, the prover needs to send at least 4 coefficients 
    /// to the verifier. However, since this is a zerocheck, the entire product is multiplied by eq_tau(x), resulting
    /// in the overall degree being quartic, requiring 5 coefficients.
    /// 
    /// The univariate round message g, cannot be the pointwise product of mle coefficients, because the combination
    /// is only linear in terms of each multiplicative term. To avoid cross product shenanigans, we need to multiply
    /// intenral to the round message computation at each pair, then create the linear combination of terms.
    ///
    /// The round message polynomial is returned as a vector univariate lagrange coefficients
    /// 
    /// currently set up for low to high folding
    #[allow(non_snake_case)]
    fn zerocheck_round_message_plonkish(
        z_A: &[K], z_B: &[K], z_C: &[K], 
        q_l: &[K], q_r: &[K], q_o: &[K], q_m: &[K], q_c: &[K],
        eq_tau: &[K]
    ) -> Vec<K> {
        profile!("SpeedySpartan::zerocheck_round_message");

        let n_half = z_A.len() >> 1;

        let (mut g0, mut g1, mut g2, mut g3, mut g4) = (K::ZERO, K::ZERO, K::ZERO, K::ZERO, K::ZERO);
        let (two, three, four) = (K::ONE + K::ONE, K::ONE + K::ONE + K::ONE, K::ONE + K::ONE + K::ONE + K::ONE);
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
            let (eq_tau_lo, eq_tau_hi) = (eq_tau[lo_idx], eq_tau[hi_idx]);

            // Form the multiplicative terms of f independently, then combine linearly
            // f(x) =  q_l(x) * z_A(x) + q_r(x) * z_B(x) + q_o(x) * z_C(x) + q_m(x) * z_A(x) * z_B(x) + q_c(x)
            //
            // computing evaluations at 0,1 is straightforward because the mles are in a fixed canonical basis
            // to compute the evaluations at 2,3, which are off the cube, we must interpolate each mle at the 
            // challenge value, then combine the product of each to form the full evaluation

            // g_left(x) = \sum_{x \in \{0, 1\}} q_l(z, x) * z_A(z, x)            
            let g_left_at_0 = q_l_lo * z_A_lo;
            let g_left_at_1 = q_l_hi * z_A_hi;
            let g_left_at_2 = (q_l_lo + two * (q_l_hi - q_l_lo)) * (z_A_lo + two * (z_A_hi - z_A_lo)); // degree <= 2 
            let g_left_at_3 = (q_l_lo + three * (q_l_hi - q_l_lo)) * (z_A_lo + three * (z_A_hi - z_A_lo));
            let g_left_at_4 = (q_l_lo + four * (q_l_hi - q_l_lo)) * (z_A_lo + four * (z_A_hi - z_A_lo));

            // g_right(x) = \sum_{x \in \{0, 1\}} q_r(z, x) * z_B(z, x)
            let g_right_at_0 = q_r_lo * z_B_lo;
            let g_right_at_1 = q_r_hi * z_B_hi;
            let g_right_at_2 = (q_r_lo + two * (q_r_hi - q_r_lo)) * (z_B_lo + two * (z_B_hi - z_B_lo)); // degree <= 2 
            let g_right_at_3 = (q_r_lo + three * (q_r_hi - q_r_lo)) * (z_B_lo + three * (z_B_hi - z_B_lo));
            let g_right_at_4 = (q_r_lo + four * (q_r_hi - q_r_lo)) * (z_B_lo + four * (z_B_hi - z_B_lo));

            // g_out(x) = \sum_{x \in \{0, 1\}} q_o(z, x) * z_C(z, x)
            let g_out_at_0 = q_o_lo * z_C_lo;
            let g_out_at_1 = q_o_hi * z_C_hi;
            let g_out_at_2 = (q_o_lo + two * (q_o_hi - q_o_lo)) * (z_C_lo + two * (z_C_hi - z_C_lo)); // degree <= 2 
            let g_out_at_3 = (q_o_lo + three * (q_o_hi - q_o_lo)) * (z_C_lo + three * (z_C_hi - z_C_lo));
            let g_out_at_4 = (q_o_lo + four * (q_o_hi - q_o_lo)) * (z_C_lo + four * (z_C_hi - z_C_lo));

            // g_mult(x) = \sum_{x \in \{0, 1\}} q_m(z, x) * z_A(z, x) * z_B(z, x)
            let g_mult_at_0 = q_m_lo * z_A_lo * z_B_lo;
            let g_mult_at_1 = q_m_hi * z_A_hi * z_B_hi;
            let g_mult_at_2 = (q_m_lo + two * (q_m_hi - q_m_lo)) * (z_A_lo + two * (z_A_hi - z_A_lo)) * (z_B_lo + two * (z_B_hi - z_B_lo)); // degree <= 3
            let g_mult_at_3 = (q_m_lo + three * (q_m_hi - q_m_lo)) * (z_A_lo + three * (z_A_hi - z_A_lo)) * (z_B_lo + three * (z_B_hi - z_B_lo));
            let g_mult_at_4 = (q_m_lo + four * (q_m_hi - q_m_lo)) * (z_A_lo + four * (z_A_hi - z_A_lo)) * (z_B_lo + four * (z_B_hi - z_B_lo));

            // g_const(x) = \sum_{x \in \{0, 1\}} q_c(z, x)
            let g_const_at_0 = q_c_lo; 
            let g_const_at_1 = q_c_hi;
            let g_const_at_2 = q_c_lo + two * (q_c_hi - q_c_lo); // degree <= 1
            let g_const_at_3 = q_c_lo + three * (q_c_hi - q_c_lo); 
            let g_const_at_4 = q_c_lo + four * (q_c_hi - q_c_lo);

            // g_eq_tau(x) = \sum_{x \in \{0, 1\}} eq_tau(z, x)
            let g_eq_tau_at_0 = eq_tau_lo;
            let g_eq_tau_at_1 = eq_tau_hi;
            let g_eq_tau_at_2 = eq_tau_lo + two * (eq_tau_hi - eq_tau_lo); // degree <= 1
            let g_eq_tau_at_3 = eq_tau_lo + three * (eq_tau_hi - eq_tau_lo);
            let g_eq_tau_at_4 = eq_tau_lo + four * (eq_tau_hi - eq_tau_lo);

            // The overall g(x) is the linear combination g_left(x) + g_right(x) + g_out(x) + g_mult(x) + g_const(x)
            // once we have constructed the mutliplicative terms, then we can combine them linearly
            g0 += g_eq_tau_at_0 * (g_left_at_0 + g_right_at_0 + g_out_at_0 + g_mult_at_0 + g_const_at_0);
            g1 += g_eq_tau_at_1 * (g_left_at_1 + g_right_at_1 + g_out_at_1 + g_mult_at_1 + g_const_at_1);
            g2 += g_eq_tau_at_2 * (g_left_at_2 + g_right_at_2 + g_out_at_2 + g_mult_at_2 + g_const_at_2);
            g3 += g_eq_tau_at_3 * (g_left_at_3 + g_right_at_3 + g_out_at_3 + g_mult_at_3 + g_const_at_3);
            g4 += g_eq_tau_at_4 * (g_left_at_4 + g_right_at_4 + g_out_at_4 + g_mult_at_4 + g_const_at_4);
        }

        vec![g0, g1, g2, g3, g4]
    }

    // // round msg for f(x) = eq_tau(x) * ( (1 - ~q_m(x)) * (~z_A(x) + ~z_B(x) - ~z_C(x)) + ~q_m(x) * ( ~z_A(x) * ~z_B(x) - ~z_C(x)) )
    // // 
    // // the multiplication gate term makes this a quartic polynomial, requiring 5 coefficients.
    // #[allow(non_snake_case)]
    // fn zerocheck_round_message_arithmetic(z_A: &[K], z_B: &[K], z_C: &[K], q_m: &[K], eq_tau: &[K]) -> Vec<K> {
    //     profile!("SpeedySpartan::zerocheck_round_message");

    //     let n_half = z_A.len() >> 1;

    //     let (mut g0, mut g1, mut g2, mut g3, mut g4) = (K::ZERO, K::ZERO, K::ZERO, K::ZERO, K::ZERO);
    //     let (two, three, four) = (K::ONE + K::ONE, K::ONE + K::ONE + K::ONE, K::ONE + K::ONE + K::ONE + K::ONE);
    //     for i in 0..n_half {
    //         let (lo_idx, hi_idx) = (2*i, 2*i + 1);

    //         // get lagrange coefficientss of each mle at hypercube vertices 2i and 2i+1 (hi/lo pairs)
    //         let (z_A_lo, z_A_hi) = (z_A[lo_idx], z_A[hi_idx]);
    //         let (z_B_lo, z_B_hi) = (z_B[lo_idx], z_B[hi_idx]);
    //         let (z_C_lo, z_C_hi) = (z_C[lo_idx], z_C[hi_idx]);
    //         let (q_m_lo, q_m_hi) = (q_m[lo_idx], q_m[hi_idx]);
    //         let (eq_tau_lo, eq_tau_hi) = (eq_tau[lo_idx], eq_tau[hi_idx]);

    //         // Form the multiplicative terms of f independently, then combine linearly
    //         // f(x) =  q_l(x) * z_A(x) + q_r(x) * z_B(x) + q_o(x) * z_C(x) + q_m(x) * z_A(x) * z_B(x) + q_c(x)
    //         //
    //         // computing evaluations at 0,1 is straightforward because the mles are in a fixed canonical basis
    //         // to compute the evaluations at 2,3, which are off the cube, we must interpolate each mle at the 
    //         // challenge value, then combine the product of each to form the full evaluation

    //         // g_left(x) = \sum_{x \in \{0, 1\}} q_l(z, x) * z_A(z, x)            
    //         // let g_left_at_0 = q_l_lo * z_A_lo;
    //         // let g_left_at_1 = q_l_hi * z_A_hi;
    //         // let g_left_at_2 = (q_l_lo + two * (q_l_hi - q_l_lo)) * (z_A_lo + two * (z_A_hi - z_A_lo)); // degree <= 2 
    //         // let g_left_at_3 = (q_l_lo + three * (q_l_hi - q_l_lo)) * (z_A_lo + three * (z_A_hi - z_A_lo));
    //         // let g_left_at_4 = (q_l_lo + four * (q_l_hi - q_l_lo)) * (z_A_lo + four * (z_A_hi - z_A_lo));

    //         // // g_right(x) = \sum_{x \in \{0, 1\}} q_r(z, x) * z_B(z, x)
    //         // let g_right_at_0 = q_r_lo * z_B_lo;
    //         // let g_right_at_1 = q_r_hi * z_B_hi;
    //         // let g_right_at_2 = (q_r_lo + two * (q_r_hi - q_r_lo)) * (z_B_lo + two * (z_B_hi - z_B_lo)); // degree <= 2 
    //         // let g_right_at_3 = (q_r_lo + three * (q_r_hi - q_r_lo)) * (z_B_lo + three * (z_B_hi - z_B_lo));
    //         // let g_right_at_4 = (q_r_lo + four * (q_r_hi - q_r_lo)) * (z_B_lo + four * (z_B_hi - z_B_lo));

    //         // // g_out(x) = \sum_{x \in \{0, 1\}} q_o(z, x) * z_C(z, x)
    //         // let g_out_at_0 = q_o_lo * z_C_lo;
    //         // let g_out_at_1 = q_o_hi * z_C_hi;
    //         // let g_out_at_2 = (q_o_lo + two * (q_o_hi - q_o_lo)) * (z_C_lo + two * (z_C_hi - z_C_lo)); // degree <= 2 
    //         // let g_out_at_3 = (q_o_lo + three * (q_o_hi - q_o_lo)) * (z_C_lo + three * (z_C_hi - z_C_lo));
    //         // let g_out_at_4 = (q_o_lo + four * (q_o_hi - q_o_lo)) * (z_C_lo + four * (z_C_hi - z_C_lo));

    //         // // g_mult(x) = \sum_{x \in \{0, 1\}} q_m(z, x) * z_A(z, x) * z_B(z, x)
    //         // let g_mult_at_0 = q_m_lo * z_A_lo * z_B_lo;
    //         // let g_mult_at_1 = q_m_hi * z_A_hi * z_B_hi;
    //         // let g_mult_at_2 = (q_m_lo + two * (q_m_hi - q_m_lo)) * (z_A_lo + two * (z_A_hi - z_A_lo)) * (z_B_lo + two * (z_B_hi - z_B_lo)); // degree <= 3
    //         // let g_mult_at_3 = (q_m_lo + three * (q_m_hi - q_m_lo)) * (z_A_lo + three * (z_A_hi - z_A_lo)) * (z_B_lo + three * (z_B_hi - z_B_lo));
    //         // let g_mult_at_4 = (q_m_lo + four * (q_m_hi - q_m_lo)) * (z_A_lo + four * (z_A_hi - z_A_lo)) * (z_B_lo + four * (z_B_hi - z_B_lo));

    //         // // g_const(x) = \sum_{x \in \{0, 1\}} q_c(z, x)
    //         // let g_const_at_0 = q_c_lo; 
    //         // let g_const_at_1 = q_c_hi;
    //         // let g_const_at_2 = q_c_lo + two * (q_c_hi - q_c_lo); // degree <= 1
    //         // let g_const_at_3 = q_c_lo + three * (q_c_hi - q_c_lo); 
    //         // let g_const_at_4 = q_c_lo + four * (q_c_hi - q_c_lo);

    //         // // g_eq_tau(x) = \sum_{x \in \{0, 1\}} eq_tau(z, x)
    //         // let g_eq_tau_at_0 = eq_tau_lo;
    //         // let g_eq_tau_at_1 = eq_tau_hi;
    //         // let g_eq_tau_at_2 = eq_tau_lo + two * (eq_tau_hi - eq_tau_lo); // degree <= 1
    //         // let g_eq_tau_at_3 = eq_tau_lo + three * (eq_tau_hi - eq_tau_lo);
    //         // let g_eq_tau_at_4 = eq_tau_lo + four * (eq_tau_hi - eq_tau_lo);

    //         // // The overall g(x) is the linear combination g_left(x) + g_right(x) + g_out(x) + g_mult(x) + g_const(x)
    //         // // once we have constructed the mutliplicative terms, then we can combine them linearly
    //         // g0 += g_eq_tau_at_0 * (g_left_at_0 + g_right_at_0 + g_out_at_0 + g_mult_at_0 + g_const_at_0);
    //         // g1 += g_eq_tau_at_1 * (g_left_at_1 + g_right_at_1 + g_out_at_1 + g_mult_at_1 + g_const_at_1);
    //         // g2 += g_eq_tau_at_2 * (g_left_at_2 + g_right_at_2 + g_out_at_2 + g_mult_at_2 + g_const_at_2);
    //         // g3 += g_eq_tau_at_3 * (g_left_at_3 + g_right_at_3 + g_out_at_3 + g_mult_at_3 + g_const_at_3);
    //         // g4 += g_eq_tau_at_4 * (g_left_at_4 + g_right_at_4 + g_out_at_4 + g_mult_at_4 + g_const_at_4);
    //     }

    //     vec![g0, g1, g2, g3, g4]
    // }

    fn zerocheck_round_message_arithmetic(
        z_A: &[K], z_B: &[K], z_C: &[K],
        q_m: &[K], eq_tau: &[K],
    ) -> Vec<K> {
        let n_half = z_A.len() >> 1;
        let (mut g0, mut g1, mut g2, mut g3, mut g4) = (K::ZERO, K::ZERO, K::ZERO, K::ZERO, K::ZERO);
    
        let t0 = K::ZERO;
        let t1 = K::ONE;
        let t2 = t1 + t1;
        let t3 = t2 + t1;
        let t4 = t3 + t1;
    
        #[inline] fn lerp<F: Field>(lo: F, hi: F, t: F) -> F { lo + t * (hi - lo) }
    
        for i in 0..n_half {
            let lo = 2*i; let hi = lo+1;
    
            let (a_lo, a_hi) = (z_A[lo],   z_A[hi]);
            let (b_lo, b_hi) = (z_B[lo],   z_B[hi]);
            let (c_lo, c_hi) = (z_C[lo],   z_C[hi]);
            let (m_lo, m_hi) = (q_m[lo],   q_m[hi]);
            let (e_lo, e_hi) = (eq_tau[lo],eq_tau[hi]);
    
            for (t, acc) in [(t0,&mut g0),(t1,&mut g1),(t2,&mut g2),(t3,&mut g3),(t4,&mut g4)] {
                let a = lerp(a_lo, a_hi, t);
                let b = lerp(b_lo, b_hi, t);
                let c = lerp(c_lo, c_hi, t);
                let m = lerp(m_lo, m_hi, t);
                let e = lerp(e_lo, e_hi, t);
    
                let s_add = (K::ONE - m) * (a + b - c);      // deg ≤ 2
                let s_mul = m * (a * b - c);                 // deg ≤ 3
                *acc += e * (s_add + s_mul);                 // deg ≤ 4
            }
        }
        vec![g0,g1,g2,g3,g4] // length 5
    }
    

    #[allow(non_snake_case)]
    fn prove_non_interactive(
        preprocessed_circuit: PreprocessedCircuit<'a, F, K, MT, PCS>,
        witness: &Vec<K>,
        pcs_witness: PCS,
    ) -> Result<VerifierTranscript<K>, Error> {
        profile!("SpeedySpartanProver::prove_non_interactive");

        let mut transcript = preprocessed_circuit.transcript;

        let (A, B, C) = (preprocessed_circuit.A, preprocessed_circuit.B, preprocessed_circuit.C);
        let pcs_A = preprocessed_circuit.pcs_addr_A;
        let pcs_B = preprocessed_circuit.pcs_addr_B;
        let pcs_C = preprocessed_circuit.pcs_addr_C;

        let (m, n) = (A.len(), A[0].len()); // num constraints, num witness elms + io
        let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);

        // verifier samples tau challenge for circuit satisfiability zerocheck
        let tau = transcript.sample_field_vector(s);

        // zA, zB, zC are virtual mles representing the matrix vector products Az, Bz, Cz
        let mut zA_fold = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + A[i][j] * witness[j])).collect::<Vec<K>>();
        let mut zB_fold = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + B[i][j] * witness[j])).collect::<Vec<K>>();
        let mut zC_fold = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + C[i][j] * witness[j])).collect::<Vec<K>>();

        let mut eq_tau_fold = tensor_expand(&tau);
        let (mut q_l_fold, mut q_r_fold, mut q_o_fold, mut q_m_fold, mut q_c_fold) = (
            preprocessed_circuit.q_l, 
            preprocessed_circuit.q_r, 
            preprocessed_circuit.q_o, 
            preprocessed_circuit.q_m, 
            preprocessed_circuit.q_c
        );

        // Invoking the zerocheck protocol on f(x) eq_tau(x) = c demonstrates that the circuit is valid at every gate. 
        let mut r = Vec::with_capacity(s);
        let mut claim = K::ZERO;
        for i in 0..s {
            // compute the round message and write to transcript
            let g = Self::zerocheck_round_message_plonkish(
                &zA_fold, &zB_fold, &zC_fold, &q_l_fold, &q_r_fold, &q_o_fold, &q_m_fold, &q_c_fold, &eq_tau_fold);
            transcript.write_field_vec(&g);
            
            // sample challenge
            r.push(transcript.sample_field_vector(1)[0]);

            // check round message consistency and set the expected claim for the next round
            claim = check_round_msg_consistency_quartic(&g, claim, r[i]);

            // fold each mle
            fold_mle_low_to_high(&mut zA_fold, r[i]);
            fold_mle_low_to_high(&mut zB_fold, r[i]);
            fold_mle_low_to_high(&mut zC_fold, r[i]);
            fold_mle_low_to_high(&mut q_l_fold, r[i]);
            fold_mle_low_to_high(&mut q_r_fold, r[i]);
            fold_mle_low_to_high(&mut q_o_fold, r[i]);
            fold_mle_low_to_high(&mut q_m_fold, r[i]);
            fold_mle_low_to_high(&mut q_c_fold, r[i]);
            fold_mle_low_to_high(&mut eq_tau_fold, r[i]);
        }

        // write vA, vB, vC to transcript
        transcript.write_field_elm(zA_fold[0]); // vA <- ~zA(r)
        transcript.write_field_elm(zB_fold[0]); // vB <- ~zB(r)
        transcript.write_field_elm(zC_fold[0]); // vC <- ~zC(r)

        let (addr_A, addr_B, addr_C) = (
            preprocessed_circuit.addr_A, preprocessed_circuit.addr_B, preprocessed_circuit.addr_C);

        // Next, engage in SHOUT protocol for read checking
        let mut lookup_table_fold = witness.clone();
        let mut addr_A_fold = addr_A.clone();
        let mut addr_B_fold = addr_B.clone();
        let mut addr_C_fold = addr_C.clone();
        let mut eq_r_fold = tensor_expand(&r);

        let mut r_address = Vec::with_capacity(s_prime);
        let mut r_cycle = Vec::with_capacity(s_prime);

        // first log(K) rounds
        let (mut claim_A, mut claim_B, mut claim_C) = (zA_fold[0], zB_fold[0], zC_fold[0]);
        for i in 0..s_prime {
            // write round msgs to transcript
            let g_A = round_message_k_variables(&eq_r_fold, &addr_A_fold, &lookup_table_fold);
            let g_B = round_message_k_variables(&eq_r_fold, &addr_B_fold, &lookup_table_fold);
            let g_C = round_message_k_variables(&eq_r_fold, &addr_C_fold, &lookup_table_fold);
            transcript.write_field_vec(&g_A);
            transcript.write_field_vec(&g_B);
            transcript.write_field_vec(&g_C);

            // sample challenge
            r_address.push(transcript.sample_field_vector(1)[0]);

            // check round msg consistency
            claim_A = check_round_msg_consistency_quadratic(&g_A, claim_A, r_address[i]);
            claim_B = check_round_msg_consistency_quadratic(&g_B, claim_B, r_address[i]);
            claim_C = check_round_msg_consistency_quadratic(&g_C, claim_C, r_address[i]);

            fold_mle_low_to_high(&mut lookup_table_fold, r_address[i]);
            fold_mle_low_to_high(&mut addr_A_fold, r_address[i]);
            fold_mle_low_to_high(&mut addr_B_fold, r_address[i]);
            fold_mle_low_to_high(&mut addr_C_fold, r_address[i]);
        }
        for i in 0..s {
            // write round msgs to transcript
            let g_A = round_message_j_variables(&eq_r_fold, &addr_A_fold, &lookup_table_fold);
            let g_B = round_message_j_variables(&eq_r_fold, &addr_B_fold, &lookup_table_fold);
            let g_C = round_message_j_variables(&eq_r_fold, &addr_C_fold, &lookup_table_fold);
            transcript.write_field_vec(&g_A);
            transcript.write_field_vec(&g_B);
            transcript.write_field_vec(&g_C);

            // sample challenge
            r_cycle.push(transcript.sample_field_vector(1)[0]);

            // check round msg consistency
            claim_A = check_round_msg_consistency_quadratic(&g_A, claim_A, r_cycle[i]);
            claim_B = check_round_msg_consistency_quadratic(&g_B, claim_B, r_cycle[i]);
            claim_C = check_round_msg_consistency_quadratic(&g_C, claim_C, r_cycle[i]);

            fold_mle_low_to_high(&mut eq_r_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut addr_A_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut addr_B_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut addr_C_fold, r_cycle[i]);
        }

        // concatenate r_address and r_cycle
        let mut r_addres_cycle = r_address.clone();
        r_addres_cycle.extend(r_cycle);

        // pcs proofs of openings
        Self::prove_opening(lookup_table_fold[0], witness.clone(), &r_address, pcs_witness, &mut transcript)?;
        Self::prove_opening(addr_A_fold[0], addr_A, &r_addres_cycle, pcs_A, &mut transcript)?;
        Self::prove_opening(addr_B_fold[0], addr_B, &r_addres_cycle, pcs_B, &mut transcript)?;
        Self::prove_opening(addr_C_fold[0], addr_C, &r_addres_cycle, pcs_C, &mut transcript)?;

        Ok(transcript.to_verifier())
    }
    
    #[allow(non_snake_case)]
    fn verify_non_interactive(
        preprocessed_circuit: PreprocessedCircuit<'a, F, K, MT, PCS>,
        transcript: &mut VerifierTranscript<K>,
        num_fri_queries: usize,
        encoding_scheme_witness: &RandomFoldableCode<K>,
        encoding_scheme_address: &RandomFoldableCode<K>,
    ) -> Result<(), Error> {
        profile!("speedy_spartan::verify_non_interactive");
    
        let (m, n) = (preprocessed_circuit.A.len(), preprocessed_circuit.A[0].len());  // num constraints, num witness elms + io
        let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);
    
        // read the commitments made during the preprocessing phase
        let addr_A_commitment = PCS::read_commitment(transcript)?;
        let addr_B_commitment = PCS::read_commitment(transcript)?;
        let addr_C_commitment = PCS::read_commitment(transcript)?;

        // read the witness committed to by the prover
        let witness_commitment = PCS::read_commitment(transcript)?;
    
        // read sampled tau from transcript
        let tau = transcript.sample_field_vector(s);
        let eq_tau = tensor_expand(&tau);
    
        // retrieve round msgs and challenges from transcript for initial sumcheck
        let mut r = Vec::with_capacity(s);
    
        // verify the zerocheck proof from the transcript
        let mut c = K::ZERO;
        for i in 0..s {
            let round_msg = transcript.read_field_vec();
            r.push(transcript.sample_field_vector(1)[0]);
            c = check_round_msg_consistency_quartic(&round_msg, c, r[i]);
        }
    
        // read vA, vB, vC from transcript
        let vA = transcript.read_field_elm();
        let vB = transcript.read_field_elm();
        let vC = transcript.read_field_elm();
    
        // query the q wiring polynomials and eq_tau at r
        let eq_r = tensor_expand(&r);
        let vl = inner_product(&eq_r, &preprocessed_circuit.q_l);
        let vr = inner_product(&eq_r, &preprocessed_circuit.q_r);
        let vo = inner_product(&eq_r, &preprocessed_circuit.q_o);
        let vm = inner_product(&eq_r, &preprocessed_circuit.q_m);
        let vc = inner_product(&eq_r, &preprocessed_circuit.q_c);
        let e = inner_product(&eq_r, &eq_tau);
    
        // verify the zerocheck claim is consistent with the circuit wiring
        assert_eq!(c, e * (vl * vA + vr * vB + vo * vC + vm * vA * vB + vc));
    
        // read the round msgs and challenges from the shout proof
        let mut round_msgs_A_k = Vec::with_capacity(s_prime);
        let mut round_msgs_B_k = Vec::with_capacity(s_prime);
        let mut round_msgs_C_k = Vec::with_capacity(s_prime);
        let mut round_msgs_A_j = Vec::with_capacity(s);
        let mut round_msgs_B_j = Vec::with_capacity(s);
        let mut round_msgs_C_j = Vec::with_capacity(s);
        let mut r_address = Vec::with_capacity(s_prime);
        let mut r_cycle = Vec::with_capacity(s_prime);
    
        // inital log(K) rounds
        for _ in 0..s_prime {
            round_msgs_A_k.push(transcript.read_field_vec());
            round_msgs_B_k.push(transcript.read_field_vec());
            round_msgs_C_k.push(transcript.read_field_vec());
            r_address.push(transcript.sample_field_vector(1)[0]);
        }
        // next log(T) rounds
        for _ in 0..s {
            round_msgs_A_j.push(transcript.read_field_vec());
            round_msgs_B_j.push(transcript.read_field_vec());
            round_msgs_C_j.push(transcript.read_field_vec());
            r_cycle.push(transcript.sample_field_vector(1)[0]);
        }
        
        // Next verify the SHOUT proof 
        let (mut claim_A, mut claim_B, mut claim_C) = (vA, vB, vC);
        for i in 0..s_prime { // inital log(K) rounds
            claim_A = check_round_msg_consistency_quadratic(&round_msgs_A_k[i], claim_A, r_address[i]);
            claim_B = check_round_msg_consistency_quadratic(&round_msgs_B_k[i], claim_B, r_address[i]);
            claim_C = check_round_msg_consistency_quadratic(&round_msgs_C_k[i], claim_C, r_address[i]);
        }
        for i in 0..s { // next log(T) rounds
            claim_A = check_round_msg_consistency_quadratic(&round_msgs_A_j[i], claim_A, r_cycle[i]);
            claim_B = check_round_msg_consistency_quadratic(&round_msgs_B_j[i], claim_B, r_cycle[i]);
            claim_C = check_round_msg_consistency_quadratic(&round_msgs_C_j[i], claim_C, r_cycle[i]);
        }
    
        // concatentate r_cycle and r_address to get full shout challenges
        let mut r_cycle_address = r_address.clone();
        r_cycle_address.extend(&r_cycle);
    
        let eq_r_cycle = tensor_expand(&r_cycle);
        let eq_r_at_r_cycle = inner_product(&eq_r, &eq_r_cycle);
    
        // Comptue the evaluations of the addr_A, addr_B, addr_C polynomials at the shout challenges
        let z_at_claim = Self::verify_opening(
            &r_address, s_prime, num_fri_queries, encoding_scheme_witness, transcript, witness_commitment)?;
        let addr_A_at_claim = Self::verify_opening(
            &r_cycle_address, s + s_prime, num_fri_queries, encoding_scheme_address, transcript, addr_A_commitment)?;
        let addr_B_at_claim = Self::verify_opening(
            &r_cycle_address, s + s_prime, num_fri_queries, encoding_scheme_address, transcript, addr_B_commitment)?;
        let addr_C_at_claim = Self::verify_opening(
            &r_cycle_address, s + s_prime, num_fri_queries, encoding_scheme_address, transcript, addr_C_commitment)?;
    
        // // Now that the eval claims have been validated, perform the final SHOUT check
        assert_eq!(claim_A, eq_r_at_r_cycle * addr_A_at_claim * z_at_claim);
        assert_eq!(claim_B, eq_r_at_r_cycle * addr_B_at_claim * z_at_claim);
        assert_eq!(claim_C, eq_r_at_r_cycle * addr_C_at_claim * z_at_claim);
    
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        core::utils::{tensor_expand, inner_product, fold_mle_low_to_high, flatten_matrix},
        snark::{plonkish_circuit::{example_plonkish_circuit_valid, PlonkishCircuit}, shout::{round_message_k_variables, round_message_j_variables}, speedy_spartan_basefold::SpeedySpartanBasefold, arithmetic_circuit::example_arithmetic_circuit_valid},
        sumcheck::sumcheck::check_round_msg_consistency_quadratic,
        iopp::merkle_tree::MerkleTreeKeccak,
        pcs::basefold::Basefold,
    };

    // type F = FermatTower<FermatPrimeField>;
    type F = FermatPrimeField;
    type K = FermatTower<F>;
    type MT = MerkleTreeKeccak;

    // This test verifies the algebra of speedy spartan w/ shout d=1. It usees the SpeedySpartanBasefold
    // trait to access generic SpeedySpartanProver methods, but the test is not directly for the basefold case.
    #[allow(non_snake_case)]
    #[test]
    fn test_speedy_spartan_plonkish_algebra() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_plonkish_circuit_valid::<K>();

        // preprocessing results
        let (A, B, C) = (circuit.A, circuit.B, circuit.C);
        let (q_l, q_r, q_o, q_m, q_c) = (circuit.q_l, circuit.q_r, circuit.q_o, circuit.q_m, circuit.q_c);
        let (addr_A, addr_B, addr_C) = (flatten_matrix(&A), flatten_matrix(&B), flatten_matrix(&C));

        let (m, n) = (A.len(), A[0].len()); // num constraints, num witness elms + io
        let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);

        // The prover purports a witness/lookup table satisfying the circuit
        let witness = circuit.z;
        let n = witness.len();  // num witness elms + io

        // The verifier samples \tau, and sends to the prover
        let tau = (0..s).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_tau = tensor_expand(&tau);        

        // virtual polynomials zA, zB, zC are the mle of Az, Bz, Cz
        let zA = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + A[i][j] * witness[j])).collect::<Vec<K>>();
        let zB = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + B[i][j] * witness[j])).collect::<Vec<K>>();
        let zC = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + C[i][j] * witness[j])).collect::<Vec<K>>();
            
        // sumcheck challenges
        let r = (0..s).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_r = tensor_expand(&r);

        // manually check the zerocheck claim for circuit satisfiability is actually zero across the domain
        let mut claim = K::ZERO;
        for x in 0..(1 << s) {
            claim +=  eq_tau[x] * (q_l[x] * zA[x] + q_r[x] * zB[x] + q_o[x] * zC[x] + q_m[x] * zA[x] * zB[x] + q_c[x]);
        }
        assert_eq!(claim, K::ZERO);

        let (mut zA_fold, mut zB_fold, mut zC_fold) = (zA.clone(), zB.clone(), zC.clone());
        let (mut q_l_fold, mut q_r_fold, mut q_o_fold, mut q_m_fold, mut q_c_fold) = (q_l.clone(), q_r.clone(), q_o.clone(), q_m.clone(), q_c.clone());
        let mut eq_tau_fold = eq_tau.clone();

        // 0 = \sum_{x \in \{0,1\}^s} f(x) * eq(x, \tau)
        //  f(x) =  q_l(x)*zA(x) + q_r(x)*zB(x) + q_o(x)*zC(x) + q_m(x)*zA(x)*zB(x) + q_c(x)
        // This reduces to eval claim f(r) * eq(r, \tau) = c 
        for i in 0..s {
            // compute the round message
            let g = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::zerocheck_round_message_plonkish(
                &zA_fold, &zB_fold, &zC_fold, 
                &q_l_fold, &q_r_fold, &q_o_fold, &q_m_fold, &q_c_fold,
                &eq_tau_fold
            );
            claim = check_round_msg_consistency_quartic(&g, claim, r[i]);

            // fold each mle
            fold_mle_low_to_high(&mut zA_fold, r[i]);
            fold_mle_low_to_high(&mut zB_fold, r[i]);
            fold_mle_low_to_high(&mut zC_fold, r[i]);
            fold_mle_low_to_high(&mut q_l_fold, r[i]);
            fold_mle_low_to_high(&mut q_r_fold, r[i]);
            fold_mle_low_to_high(&mut q_o_fold, r[i]);
            fold_mle_low_to_high(&mut q_m_fold, r[i]);
            fold_mle_low_to_high(&mut q_c_fold, r[i]);
            fold_mle_low_to_high(&mut eq_tau_fold, r[i]);
        }
        for folded in [&eq_tau_fold, &zA_fold, &zB_fold, &zC_fold, &q_l_fold, &q_r_fold, &q_o_fold, &q_m_fold, &q_c_fold] {
            assert_eq!(folded.len(), 1);
        }

        // c is the final sumcheck claim, f(r) * eq(r, \tau)
        let c = eq_tau_fold[0] * (
            q_l_fold[0] * zA_fold[0] + q_r_fold[0] * zB_fold[0] + q_o_fold[0] * zC_fold[0] + q_m_fold[0] * zA_fold[0] * zB_fold[0] + q_c_fold[0]
        );

        // prover sends vA <- ~zA(r), vB <- ~zB(r), vC <- ~zC(r)
        let vA = inner_product(&eq_r, &zA);
        let vB = inner_product(&eq_r, &zB);
        let vC = inner_product(&eq_r, &zC);

        // verifier computes vl <- ~q_l(r), vr <- ~q_r(r), vo <- ~q_o(r), vm <- ~q_m(r), vc <- ~q_c(r)
        // and checks that c = e (vl * vA + vr * vB + vo * vC + vm * vA * vB + vc)
        // where e = eq(r, \tau)
        let vl = inner_product(&eq_r, &q_l);
        let vr = inner_product(&eq_r, &q_r);
        let vo = inner_product(&eq_r, &q_o);
        let vm = inner_product(&eq_r, &q_m);
        let vc = inner_product(&eq_r, &q_c);
        let e = inner_product(&eq_r, &eq_tau);

        assert_eq!(c, e * (vl * vA + vr * vB + vo * vC + vm * vA * vB + vc));

        // Test that the algebra for SHOUT sumcheck vM = eq(r, j) * addr_M(k, j) * z(k) for M in {A,B,C}
        let (mut rhsA, mut rhsB, mut rhsC) = (K::ZERO, K::ZERO, K::ZERO);
        for j in 0..m {
            for k in 0..n {
                rhsA += eq_r[j] * addr_A[j*n + k] * witness[k];
                rhsB += eq_r[j] * addr_B[j*n + k] * witness[k];
                rhsC += eq_r[j] * addr_C[j*n + k] * witness[k];
            }
        }
        assert_eq!(vA, rhsA);
        assert_eq!(vB, rhsB);
        assert_eq!(vC, rhsC);

        let mut witness_fold = witness.clone();
        let mut addr_A_fold = addr_A.clone();
        let mut eq_r_fold = eq_r.clone();
        let r_address: Vec<K> = (0..s_prime).map(|_| K::random(&mut rng)).collect();
        let r_cycle: Vec<K> = (0..s_prime).map(|_| K::random(&mut rng)).collect();

        // first log(K) rounds
        let mut claim_A = vA;
        for i in 0..s_prime {
            let g = round_message_k_variables(&eq_r_fold, &addr_A_fold, &witness_fold);
            claim_A = check_round_msg_consistency_quadratic(&g, claim_A, r_address[i]);

            fold_mle_low_to_high(&mut witness_fold, r_address[i]);
            fold_mle_low_to_high(&mut addr_A_fold, r_address[i]);
        }

        // after the first log(K) rounds, the lookup table should be folded completely
        // the addr_A polynomial should be half the vars and should match the eq
        assert_eq!(witness_fold.len(), 1);
        assert_eq!(addr_A_fold.len(), 1 << s_prime);
        assert_eq!(eq_r.len(), addr_A_fold.len());

        for i in 0..s {
            let g = round_message_j_variables(&eq_r_fold, &addr_A_fold, &witness_fold);
            claim_A = check_round_msg_consistency_quadratic(&g, claim_A, r_cycle[i]);

            fold_mle_low_to_high(&mut eq_r_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut addr_A_fold, r_cycle[i]);
        }

        // everything has been folded completely
        assert_eq!(eq_r_fold.len(), 1);     // eq_r(r_cycle)
        assert_eq!(addr_A_fold.len(), 1);   // addr_A(r_address, r_cycle)
        assert_eq!(witness_fold.len(), 1);  // lookup_table(r_address)

        let eq_r_cycle = tensor_expand(&r_cycle);
        let eq_r_address = tensor_expand(&r_address);

        let mut r_cycle_concat_r_address = r_address.clone();
        r_cycle_concat_r_address.extend(&r_cycle);

        let eq_r_concat_r_cycle_r_address = tensor_expand(&r_cycle_concat_r_address);

        let eq_r_at_r_cycle  = inner_product(&eq_r, &eq_r_cycle); //eq_r_fold[0];
        let addr_A_at_r_address_r_cycle = inner_product(&addr_A, &eq_r_concat_r_cycle_r_address);
        let lookup_table_at_r_address = inner_product(&witness, &eq_r_address);

        let true_final_claim = eq_r_at_r_cycle * addr_A_at_r_address_r_cycle * lookup_table_at_r_address;

        let final_claim = eq_r_fold[0] * addr_A_fold[0] * witness_fold[0];
        assert_eq!(claim_A, final_claim);
        assert_eq!(final_claim, true_final_claim);
    }

    #[test]
    fn test_speedy_spartan_arithmetic_circuit_algebra() {

        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_arithmetic_circuit_valid::<K>();

        // preprocessing results
        let (A, B, C) = (circuit.A, circuit.B, circuit.C);
        let q_m = circuit.q_m;
        let (addr_A, addr_B, addr_C) = (flatten_matrix(&A), flatten_matrix(&B), flatten_matrix(&C));

        let (m, n) = (A.len(), A[0].len()); // num constraints, num witness elms + io
        let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);

        // The prover purports a witness/lookup table satisfying the circuit
        let witness = circuit.z;

        // The verifier samples \tau, and sends to the prover
        let tau = (0..s).map(|_| K::random(&mut rng)).collect::<Vec<K>>();

        // ! check this
        // pad eq_tau to the same length as m for uniform sizes when folding in zerocheck
        // this applies for non power of 2 sized circuits.
        // tau is length s, the eq poly is equivalent by doing this
        let mut eq_tau = tensor_expand(&tau);
        while eq_tau.len() < m { eq_tau.push(K::ZERO); }

        // virtual polynomials zA, zB, zC are the mle of Az, Bz, Cz
        let zA = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + A[i][j] * witness[j])).collect::<Vec<K>>();
        let zB = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + B[i][j] * witness[j])).collect::<Vec<K>>();
        let zC = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + C[i][j] * witness[j])).collect::<Vec<K>>();
            
        // sumcheck challenges
        let r = (0..s).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_r = tensor_expand(&r);

        // manually check the zerocheck claim for circuit satisfiability is actually zero across the domain
        let mut claim = K::ZERO;
        for x in 0..(1 << s) {
            claim += eq_tau[x] * ((K::ONE - q_m[x]) * (zA[x] + zB[x] - zC[x]) + q_m[x] * (zA[x] * zB[x] - zC[x]));
        }
        assert_eq!(claim, K::ZERO);

        // let (mut zA_fold, mut zB_fold, mut zC_fold) = (zA.clone(), zB.clone(), zC.clone());
        // let mut q_m_fold = q_m.clone();
        // let mut eq_tau_fold = eq_tau.clone();

        // // zerocheck
        // for i in 0..s {
        //     // compute the round message
        //     let g = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::zerocheck_round_message_arithmetic(
        //         &zA_fold, &zB_fold, &zC_fold, &q_m_fold, &eq_tau_fold
        //     );
        //     claim = check_round_msg_consistency_quartic(&g, claim, r[i]);

        //     // fold each mle
        //     fold_mle_low_to_high(&mut zA_fold, r[i]);
        //     fold_mle_low_to_high(&mut zB_fold, r[i]);
        //     fold_mle_low_to_high(&mut zC_fold, r[i]);
        //     // fold_mle_low_to_high(&mut q_l_fold, r[i]);
        //     // fold_mle_low_to_high(&mut q_r_fold, r[i]);
        //     // fold_mle_low_to_high(&mut q_o_fold, r[i]);
        //     fold_mle_low_to_high(&mut q_m_fold, r[i]);
        //     // fold_mle_low_to_high(&mut q_c_fold, r[i]);
        //     fold_mle_low_to_high(&mut eq_tau_fold, r[i]);
        // }
        // for folded in [&eq_tau_fold, &zA_fold, &zB_fold, &zC_fold, &q_m_fold] {
        //     assert_eq!(folded.len(), 1);
        // }

        // // c is the final sumcheck claim, f(r) * eq(r, \tau)
        // let c = eq_tau_fold[0] * (
        //     q_l_fold[0] * zA_fold[0] + q_r_fold[0] * zB_fold[0] + q_o_fold[0] * zC_fold[0] + q_m_fold[0] * zA_fold[0] * zB_fold[0] + q_c_fold[0]
        // );

        let (mut zA_fold, mut zB_fold, mut zC_fold) = (zA.clone(), zB.clone(), zC.clone());
        let mut q_m_fold = q_m.clone();
        let mut eq_tau_fold = eq_tau.clone();

        for i in 0..s {
            let g = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::zerocheck_round_message_arithmetic(&zA_fold, &zB_fold, &zC_fold, &q_m_fold, &eq_tau_fold);
            claim = check_round_msg_consistency_quartic(&g, claim, r[i]);

            fold_mle_low_to_high(&mut zA_fold, r[i]);
            fold_mle_low_to_high(&mut zB_fold, r[i]);
            fold_mle_low_to_high(&mut zC_fold, r[i]);
            fold_mle_low_to_high(&mut q_m_fold, r[i]);
            fold_mle_low_to_high(&mut eq_tau_fold, r[i]);
        }

        // // prover sends vA <- ~zA(r), vB <- ~zB(r), vC <- ~zC(r)
        // let vA = inner_product(&eq_r, &zA);
        // let vB = inner_product(&eq_r, &zB);
        // let vC = inner_product(&eq_r, &zC);

        // // verifier computes vl <- ~q_l(r), vr <- ~q_r(r), vo <- ~q_o(r), vm <- ~q_m(r), vc <- ~q_c(r)
        // // and checks that c = e (vl * vA + vr * vB + vo * vC + vm * vA * vB + vc)
        // // where e = eq(r, \tau)
        // let vl = inner_product(&eq_r, &q_l);
        // let vr = inner_product(&eq_r, &q_r);
        // let vo = inner_product(&eq_r, &q_o);
        // let vm = inner_product(&eq_r, &q_m);
        // let vc = inner_product(&eq_r, &q_c);
        // let e = inner_product(&eq_r, &eq_tau);

        // assert_eq!(c, e * (vl * vA + vr * vB + vo * vC + vm * vA * vB + vc));

        // // Test that the algebra for SHOUT sumcheck vM = eq(r, j) * addr_M(k, j) * z(k) for M in {A,B,C}
        // let (mut rhsA, mut rhsB, mut rhsC) = (K::ZERO, K::ZERO, K::ZERO);
        // for j in 0..m {
        //     for k in 0..n {
        //         rhsA += eq_r[j] * addr_A[j*n + k] * witness[k];
        //         rhsB += eq_r[j] * addr_B[j*n + k] * witness[k];
        //         rhsC += eq_r[j] * addr_C[j*n + k] * witness[k];
        //     }
        // }
        // assert_eq!(vA, rhsA);
        // assert_eq!(vB, rhsB);
        // assert_eq!(vC, rhsC);

        // let mut witness_fold = witness.clone();
        // let mut addr_A_fold = addr_A.clone();
        // let mut eq_r_fold = eq_r.clone();
        // let r_address: Vec<K> = (0..s_prime).map(|_| K::random(&mut rng)).collect();
        // let r_cycle: Vec<K> = (0..s_prime).map(|_| K::random(&mut rng)).collect();

        // // first log(K) rounds
        // let mut claim_A = vA;
        // for i in 0..s_prime {
        //     let g = round_message_k_variables(&eq_r_fold, &addr_A_fold, &witness_fold);
        //     claim_A = check_round_msg_consistency_quadratic(&g, claim_A, r_address[i]);

        //     fold_mle_low_to_high(&mut witness_fold, r_address[i]);
        //     fold_mle_low_to_high(&mut addr_A_fold, r_address[i]);
        // }

        // // after the first log(K) rounds, the lookup table should be folded completely
        // // the addr_A polynomial should be half the vars and should match the eq
        // assert_eq!(witness_fold.len(), 1);
        // assert_eq!(addr_A_fold.len(), 1 << s_prime);
        // assert_eq!(eq_r.len(), addr_A_fold.len());

        // for i in 0..s {
        //     let g = round_message_j_variables(&eq_r_fold, &addr_A_fold, &witness_fold);
        //     claim_A = check_round_msg_consistency_quadratic(&g, claim_A, r_cycle[i]);

        //     fold_mle_low_to_high(&mut eq_r_fold, r_cycle[i]);
        //     fold_mle_low_to_high(&mut addr_A_fold, r_cycle[i]);
        // }

        // // everything has been folded completely
        // assert_eq!(eq_r_fold.len(), 1);     // eq_r(r_cycle)
        // assert_eq!(addr_A_fold.len(), 1);   // addr_A(r_address, r_cycle)
        // assert_eq!(witness_fold.len(), 1);  // lookup_table(r_address)

        // let eq_r_cycle = tensor_expand(&r_cycle);
        // let eq_r_address = tensor_expand(&r_address);

        // let mut r_cycle_concat_r_address = r_address.clone();
        // r_cycle_concat_r_address.extend(&r_cycle);

        // let eq_r_concat_r_cycle_r_address = tensor_expand(&r_cycle_concat_r_address);

        // let eq_r_at_r_cycle  = inner_product(&eq_r, &eq_r_cycle); //eq_r_fold[0];
        // let addr_A_at_r_address_r_cycle = inner_product(&addr_A, &eq_r_concat_r_cycle_r_address);
        // let lookup_table_at_r_address = inner_product(&witness, &eq_r_address);

        // let true_final_claim = eq_r_at_r_cycle * addr_A_at_r_address_r_cycle * lookup_table_at_r_address;

        // let final_claim = eq_r_fold[0] * addr_A_fold[0] * witness_fold[0];
        // assert_eq!(claim_A, final_claim);
        // assert_eq!(final_claim, true_final_claim);
    }
}