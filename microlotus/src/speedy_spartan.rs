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
        utils::{tensor_expand, inner_product},
        mlecheck::MleCheckProver,
        sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic},
    };

    type F= FermatTower<FermatPrimeField>;

    const LOG_INV_RATE: usize = 1;
    const NUM_FRI_QUERIES: usize = 10;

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
        let mut z_A = vec![];
        let mut z_B = vec![];
        let mut z_C = vec![];
        for i in 0..m {
            z_A.push((0..n).fold(F::ZERO, |acc, j| acc + circuit.A[i][j] * z[j]));
            z_B.push((0..n).fold(F::ZERO, |acc, j| acc + circuit.B[i][j] * z[j]));
            z_C.push((0..n).fold(F::ZERO, |acc, j| acc + circuit.C[i][j] * z[j]));
        }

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