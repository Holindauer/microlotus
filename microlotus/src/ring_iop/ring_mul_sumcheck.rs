use crate::{
    field::field::Field,
    sumcheck::sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic},
    sumcheck::bivariate_mlecheck::BivariateMLECheckProver,
    circuits::ring_ops::ntt::{ntt, intt, OMEGA_2N, OMEGA_N, N, F},
    field::fermat::Fp257,
    core::utils::fold_mle_low_to_high,
};

#[cfg(test)]
#[allow(non_snake_case)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        core::utils::{tensor_expand, inner_product},
        ring_iop::ring_ops::{circulant_matrix_ring_mul, f_circulant_matrix, ring_mul_negacyclic_ntt},
    };
    
    // ! yay! it worked :) TODO package this into something reusable...
    #[test]
    fn test_ring_mul_sumcheck() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let n = N as usize;
        let log_n = n.ilog2() as usize;

        // two ring elements
        let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // c = ab
        let c: Vec<F> = circulant_matrix_ring_mul(&a, &b);

        // verifier challenge
        let alpha = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_alpha = tensor_expand(&alpha);

        // build -1 circulant matrix of a
        let neg_one_circulant_matrix: Vec<Vec<F>> = f_circulant_matrix(&a, -F::ONE);

        // e_A = Z_{-1}(a).T * [eq(i, alpha)]_{i \in \{0,1\}^v}
        let mut e_A = vec![F::ZERO; N];
        for row in 0..N {
            for col in 0..N {
                e_A[row] += neg_one_circulant_matrix[col][row] * eq_alpha[col];
            }
        }

        // sumcheck folding challenges
        let folding_challenges = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let c_alpha = inner_product(&c, &eq_alpha);

        let mut claim = c_alpha;

        let mut prover = BivariateMLECheckProver::new(e_A.clone(), b.clone(), claim, FoldDirection::LowToHigh);

        for round in 0..log_n {
            let g = prover.execute().unwrap();
            let next_claim = check_round_msg_consistency_quadratic(&g, claim, folding_challenges[round]);
            prover.fold(folding_challenges[round]).unwrap();
            claim = next_claim;
        }

        // final sumcheck check
        let final_msg = prover.finalize().unwrap();
        let final_claim = final_msg[0] * final_msg[1];
        assert_eq!(final_claim, claim, "final product check failed");
    }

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
}