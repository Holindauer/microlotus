


#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        compiler::circuit::example_circuit_valid,
        core::utils::{fold_mle_low_to_high, d_dim_one_hot_matrix, flatten_matrix, tensor_expand, inner_product},
    };

    type F = FermatPrimeField;
    type K = FermatTower<FermatPrimeField>;

    #[allow(non_snake_case)]
    fn validate_openings_d_log_k(
        final_sumcheck_claim: F,
        val: &Vec<F>, addr_M_d: &Vec<Vec<F>>,
        r_cycle: &Vec<F>, r_cycle_prime: &Vec<F>, r_address: &Vec<F>,
        log_k: usize, log_t: usize, d: usize,
    ) {
        assert_eq!(log_k % d, 0);
        assert_eq!(log_k, d);

        // eval val(r_address)
        let val_at_r_address = {
            let mut val_fold = val.clone();
            for i in 0..log_k { fold_mle_low_to_high(&mut val_fold, r_address[i]); }
            val_fold[0]
        };
        
        // open each of the d rae_i polynomials 
        let mut rae_i_evals = vec![];
        let mut rae_i_eval_product = F::ONE;
        for i in 0..d {
            let r_addr_ki = r_address[i];
            let mut rae_i_eval_point = vec![r_addr_ki];
            rae_i_eval_point.extend(r_cycle_prime.clone());
            assert_eq!(rae_i_eval_point.len(), log_k + 1);

            let mut rae_i_fold = addr_M_d[i].clone();
            assert_eq!(rae_i_fold.len(), 1 << (log_t + 1));

            for j in 0..(log_t + 1) {
                fold_mle_low_to_high(&mut rae_i_fold, rae_i_eval_point[j]);
            }

            assert_eq!(rae_i_fold.len(), 1);

            rae_i_evals.push(rae_i_fold[0]);
            rae_i_eval_product *= rae_i_fold[0];
        }

        // open the eq_r_cycle polynomial at r_cycle_prime
        let eq_r_cycle_opening = {
            let mut eq_r_cycle_fold = tensor_expand(&r_cycle);
            for j in 0..log_t { fold_mle_low_to_high(&mut eq_r_cycle_fold, r_cycle_prime[j]); }
            eq_r_cycle_fold[0]
        };

        let opening_check = val_at_r_address * rae_i_eval_product * eq_r_cycle_opening;

        assert_eq!(opening_check, final_sumcheck_claim);
    }

    #[test]
    fn test_sumcheck_opening() {
        let mut rng = StdRng::seed_from_u64(0u64);
        
        let c = example_circuit_valid::<F, K>();
        let M = c.A;
        let val = c.z;
        let raw_addresses = c.raw_addresses_A;

        let (k, t) = (M[0].len(), M.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);
        let d = log_k;

        assert!(k.is_power_of_two() && t.is_power_of_two());
        assert!(log_k % d == 0);

        let M_d = d_dim_one_hot_matrix::<F>(&raw_addresses, k, d);
        let addr_M_d = (0..d).map(|i| flatten_matrix(&M_d[i])).collect::<Vec<Vec<F>>>();

        let r_cycle = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let r_cycle_prime = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let r_address = (0..log_k).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // eval val(r_address)
        let val_at_r_address = {
            let mut val_fold = val.clone();
            for i in 0..log_k { fold_mle_low_to_high(&mut val_fold, r_address[i]); }
            val_fold[0]
        };

        // at d=log_k, r_cycle is length d
        assert_eq!(r_cycle.len(), d);

        // open each of the d rae_i polynomials 
        let mut rae_i_evals = vec![];
        let mut rae_i_eval_product = F::ONE;
        for i in 0..d {
            let r_addr_ki = r_address[i];
            let mut rae_i_eval_point = vec![r_addr_ki];
            rae_i_eval_point.extend(r_cycle_prime.clone());
            assert_eq!(rae_i_eval_point.len(), log_k + 1);

            let mut rae_i_fold = addr_M_d[i].clone();
            assert_eq!(rae_i_fold.len(), 1 << (log_t + 1));

            for j in 0..(log_t + 1) {
                fold_mle_low_to_high(&mut rae_i_fold, rae_i_eval_point[j]);
            }

            assert_eq!(rae_i_fold.len(), 1);

            rae_i_evals.push(rae_i_fold[0]);
            rae_i_eval_product *= rae_i_fold[0];
        }

        // open the eq_r_cycle polynomial at r_cycle_prime
        let eq_r_cycle_opening = {
            let mut eq_r_cycle_fold = tensor_expand(&r_cycle);
            for j in 0..log_t { fold_mle_low_to_high(&mut eq_r_cycle_fold, r_cycle_prime[j]); }
            eq_r_cycle_fold[0]
        };


        let opening_check = val_at_r_address * rae_i_eval_product * eq_r_cycle_opening;

        println!("opening_check: {}", opening_check); 
    }


    #[test]
    fn test_d_log_k_sumcheck() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let c = example_circuit_valid::<F, K>();
        let M = c.A;
        let val = c.z;
        let raw_addresses = c.raw_addresses_A;

        let (k, t) = (M[0].len(), M.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);
        let d = log_k;

        let r_cycle = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let r_cycle_prime = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let r_address = (0..log_k).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let rv = (0..t).map(|i| val[raw_addresses[i] as usize]).collect::<Vec<F>>();
        let vM = inner_product(&tensor_expand(&r_cycle), &rv);

        let eq_r_cycle = tensor_expand(&r_cycle);

        let M_d = d_dim_one_hot_matrix::<F>(&raw_addresses, k, d);
        let addr_M_d = (0..d).map(|i| flatten_matrix(&M_d[i])).collect::<Vec<Vec<F>>>();

        let mut fold_val = val.clone();
        let mut fold_addr_M_d = addr_M_d.clone();
        for i in 0..log_k {
            println!("i: {}", i);

            fold_mle_low_to_high(&mut fold_val, r_address[i]);


            println!("log_k / d: {}", log_k / d);

            // d == log_k, so this is indexing d=i on which addr polynomial is folded
            fold_mle_low_to_high(&mut fold_addr_M_d[i], r_address[i]);
        }

        assert_eq!(fold_val.len(), 1);
        assert_eq!(fold_addr_M_d.len(), d);
        for i in 0..d {
            assert_eq!(fold_addr_M_d[i].len(), 1 << log_t);
        }


        let mut fold_eq_r_cycle = eq_r_cycle.clone();
        for j in 0..log_t {
            for i in 0..d {
                fold_mle_low_to_high(&mut fold_addr_M_d[i], r_cycle_prime[j]);
            }
            fold_mle_low_to_high(&mut fold_eq_r_cycle, r_cycle_prime[j]);
        }
        assert_eq!(fold_eq_r_cycle.len(), 1);
        assert_eq!(fold_addr_M_d.len(), d);
        for i in 0..d {
            assert_eq!(fold_addr_M_d[i].len(), 1);
        }

        let product_of_addr_M_d = (0..d).fold(F::ONE, |acc, i| acc * fold_addr_M_d[i][0]);

        let final_sumcheck_claim = fold_val[0] * product_of_addr_M_d * fold_eq_r_cycle[0];

        validate_openings_d_log_k(
            final_sumcheck_claim,
            &val, &addr_M_d, 
            &r_cycle, &r_cycle_prime, &r_address, 
            log_k, log_t, d
        );
    }
}