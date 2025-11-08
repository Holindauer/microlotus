
#[allow(non_snake_case)]
#[cfg(test)]
mod tests {
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        compiler::circuit::{example_circuit_log_k_valid},
        core::utils::{fold_mle_low_to_high, d_dim_one_hot_matrix, flatten_matrix, tensor_expand, inner_product, eq_r_eval},
        snark::{shout_general_d::{ShoutReadCheckGeneralD, fold_chunk_by_bit}, speedy_spartan::{r_address_chunks_lsb}},
        sumcheck::sumcheck::{check_round_msg_consistency_quadratic, check_round_msg_consistency_deg_generic},
    };

    type F = FermatPrimeField;
    type K = FermatTower<FermatPrimeField>;


    #[test]
    fn test_expanding_table() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // setup polynomials for shout read check
        let circuit = example_circuit_log_k_valid::<F, K>(8);
        let val = circuit.z;
        let A = circuit.A;
        let raw = circuit.raw_addresses_A;

        let d = 4;
        let (k, t) = (A[0].len(), A.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);

        // d-chunked address polynomials
        let M_d = d_dim_one_hot_matrix::<F>(&raw, k, d);
        let addr_M_d = (0..d).map(|i| flatten_matrix(&M_d[i])).collect::<Vec<Vec<F>>>();

        // r_cycle and eval claim
        let r_cycle = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_r_cycle = tensor_expand(&r_cycle);
        let rv = (0..t).map(|i| val[raw[i] as usize]).collect::<Vec<F>>();
        let vM = inner_product(&eq_r_cycle, &rv);

        // polynomials to fold
        let (mut fold_val, mut fold_addr_M_d, mut fold_eq_r_cycle) = (val.clone(), addr_M_d.clone(), eq_r_cycle.clone());

        // set initial sumcheck claim
        let mut claim = vM;

        // holds challenges sampled across sumcheck rounds
        let mut r_address = Vec::with_capacity(log_k);     // first log_k rounds
        let mut r_cycle_prime = Vec::with_capacity(log_t);

        // first log_k rounds: quadratic messages
        for i in 0..log_k {
            // compute round msg, write to transcript
            let g = ShoutReadCheckGeneralD::round_message_k_variables(&fold_eq_r_cycle, &fold_addr_M_d, &fold_val, i, d, log_k);

            // sample challenge, determine next round claim. Determining the next round claim
            // is more of a sanity check, not strictly necessary on the prover side.
            r_address.push(F::random(&mut rng));
            claim = check_round_msg_consistency_quadratic(&g, claim, r_address[i]);

            // val is log_k vars, folding is straighforward
            fold_mle_low_to_high(&mut fold_val, r_address[i]);

            // The exact place to fold the address polynomials here is a bit subtle. Firstly, we 
            // have to determine which address polynomial we must fold. This depends on the current
            // index i \in {0,1}^log_k. The r_address point is split into d chunks, meaning that
            // for the location of the index that falls into these chunks, we must fold those points
            // of the affected address polynomial prior to moving on to the next.
            // 
            // The choice of which address polynomial is selected msb first, progressing through the
            // affected bits prior to mobing on. However, because of how the chunking is set up,
            // we must map the i index to the correct chunk. Which means mapping the msb indices to 
            // lsb indices as well as applying the chunking scheme.
            let bits_per_chunk = log_k / d;
            let b = d - 1 - (i / bits_per_chunk);

            // Now that we have selected the correct address polynomial, we must also fold it at
            // the correct variable position, which in this case is always 0.
            let fold_position_in_chunk = 0;
            fold_chunk_by_bit(&mut fold_addr_M_d[b], fold_position_in_chunk, r_address[i]);
        }

        // final log_t rounds: deg-(d+1) messages
        for j in 0..log_t {
            // compute round msg, write to transcript
            let g = ShoutReadCheckGeneralD::round_message_j_variables(&fold_eq_r_cycle, &fold_addr_M_d, fold_val[0]);

            // sample challenge, determine next round claim. Determining the next round claim
            // is more of a sanity check, not strictly necessary on the prover side.
            r_cycle_prime.push(F::random(&mut rng));
            claim = check_round_msg_consistency_deg_generic(&g, claim, r_cycle_prime[j]);

            // folding for the final log_t rounds is more straightforward that the first log_k rounds.
            // This is becasue we have already dealt with the tricky indexing/selection logic in the 
            // first log_k rounds, collapsing all of the k_i variables via interpolation. This does mean 
            // that the degree of the folded polynomials now is larger, which is why we determine the 
            // number of lagrange coefficients necessary based on the d parameter.
            for i in 0..d { fold_mle_low_to_high(&mut fold_addr_M_d[i], r_cycle_prime[j]); }
            fold_mle_low_to_high(&mut fold_eq_r_cycle, r_cycle_prime[j]);
        }

        // Verify openings
        let eq_r_address = tensor_expand(&r_address);
        let z_opening = inner_product(&eq_r_address, &val);

        let r_address_chunks = r_address_chunks_lsb::<F>(&r_address, log_k, d);

        // point to open for each addr_M_i poly
        let mut addr_M_eval_points = Vec::with_capacity(d);
        for i in 0..d {
            let mut eval_point = r_address_chunks[i].clone();
            eval_point.extend(&r_cycle_prime);
            addr_M_eval_points.push(eval_point);
        }

        // verify openings of each addr_M_d poly
        // note: the openings are written to the transcript within the opening proof, thesea returned and collected
        let mut addr_M_d_openings = Vec::with_capacity(d);
        for i in 0..d {
            let eq_addr_M_eval_point = tensor_expand(&addr_M_eval_points[i]);
            addr_M_d_openings.push(inner_product(&addr_M_d[i], &eq_addr_M_eval_point));
        }

        // compute the products of each addr_M_d within the argument
        let addr_M_openings_product = (0..d).fold(F::ONE, |acc, i| acc * addr_M_d_openings[i]);

        let eq_r_at_r_cycle = eq_r_eval(&r_cycle, &r_cycle_prime);

        assert_eq!(claim, eq_r_at_r_cycle * addr_M_openings_product * z_opening);
    }
}