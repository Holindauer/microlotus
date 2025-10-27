use crate::{
    field::Field, profile, 
    core::{utils::{tensor_expand, fold_mle_low_to_high, Error}, transcript::{ProverTranscript, VerifierTranscript}}, 
    sumcheck::sumcheck::check_round_msg_consistency_quadratic,
};
pub struct SHOUTReadCheck<F: Field> {
    tilde_val: Vec<F>,
    tilde_ra: Vec<F>,
    eval_point: Vec<F>,
    eval_claim: F,
    log_k: usize,
    log_t: usize,
}

impl <F: Field> SHOUTReadCheck<F> {
    // Assume a commitment has already been made to ~ra
    pub fn new(
        tilde_ra: Vec<F>, 
        one_hot_matrix: &Vec<Vec<F>>,
        tilde_val: Vec<F>,
        eval_claim: F,
        eval_point: Vec<F>,
        d: usize,
    ) -> Self {

        let (k, t) = (one_hot_matrix[0].len(), one_hot_matrix.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);

        assert!(k.is_power_of_two() && t.is_power_of_two());
        debug_assert!(log_k % d == 0);

        Self { tilde_val, tilde_ra, eval_point, eval_claim, log_k, log_t}
    }

    // invoked for first k variables in shout
    #[allow(non_snake_case)]
    pub fn round_message_k_variables(eq_r: &[F], addr_M: &[F], z: &[F]) -> [F; 3] {
        profile!("shout::round_message_k_variables");

        let n = z.len();
        let m = addr_M.len() / n;
        debug_assert!(n.is_power_of_two() && m * n == addr_M.len());

        let n_half = n >> 1;
        let (mut g0, mut g1, mut g2) = (F::ZERO, F::ZERO, F::ZERO);
        let two = F::ONE + F::ONE;
        for j in 0..m {
            let e = eq_r[j];  // The eq_r j vars fixed over initial rounds
            let row = &addr_M[j * n .. (j + 1) * n];

            for i in 0..n_half {
                let k_lo = 2*i;
                let k_hi = k_lo + 1;

                let (a0, a1) = (row[k_lo], row[k_hi]);
                let (z0, z1) = (z[k_lo], z[k_hi]);

                // g(0), g(1)
                g0 += e * a0 * z0;
                g1 += e * a1 * z1;

                // g(2) = e * (a0 + 2*da) * (z0 + 2*dz)
                g2 += e * (a0 + two * (a1 - a0)) * (z0 + two * (z1 - z0));
            }
        }

        [g0, g1, g2]
    }

    // invoked for the remaining j variables in shout
    #[allow(non_snake_case)]
    pub fn round_message_j_variables(eq_r: &[F], addr_M: &[F], z: &[F]) -> [F; 3] {
        profile!("shout::round_message_j_variables");

        let n = z.len();
        let m = addr_M.len() / n;
        debug_assert!(m.is_power_of_two() && m * n == addr_M.len());

        let m_half = m >> 1;

        let mut g0 = F::ZERO;
        let mut g1 = F::ZERO;
        let mut g2 = F::ZERO;
        let two = F::ONE + F::ONE;

        for i in 0..m_half {
            let j_lo = 2*i;
            let j_hi = j_lo + 1;

            let e0 = eq_r[j_lo];
            let e1 = eq_r[j_hi];
            let diff_e = e1 - e0;

            let row0 = &addr_M[j_lo * n .. (j_lo + 1) * n];
            let row1 = &addr_M[j_hi * n .. (j_hi + 1) * n];

            for k in 0..n {
                let (a0, a1) = (row0[k], row1[k]);
    
                // g(0), g(1)
                g0 += e0 * a0 * z[k];
                g1 += e1 * a1 * z[k];

                // g(2) = (e0 + 2*de) * (a0 + 2*da) * zk
                g2 += (e0 + two * diff_e) * (a0 + two * (a1 - a0)) * z[k];
            }
        }

        [g0, g1, g2]
    }

    /// The prover comes to the protocol with an evaluation point provided by the verifier 
    /// by some means. The prove computes an evaluation of tilde_rv at the eval point, which
    /// forms the sumcheck claim. Then the prover engages in the SHOUT read checking sumcheck
    /// protocol, this reduces to the following eval claim:
    /// eq(r, r_address, r_cycle) * tilde_ra(r_address, r_cycle) * tilde_val(r_address)
    /// the prover is expected to prove these openings as well.
    pub fn prove_non_interactive(self, transcript: &mut ProverTranscript<F>) -> Result<(Vec<F>, Vec<F>, F, F), Error> {

        // evaluation point
        let mut eq_r_fold = tensor_expand(&self.eval_point);

        // Next, engage in SHOUT protocol for read checking
        let mut tilde_val_fold = self.tilde_val.clone();
        let mut tilde_ra_fold = self.tilde_ra.clone();

        let mut r_address = Vec::with_capacity(self.log_k);
        let mut r_cycle = Vec::with_capacity(self.log_t);

        // first log(K) rounds
        let mut claim = self.eval_claim;
        for i in 0..self.log_k {
            // write round msgs to transcript
            let g = SHOUTReadCheck::round_message_k_variables(&eq_r_fold, &tilde_ra_fold, &tilde_val_fold);
            transcript.write_field_vec(&g);

            // sample challenge
            r_address.push(transcript.sample_field_vector(1)[0]);

            // check round msg consistency
            claim = check_round_msg_consistency_quadratic(&g, claim, r_address[i]);

            fold_mle_low_to_high(&mut tilde_val_fold, r_address[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold, r_address[i]);
        }
        for i in 0..self.log_t {
            // write round msgs to transcript
            let g = SHOUTReadCheck::round_message_j_variables(&eq_r_fold, &tilde_ra_fold, &tilde_val_fold);
            transcript.write_field_vec(&g);

            // sample challenge
            r_cycle.push(transcript.sample_field_vector(1)[0]);

            // check round msg consistency
            claim = check_round_msg_consistency_quadratic(&g, claim, r_cycle[i]);

            fold_mle_low_to_high(&mut eq_r_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold, r_cycle[i]);
        }

        Ok((r_address, r_cycle, tilde_ra_fold[0], tilde_val_fold[0]))
    }

    /// The verifier has provided the prover with an evaluation point. The prover computes the evaluation
    /// of tilde_rv at this point, which forms the overall sumcheck claim. The verifier then checks that 
    /// the prover has correctly sum checked the SHOUT read checking argument. After this sumcheck, the 
    /// verifier must also check that the prover has correctly opened the polynomials and they match the 
    /// sumcheck final claim by asserting the final sumcheck claim matches the openings
    /// 
    /// Returns the final sumcheck claim which the verifier must further check against openings that 
    /// it matches:
    /// 
    /// eq(r, r_address, r_cycle) * tilde_ra(r_address, r_cycle) * tilde_val(r_address)
    pub fn verify_non_interactive(
        log_k: usize,
        log_t: usize,
        tilde_rv_at_eval_point: F,
        transcript: &mut VerifierTranscript<F>
    ) -> Result<(F, Vec<F>, Vec<F>), Error> {

        // read the round msgs and challenges from the shout proof
        let mut round_msgs_k_rounds = Vec::with_capacity(log_k);
        let mut round_msgs_j_rounds = Vec::with_capacity(log_t);
        let mut r_address = Vec::with_capacity(log_k);
        let mut r_cycle = Vec::with_capacity(log_t);
    
        // inital log(K) rounds
        for _ in 0..log_k {
            round_msgs_k_rounds.push(transcript.read_field_vec());
            r_address.push(transcript.sample_field_vector(1)[0]);
        }
        // next log(T) rounds
        for _ in 0..log_t {
            round_msgs_j_rounds.push(transcript.read_field_vec());
            r_cycle.push(transcript.sample_field_vector(1)[0]);
        }
        
        // Next verify the SHOUT proof 
        let mut claim = tilde_rv_at_eval_point;
        for i in 0..log_k {
            claim = check_round_msg_consistency_quadratic(&round_msgs_k_rounds[i], claim, r_address[i]); }
        for i in 0..log_t { 
            claim = check_round_msg_consistency_quadratic(&round_msgs_j_rounds[i], claim, r_cycle[i]); }
    
        Ok((claim, r_address, r_cycle))
    }
}

// split r_address into d chunks aligned with shout sumcheck access pattern
pub fn r_address_chunks_lsb<F: Field>(r_address: &[F], log_k: usize, d: usize) -> Vec<Vec<F>> {
    debug_assert_eq!(r_address.len(), log_k);
    debug_assert!(log_k % d == 0);
    r_address.chunks(log_k / d).rev().map(|chunk| chunk.to_vec()).collect()
}

#[allow(non_snake_case)]
#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        snark::circuit::example_circuit_valid,
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        core::utils::{tensor_expand, inner_product, flatten_matrix, d_dim_one_hot_matrix, n_ary_kronecker_product},
    };

    type F = FermatTower<FermatPrimeField>;

    fn run_shout_read_check_non_interactive(valid_claim: bool, d: usize) {
        let mut rng = StdRng::seed_from_u64(0u64);

        // setup polynomials for shout read check
        let circuit = example_circuit_valid::<F>();
        let tilde_val = circuit.z;
        let one_hot_matrix = circuit.A;
        let tilde_ra = flatten_matrix(&one_hot_matrix);

        let (k, t) = (one_hot_matrix[0].len(), one_hot_matrix.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);

        // verifier sends this eval point to the prover
        let eval_point = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // The prover comptues the evaluation of tilde_rv at the eval point
        let tilde_rv = (0..(1 << log_t)).map(
            |i| (0..(1 << log_k)).fold(F::ZERO, |acc, j| acc + one_hot_matrix[i][j] * tilde_val[j])
        ).collect::<Vec<F>>();

        let eq_eval_point = tensor_expand(&eval_point);
        let tilde_rv_at_eval_point = inner_product(&eq_eval_point, &tilde_rv);

        // init prover
        let shout = match valid_claim {
            true => SHOUTReadCheck::new(tilde_ra.clone(), &one_hot_matrix, tilde_val.clone(), tilde_rv_at_eval_point, eval_point.clone(), d),
            false => SHOUTReadCheck::new(tilde_ra.clone(), &one_hot_matrix, tilde_val.clone(), tilde_rv_at_eval_point + F::ONE, eval_point.clone(), d),
        };

        // prove 
        let mut prover_transcript = ProverTranscript::<F>::new(0u64);
        let (r_address, r_cycle, returned_tilde_ra_at_r_address_cycle, returned_tilde_val_at_r_address) = 
            shout.prove_non_interactive(&mut prover_transcript).unwrap();

        // The prover is expected to prove these openings as well... But for this test we just 
        // assume this is these are correct. This is done in the speedy spartan snark context
        let mut r_address_cycle = r_address.clone();
        r_address_cycle.extend(r_cycle.clone());

        let eq_r_address = tensor_expand(&r_address);
        let eq_r_address_cycle = tensor_expand(&r_address_cycle);

        let expected_tilde_ra_at_r_address_cycle = inner_product(&tilde_ra, &eq_r_address_cycle);
        let expected_tilde_val_at_r_address = inner_product(&tilde_val, &eq_r_address);

        assert_eq!(returned_tilde_ra_at_r_address_cycle, expected_tilde_ra_at_r_address_cycle);
        assert_eq!(returned_tilde_val_at_r_address, expected_tilde_val_at_r_address);
        
        // verify
        let mut verifier_transcript = prover_transcript.to_verifier();
        let (claim, _r_address, r_cycle) = SHOUTReadCheck::verify_non_interactive(
            log_k, log_t, tilde_rv_at_eval_point, &mut verifier_transcript).unwrap();

        // test one both strategies if applicable
        if d == 1 {
            validate_opening_d1(claim, &tilde_ra, &tilde_val, &r_address, &r_cycle, &eval_point);
        }
        if d >= 1 {
            let raw_addresses_M = circuit.raw_addresses_A;
            let M_d = d_dim_one_hot_matrix::<F>(&raw_addresses_M, k, d);
            let addr_M_d = (0..d).map(|i| flatten_matrix(&M_d[i])).collect::<Vec<Vec<F>>>();
            validate_opening_general_d(claim, &addr_M_d, &tilde_val, &eq_eval_point, &r_cycle, &r_address, t, log_k, d);
        }
    }

    #[test]
    fn test_shout_non_interactiv_d1_valid() { run_shout_read_check_non_interactive(true, 1); }
    #[test]
    fn test_shout_non_interactiv_d2_valid() { run_shout_read_check_non_interactive(true, 2); }
    #[test]
    fn test_shout_non_interactiv_d4_valid() { run_shout_read_check_non_interactive(true, 4); }
    #[test] #[should_panic]
    fn test_shout_non_interactiv_d1_invalid() { run_shout_read_check_non_interactive(false, 1); }
    #[test] #[should_panic]
    fn test_shout_non_interactiv_d2_invalid() { run_shout_read_check_non_interactive(false, 2); }
    #[test] #[should_panic]
    fn test_shout_non_interactiv_d4_invalid() { run_shout_read_check_non_interactive(false, 4); }

    fn run_shout_algebra_general_d(valid_claim: bool,d: usize) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let c = example_circuit_valid::<F>();
        let M = c.A;
        let z = c.z;  
        let raw = c.raw_addresses_A;

        let (k, t) = (M[0].len(), M.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);
        assert!(k.is_power_of_two() && t.is_power_of_two());

        // read value polynomial
        let rv: Vec<F> = (0..t).map(|j| inner_product(&M[j], &z)).collect();

        // sample eval point used to evaluate the original vM = eq_r dot rv
        let r: Vec<F> = (0..log_t).map(|_| F::random(&mut rng)).collect();
        let eq_r = tensor_expand(&r);
        let mut claim = match valid_claim {
            true => inner_product(&eq_r, &rv),
            false => inner_product(&eq_r, &rv) + F::ONE,
        };

        // set up polynomials in the sumcheck
        let mut eq_r_fold = eq_r.clone();
        let mut tilde_ra_fold = flatten_matrix(&M); // flat one-hot matrix
        let mut z_fold = z.clone();

        // random challenges for the first log_k and final log_t rounds
        let mut r_address = Vec::<F>::with_capacity(log_k);
        let mut r_cycle   = Vec::<F>::with_capacity(log_t);

        // initial log_k rounds
        for i in 0..log_k {
            let g = SHOUTReadCheck::round_message_k_variables(&eq_r_fold, &tilde_ra_fold, &z_fold);
            r_address.push(F::random(&mut rng));
            claim = check_round_msg_consistency_quadratic(&g, claim, r_address[i]);
            fold_mle_low_to_high(&mut z_fold, r_address[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold, r_address[i]);
        }
        // final log_t rounds
        for j in 0..log_t {
            let g = SHOUTReadCheck::round_message_j_variables(&eq_r_fold, &tilde_ra_fold, &z_fold);
            r_cycle.push(F::random(&mut rng));
            claim = check_round_msg_consistency_quadratic(&g, claim, r_cycle[j]);
            fold_mle_low_to_high(&mut eq_r_fold, r_cycle[j]);
            fold_mle_low_to_high(&mut tilde_ra_fold, r_cycle[j]);
        }

        if d == 1 {
            let tilde_ra = flatten_matrix(&M);
            validate_opening_d1(claim, &tilde_ra, &z, &r_address, &r_cycle, &r);
        } else {
            let raw_addresses_M = raw.clone();
            let M_d = d_dim_one_hot_matrix::<F>(&raw_addresses_M, k, d);
            let addr_M_d = (0..d).map(|i| flatten_matrix(&M_d[i])).collect::<Vec<Vec<F>>>();
            validate_opening_general_d(claim, &addr_M_d, &z, &eq_r, &r_cycle, &r_address, t, log_k, d);
        }
    }

    fn validate_opening_d1(final_sumcheck_claim: F, tilde_ra: &Vec<F>, tilde_val: &Vec<F>, r_address: &Vec<F>, r_cycle: &Vec<F>, r: &Vec<F>){
        // concatenate r_address and r_cycle
        let mut r_addres_cycle = r_address.clone();
        r_addres_cycle.extend(r_cycle.clone());

        let eq_r = tensor_expand(&r);
        let eq_r_addres_cycle = tensor_expand(&r_addres_cycle);
        let eq_r_cycle = tensor_expand(&r_cycle);
        let eq_r_address = tensor_expand(&r_address);

        let eq_r_at_r_cycle = inner_product(&eq_r, &eq_r_cycle);
        let tilde_ra_at_claim = inner_product(&tilde_ra, &eq_r_addres_cycle);
        let z_at_claim = inner_product(&tilde_val, &eq_r_address);

        assert_eq!(final_sumcheck_claim, eq_r_at_r_cycle * tilde_ra_at_claim * z_at_claim);
    }

    fn validate_opening_general_d(
        final_sumcheck_claim: F, 
        addr_M_d: &Vec<Vec<F>>, 
        tilde_val: &Vec<F>, 
        eq_r: &Vec<F>, 
        r_cycle: &Vec<F>, 
        r_address: &Vec<F>, 
        t: usize, log_k: usize, d: usize
    ){
        let eq_r_cycle = tensor_expand(&r_cycle);
        let r_address_chunks = r_address_chunks_lsb::<F>(r_address, log_k, d);

        // addr_open(r_addr, r_cycle) = sum_j eq_{r_cycle}(j) * \prod_i <addr_{M,i}(·,j), eq_{r^(i)}>
        let m = 1 << (log_k / d);
        let mut addr_open = F::ZERO;
        for j_idx in 0..t {
            let eq_r_cycle_j = eq_r_cycle[j_idx];
            
            // \prod_i <addr_{M,i}(·,j), eq_{r^(i)}>
            let mut row_product = F::ONE;
            for i in 0..d {
                // ith d-dim one hot row component
                let row = &addr_M_d[i][j_idx * m .. (j_idx + 1) * m]; 

                // Compute inner product addr_{M,i}(·,j) with eq_{r^(i)}
                row_product *= (0..m).fold(F::ZERO, |acc, u| {
                    // evaluate the eq specialized at the ith chunk of r_address
                    let eq_ri_chunk_at_u = r_address_chunks[i].iter().enumerate().fold(F::ONE, |w, (b, &rb)| {
                        let bit = ((u >> b) & 1) == 1;
                        w * if bit { rb } else { F::ONE - rb }
                    });

                    acc + row[u] * eq_ri_chunk_at_u
                });
            }
            
            addr_open += eq_r_cycle_j * row_product;
        }

        let z_at_raddr = inner_product(&tilde_val, &tensor_expand(&r_address));
        let eq_r_at_rcycle = inner_product(&eq_r, &eq_r_cycle);

        // compare against the sumcheck claim
        let expected_final = eq_r_at_rcycle * z_at_raddr * addr_open;
        assert_eq!(final_sumcheck_claim, expected_final);
    }

    #[test]
    fn test_shout_general_d_1_valid() { run_shout_algebra_general_d(true, 1); }
    #[test]
    fn test_shout_general_d_2_valid() { run_shout_algebra_general_d(true, 2); }
    #[test]
    fn test_shout_general_d_4_valid() { run_shout_algebra_general_d(true, 4); }
    #[test] #[should_panic]
    fn test_shout_general_d_1_invalid() { run_shout_algebra_general_d(false, 1); }
    #[test] #[should_panic]
    fn test_shout_general_d_2_invalid() { run_shout_algebra_general_d(false, 2); }
    #[test] #[should_panic]
    fn test_shout_general_d_4_invalid() { run_shout_algebra_general_d(false, 4); }

    fn validate_one_hot_matrix_kronecker_relation(d: usize) {
        let c = example_circuit_valid::<F>();

        let tilde_val = c.z;
        let (M, raw_addresses_M) = (c.A, c.raw_addresses_A);

        let (k, t) = (M[0].len(), M.len());
        let log_k = k.ilog2() as usize;

        assert!(k.is_power_of_two() && t.is_power_of_two());
        assert!(log_k % d == 0);

        // true tilde_rv
        let tilde_rv = (0..t).map(
            |i| (0..k).fold(F::ZERO, |acc, j| acc + M[i][j] * tilde_val[j])
        ).collect::<Vec<F>>();

        // Next, engage in SHOUT protocol for read checking
        let M_d = d_dim_one_hot_matrix::<F>(&raw_addresses_M, k, d);

        // reconstruct ~rv from M_d using kronecker product
        let mut reconstructed_tilde_rv = Vec::with_capacity(t);
        for j in 0..t {
            // reconstruct the one hot row 
            let d_one_hot_vecs: Vec<Vec<F>> = (0..d).map(|i| M_d[i][j].clone()).collect();
            let reconstructed_one_hot_row = n_ary_kronecker_product::<F>(&d_one_hot_vecs);

            // dot product of ~val w/ the one hot row
            reconstructed_tilde_rv.push((0..k).fold(F::ZERO, 
                |acc, idx| acc + reconstructed_one_hot_row[idx] * tilde_val[idx]));
        }

        // compare the reconstruction of tilde_rv from M_d to the true tilde_rv
        for j in 0..t { assert_eq!(reconstructed_tilde_rv[j], tilde_rv[j]); }
    }

    #[test]
    fn test_one_hot_matrix_kronecker_relation_d1() { validate_one_hot_matrix_kronecker_relation(1); }
    #[test]
    fn test_one_hot_matrix_kronecker_relation_d2() { validate_one_hot_matrix_kronecker_relation(2);}
    #[test]
    fn test_one_hot_matrix_kronecker_relation_d4() { validate_one_hot_matrix_kronecker_relation(4); }

    fn test_shout_sumcheck_identity_general_d(d: usize) {
        let mut rng = StdRng::seed_from_u64(0u64);

        // setup
        let c = example_circuit_valid::<F>();
        let (tilde_val, M, raw_addresses_M) = (c.z, c.A, c.raw_addresses_A);
        let (k, t) = (M[0].len(), M.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);

        assert!(k.is_power_of_two() && t.is_power_of_two());
        assert!(log_k % d == 0);

        // M_d is the d x n x m matrix where m = 1 << (log_k/d) whose slices along 
        // the d dimension correspond to the length m one hot vector components of
        // the index at the n-th position
        let M_d: Vec<Vec<Vec<F>>> = d_dim_one_hot_matrix::<F>(&raw_addresses_M, k, d);

        // ~rv virtual polynomial 
        let rv: Vec<F> = (0..t).map(
            |i| (0..k).fold(F::ZERO, |acc, j| acc + M[i][j] * tilde_val[j])).collect();

        // evaluation point
        let r = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_r = tensor_expand(&r);

        // true evaluation of ~rv at r
        let vM = inner_product(&eq_r, &rv);

        // splits an index with upper bound k into d bit strings.
        // their concatenation reconstructs the original index.
        let split_index = |idx: usize, log_k: usize, d: usize| -> Vec<usize> {
            let bits_per_chunk = log_k / d;
            let mask = (1 << bits_per_chunk) - 1;
            (0..d) .map(|i| (idx >> (bits_per_chunk * (d - 1 - i))) & mask).collect()
        };

        // This sum corresponds to equation 30 of Twist & Shout https://eprint.iacr.org/2025/105.pdf
        let mut acc = F::ZERO;
        for k_idx in 0..k {             
            // k_idx = (k_1, ..., k_d)
            let k_tups = split_index(k_idx, log_k, d);

            for j_idx in 0..t {
                // Product over i=1..d of addr_{g_M,i}(k_i, j)
                let addr_prod = (0..d).fold(
                    F::ONE, |prod, i| prod * M_d[i][j_idx][k_tups[i]]);

                acc += eq_r[j_idx] * addr_prod * tilde_val[k_idx];
            }
        }

        assert_eq!(acc, vM);
    }

    #[test]
    fn test_shout_sumcheck_identity_d_1() { test_shout_sumcheck_identity_general_d(1); }
    #[test]
    fn test_shout_sumcheck_identity_d_2() { test_shout_sumcheck_identity_general_d(2); }
    #[test]
    fn test_shout_sumcheck_identity_d_4() { test_shout_sumcheck_identity_general_d(4); }

    #[test]
    fn test_read_address_polynomial_algebra() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_circuit_valid::<F>();

        let lookup_table = circuit.z;
        let A = circuit.A;

        let (m, n) = (A.len(), A[0].len()); // num constraints, num witness elms + io
        let log_m = m.ilog2() as usize;

        // z_A, z_B, z_C are mle of Az, Bz, Cz
        let z_A = (0..m).map(|i| (0..n).fold(
            F::ZERO, |acc, j| acc + A[i][j] * lookup_table[j])).collect::<Vec<F>>();
            
        // these are the random challenges sampled by the verifier for the speedy spartan sumcheck
        let r = (0..log_m).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_r = tensor_expand(&r);

        let vA = inner_product(&eq_r, &z_A);
        let addr_A = flatten_matrix(&A);

        // sumcheck on vM = eq(r, j) * addr_M(k, j) * z(k) for M in {A,B,C}
        // Test that the sumcheck algebra works...
        let mut rhsA = F::ZERO;
        for j in 0..m {
            for k in 0..n {
                rhsA += eq_r[j] * addr_A[j*n + k] * lookup_table[k];
            }
        }
        assert_eq!(vA, rhsA);
    }

    
    #[test]
    fn test_opening_logic() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_circuit_valid::<F>();
        let d = 2;
        let (k, t) = (circuit.A[0].len(), circuit.A.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);

        assert!(k.is_power_of_two() && t.is_power_of_two());
        assert!(log_k % d == 0);

        let val = circuit.z;

        // ra in d=1 context
        let ra = flatten_matrix(&circuit.A);

        // ra in d>=1 context
        let M_d = d_dim_one_hot_matrix::<F>(&circuit.raw_addresses_A, k, d);
        let ra_i = (0..d).map(|i| flatten_matrix(&M_d[i])).collect::<Vec<Vec<F>>>();


        // sample random eval points
        let r_address = (0..log_k).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let r_cycle_prime = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // full eval point for addr_M in d=1 context
        let mut r_addr_concat_cycle_prime = r_address.clone();
        r_addr_concat_cycle_prime.extend(r_cycle_prime.clone());

        // addr_M(r_addr, r_cycle) in d=1 context
        let inner_product_r_addr_concat_cycle_prime = 
            inner_product(&tensor_expand(&r_addr_concat_cycle_prime), &ra);

        // d chunks of r_address in d>=1 context
        let r_addr_chunks = r_address.chunks(log_k / d).collect::<Vec<&[F]>>();

        // evals of ra_i in d>=1 context
        let mut ra_i_evals = vec![];
        for (i, chunk) in r_addr_chunks.iter().enumerate() {
            let mut r_addr_i_concat_cycle_prime = chunk.to_vec();
            r_addr_i_concat_cycle_prime.extend(r_cycle_prime.clone());

            ra_i_evals.push(
                inner_product(&tensor_expand(&r_addr_i_concat_cycle_prime), &ra_i[i])
            );
        }

        // compute the combined product of each ra_i eval
        let mut prod = F::ONE;
        for i in 0..d {
            prod *= ra_i_evals[i];
        }
        let val_at_r_address = inner_product(&tensor_expand(&r_address), &val);

        // check these values are the same
        let product_strategy = prod * val_at_r_address;
        let d1_strategy = inner_product_r_addr_concat_cycle_prime * val_at_r_address;

        assert_eq!(product_strategy, d1_strategy);
    }
}    