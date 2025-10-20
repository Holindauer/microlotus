use crate::{
    field::Field, profile, 
    core::{utils::{tensor_expand, fold_mle_low_to_high, Error, inner_product}, transcript::{ProverTranscript, VerifierTranscript}}, 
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
    ) -> Self {

        let (k, t) = (one_hot_matrix[0].len(), one_hot_matrix.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);

        assert!(k.is_power_of_two());
        assert!(t.is_power_of_two());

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
        // let r = self.eval_point.clone();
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
            claim = check_round_msg_consistency_quadratic(&round_msgs_k_rounds[i], claim, r_address[i]);
        }
        for i in 0..log_t { 
            claim = check_round_msg_consistency_quadratic(&round_msgs_j_rounds[i], claim, r_cycle[i]);
        }
    
        Ok((claim, r_address, r_cycle))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        snark::plonkish_circuit::example_plonkish_circuit_valid,
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        core::utils::{tensor_expand, inner_product, flatten_matrix},
        iopp::{fri::{FRI, FRIProver}, random_foldable_code::RandomFoldableCode},
    };

    type F = FermatTower<FermatPrimeField>;

    fn run_shout_read_check(valid_claim: bool) {
        let mut rng = StdRng::seed_from_u64(0u64);

        // setup polynomials for shout read check
        let circuit = example_plonkish_circuit_valid::<F>();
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
            true => SHOUTReadCheck::new(tilde_ra.clone(), &one_hot_matrix, tilde_val.clone(), tilde_rv_at_eval_point, eval_point.clone()),
            false => SHOUTReadCheck::new(tilde_ra.clone(), &one_hot_matrix, tilde_val.clone(), tilde_rv_at_eval_point + F::ONE, eval_point.clone()),
        };

        // prove 
        let mut prover_transcript = ProverTranscript::<F>::new(0u64);
        let (r_address, r_cycle, returned_tilde_ra_at_r_address_cycle, returned_tilde_val_at_r_address) = shout.prove_non_interactive(&mut prover_transcript).unwrap();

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
       let (claim, r_address, r_cycle) = SHOUTReadCheck::verify_non_interactive(
            log_k, 
            log_t, 
            tilde_rv_at_eval_point, 
            &mut verifier_transcript
        ).unwrap();

        let eq_r = tensor_expand(&eval_point);
        let eq_r_cycle = tensor_expand(&r_cycle);
        let eq_r_at_r_cycle = inner_product(&eq_r, &eq_r_cycle);

        assert_eq!(claim, eq_r_at_r_cycle * expected_tilde_ra_at_r_address_cycle * expected_tilde_val_at_r_address);
    }

    #[test]
    fn test_shout_valid() { 
        run_shout_read_check(true); 
    }

    #[test]
    #[should_panic]
    fn test_shout_invalid() { 
        run_shout_read_check(false); 
    }

    const INV_LOG_RATE: usize = 1;



    /// A sumcheck can be batched by sampling batching scalars and using these to take a linear combination
    /// of the polynomials involved in the sum. 
    #[allow(non_snake_case)]
    #[test]
    fn test_batched_shout_algebra() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_plonkish_circuit_valid::<F>();

        let tilde_val = circuit.z;
        // let encoding_scheme_val: RandomFoldableCode<F> = RandomFoldableCode::new(log_k, INV_LOG_RATE, &mut rng);

        let (A, B, C) = (circuit.A, circuit.B, circuit.C);

        let (k, t) = (A[0].len(), A.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);
        assert!(k.is_power_of_two());
        assert!(t.is_power_of_two());


        let tilde_ra_A = flatten_matrix(&A);
        let tilde_ra_B = flatten_matrix(&B);
        let tilde_ra_C = flatten_matrix(&C);


        let encoding_scheme_ra: RandomFoldableCode<F> = RandomFoldableCode::new(log_k + log_t, INV_LOG_RATE, &mut rng);

        let batching_scalars = (0..3).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let tilde_ra_batched = (0..tilde_ra_A.len()).map(|i| {
            batching_scalars[0] * tilde_ra_A[i] + 
            batching_scalars[1] * tilde_ra_B[i] + 
            batching_scalars[2] * tilde_ra_C[i]
        }).collect::<Vec<F>>();

        let tilde_ra_batched_encoded = encoding_scheme_ra.encode(&tilde_ra_batched);

        let tilde_ra_A_encoded = encoding_scheme_ra.encode(&tilde_ra_A);
        let tilde_ra_B_encoded = encoding_scheme_ra.encode(&tilde_ra_B);
        let tilde_ra_C_encoded = encoding_scheme_ra.encode(&tilde_ra_C);

        // test code linearity
        for i in 0..tilde_ra_batched_encoded.len() {
            assert_eq!(
                tilde_ra_batched_encoded[i], 
                batching_scalars[0] * tilde_ra_A_encoded[i] + 
                batching_scalars[1] * tilde_ra_B_encoded[i] + 
                batching_scalars[2] * tilde_ra_C_encoded[i]
            );
        }

        let tilde_rv_A = (0..t).map(
            |i| (0..k).fold(F::ZERO, |acc, j| acc + A[i][j] * tilde_val[j])
        ).collect::<Vec<F>>();

        let tilde_rv_B = (0..t).map(
            |i| (0..k).fold(F::ZERO, |acc, j| acc + B[i][j] * tilde_val[j])
        ).collect::<Vec<F>>();

        let tilde_rv_C = (0..t).map(
            |i| (0..k).fold(F::ZERO, |acc, j| acc + C[i][j] * tilde_val[j])
        ).collect::<Vec<F>>();

        // evaluation point
        let r = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let mut eq_r_fold = tensor_expand(&r);

        // evaluate rv polynomials at the eval point
        let tilde_rv_A_at_r = inner_product(&eq_r_fold, &tilde_rv_A);
        let tilde_rv_B_at_r = inner_product(&eq_r_fold, &tilde_rv_B);
        let tilde_rv_C_at_r = inner_product(&eq_r_fold, &tilde_rv_C);

        // Next, engage in SHOUT protocol for read checking
        let mut lookup_table_fold = tilde_val.clone();
        let mut tilde_ra_fold_A = tilde_ra_A.clone();
        let mut tilde_ra_fold_B = tilde_ra_B.clone();
        let mut tilde_ra_fold_C = tilde_ra_C.clone();

        let mut r_address = Vec::with_capacity(log_k);
        let mut r_cycle = Vec::with_capacity(log_t);

        // first log(K) rounds
        let mut claim_batched = 
            batching_scalars[0] * tilde_rv_A_at_r + 
            batching_scalars[1] * tilde_rv_B_at_r + 
            batching_scalars[2] * tilde_rv_C_at_r;

        for i in 0..log_k {
            // write round msgs to transcript
            let g_A = SHOUTReadCheck::round_message_k_variables(&eq_r_fold, &tilde_ra_fold_A, &lookup_table_fold);
            let g_B = SHOUTReadCheck::round_message_k_variables(&eq_r_fold, &tilde_ra_fold_B, &lookup_table_fold);
            let g_C = SHOUTReadCheck::round_message_k_variables(&eq_r_fold, &tilde_ra_fold_C, &lookup_table_fold);

            let g_batched = [
                batching_scalars[0]*g_A[0] + batching_scalars[1]*g_B[0] + batching_scalars[2]*g_C[0],
                batching_scalars[0]*g_A[1] + batching_scalars[1]*g_B[1] + batching_scalars[2]*g_C[1],
                batching_scalars[0]*g_A[2] + batching_scalars[1]*g_B[2] + batching_scalars[2]*g_C[2],
            ];

            // sample challenge
            r_address.push(F::random(&mut rng));

            // check round msg consistency
            claim_batched = check_round_msg_consistency_quadratic(&g_batched, claim_batched, r_address[i]);

            fold_mle_low_to_high(&mut lookup_table_fold, r_address[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold_A, r_address[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold_B, r_address[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold_C, r_address[i]);
        }
        for i in 0..log_t {
            // write round msgs to transcript
            let g_A = SHOUTReadCheck::round_message_j_variables(&eq_r_fold, &tilde_ra_fold_A, &lookup_table_fold);
            let g_B = SHOUTReadCheck::round_message_j_variables(&eq_r_fold, &tilde_ra_fold_B, &lookup_table_fold);
            let g_C = SHOUTReadCheck::round_message_j_variables(&eq_r_fold, &tilde_ra_fold_C, &lookup_table_fold);

            let g_batched = [
                batching_scalars[0]*g_A[0] + batching_scalars[1]*g_B[0] + batching_scalars[2]*g_C[0],
                batching_scalars[0]*g_A[1] + batching_scalars[1]*g_B[1] + batching_scalars[2]*g_C[1],
                batching_scalars[0]*g_A[2] + batching_scalars[1]*g_B[2] + batching_scalars[2]*g_C[2],
            ];

            // sample challenge
            r_cycle.push(F::random(&mut rng));

            // check round msg consistency
            claim_batched = check_round_msg_consistency_quadratic(&g_batched, claim_batched, r_cycle[i]);

            fold_mle_low_to_high(&mut eq_r_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold_A, r_cycle[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold_B, r_cycle[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold_C, r_cycle[i]);
        }

        // concatenate r_address and r_cycle
        let mut r_addres_cycle = r_address.clone();
        r_addres_cycle.extend(r_cycle.clone());

        let eq_r = tensor_expand(&r);
        let eq_r_addres_cycle = tensor_expand(&r_addres_cycle);
        let eq_r_cycle = tensor_expand(&r_cycle);
        let eq_r_address = tensor_expand(&r_address);

        let eq_r_at_r_cycle = inner_product(&eq_r, &eq_r_cycle);
        let tilde_ra_A_at_claim = inner_product(&tilde_ra_A, &eq_r_addres_cycle);
        let tilde_ra_B_at_claim = inner_product(&tilde_ra_B, &eq_r_addres_cycle);
        let tilde_ra_C_at_claim = inner_product(&tilde_ra_C, &eq_r_addres_cycle);
        let z_at_claim = inner_product(&tilde_val, &eq_r_address);

        // batched final assertion
        assert_eq!(claim_batched, eq_r_at_r_cycle * (
            batching_scalars[0] * tilde_ra_A_at_claim + 
            batching_scalars[1] * tilde_ra_B_at_claim + 
            batching_scalars[2] * tilde_ra_C_at_claim
        ) * z_at_claim);
    }

    #[test]
    fn test_shout_algebra() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_plonkish_circuit_valid::<F>();

        let tilde_val = circuit.z;

        let one_hot_matrix = circuit.A;
        let tilde_ra = flatten_matrix(&one_hot_matrix);

        let (k, t) = (one_hot_matrix[0].len(), one_hot_matrix.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);

        assert!(k.is_power_of_two());
        assert!(t.is_power_of_two());

        let tilde_rv = (0..t).map(
            |i| (0..k).fold(F::ZERO, |acc, j| acc + one_hot_matrix[i][j] * tilde_val[j])
        ).collect::<Vec<F>>();

        // evaluation point
        let r = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let mut eq_r_fold = tensor_expand(&r);

        let tilde_rv_at_r = inner_product(&eq_r_fold, &tilde_rv);

        // Next, engage in SHOUT protocol for read checking
        let mut lookup_table_fold = tilde_val.clone();
        let mut tilde_ra_fold = tilde_ra.clone();

        let mut r_address = Vec::with_capacity(log_k);
        let mut r_cycle = Vec::with_capacity(log_t);

        // first log(K) rounds
        let mut claim = tilde_rv_at_r;
        for i in 0..log_k {
            // write round msgs to transcript
            let g = SHOUTReadCheck::round_message_k_variables(&eq_r_fold, &tilde_ra_fold, &lookup_table_fold);
            // transcript.write_field_vec(&g_A);

            // sample challenge
            // r_address.push(transcript.sample_field_vector(1)[0]);
            let r = F::random(&mut rng);
            r_address.push(r);

            // check round msg consistency
            claim = check_round_msg_consistency_quadratic(&g, claim, r_address[i]);

            fold_mle_low_to_high(&mut lookup_table_fold, r_address[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold, r_address[i]);
        }
        for i in 0..log_t {
            // write round msgs to transcript
            let g = SHOUTReadCheck::round_message_j_variables(&eq_r_fold, &tilde_ra_fold, &lookup_table_fold);
            // transcript.write_field_vec(&g_A);

            // sample challenge
            // r_cycle.push(transcript.sample_field_vector(1)[0]);
            let r = F::random(&mut rng);
            r_cycle.push(r);

            // check round msg consistency
            claim = check_round_msg_consistency_quadratic(&g, claim, r_cycle[i]);

            fold_mle_low_to_high(&mut eq_r_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut tilde_ra_fold, r_cycle[i]);
        }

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

        assert_eq!(claim, eq_r_at_r_cycle * tilde_ra_at_claim * z_at_claim);
    }

    // d=1
    #[allow(non_snake_case)]
    #[test]
    fn test_address_polynomials() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_plonkish_circuit_valid::<F>();

        let lookup_table = circuit.z;

        let (A, B, C) = (circuit.A, circuit.B, circuit.C);

        let (m, n) = (A.len(), A[0].len()); // num constraints, num witness elms + io
        let s = m.ilog2() as usize;

        // z_A, z_B, z_C are mle of Az, Bz, Cz
        let z_A = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + A[i][j] * lookup_table[j])).collect::<Vec<F>>();
        let z_B = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + B[i][j] * lookup_table[j])).collect::<Vec<F>>();
        let z_C = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + C[i][j] * lookup_table[j])).collect::<Vec<F>>();
            
        // these are the random challenges sampled by the verifier for the speedy spartan sumcheck
        let r = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_r = tensor_expand(&r);

        let (vA, vB, vC) = (inner_product(&eq_r, &z_A), inner_product(&eq_r, &z_B), inner_product(&eq_r, &z_C));
        let (addr_A, addr_B, addr_C) = (flatten_matrix(&A), flatten_matrix(&B), flatten_matrix(&C));

        // sumcheck on vM = eq(r, j) * addr_M(k, j) * z(k) for M in {A,B,C}
        // Test that the sumcheck algebra works...
        let (mut rhsA, mut rhsB, mut rhsC) = (F::ZERO, F::ZERO, F::ZERO);
        for j in 0..m {
            for k in 0..n {
                rhsA += eq_r[j] * addr_A[j*n + k] * lookup_table[k];
                rhsB += eq_r[j] * addr_B[j*n + k] * lookup_table[k];
                rhsC += eq_r[j] * addr_C[j*n + k] * lookup_table[k];
            }
        }
        assert_eq!(vA, rhsA);
        assert_eq!(vB, rhsB);
        assert_eq!(vC, rhsC);
    }
}