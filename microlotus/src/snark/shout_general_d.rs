use crate::{
    field::field::Field,
    core::{utils::{fold_mle_low_to_high, tensor_expand, Error}, transcript::{ProverTranscript, VerifierTranscript}},
    sumcheck::sumcheck::{check_round_msg_consistency_quadratic, check_round_msg_consistency_deg_generic},
};

// Shout Read Check Prover for d=log_k
#[allow(non_snake_case)]
pub struct ShoutReadCheckDlogK<F: Field> {
    pub eval_claim: F,
    pub val: Vec<F>,
    pub addr_M_d: Vec<Vec<F>>,
    pub eq_r_cycle: Vec<F>,
    pub log_k: usize,
    pub log_t: usize,
    pub d: usize,
}

#[allow(non_snake_case)]
impl <F: Field> ShoutReadCheckDlogK<F> {
    /// Assumes a commitment has already been made to the address polynomials.
    pub fn new(
        val: Vec<F>, addr_M_d: Vec<Vec<F>>, eval_claim: F, r_cycle: Vec<F>,
        log_k: usize, log_t: usize, d: usize,
    ) -> Self {
        Self { eval_claim, val, addr_M_d, eq_r_cycle: tensor_expand(&r_cycle), log_k, log_t, d }
    }

    /// Prover: produce K+T round messages non-interactively, return final claim and challenges.
    pub fn prove_non_interactive(self, transcript: &mut ProverTranscript<F>) -> Result<(F, Vec<F>, Vec<F>), Error> {
        let mut fold_val = self.val;
        let mut fold_addr_M_d = self.addr_M_d;
        let mut fold_eq_r_cycle = self.eq_r_cycle;

        let mut claim = self.eval_claim;
        let mut r_address = Vec::with_capacity(self.log_k);
        let mut r_cycle_prime = Vec::with_capacity(self.log_t);

        // K-phase: quadratic messages
        for i in 0..self.log_k {
            let g = Self::round_message_k_variables_round(&fold_eq_r_cycle, &fold_addr_M_d, &fold_val, i, self.d);
            transcript.write_field_vec(&g);

            r_address.push(transcript.sample_field_vector(1)[0]);
            claim = check_round_msg_consistency_quadratic(&g, claim, r_address[i]);

            fold_mle_low_to_high(&mut fold_val, r_address[i]);
            // MSB-first chunks: map physical LSB bit i -> chunk d-1-i
            fold_mle_low_to_high(&mut fold_addr_M_d[self.d - 1 - i], r_address[i]);
        }

        // T-phase: deg-(d+1) messages
        for j in 0..self.log_t {
            let g = Self::round_message_t_variables_generic(&fold_eq_r_cycle, &fold_addr_M_d, fold_val[0]);
            transcript.write_field_vec(&g);

            r_cycle_prime.push(transcript.sample_field_vector(1)[0]);
            claim = check_round_msg_consistency_deg_generic(&g, claim, r_cycle_prime[j]);

            for i in 0..self.d { fold_mle_low_to_high(&mut fold_addr_M_d[i], r_cycle_prime[j]); }
            fold_mle_low_to_high(&mut fold_eq_r_cycle, r_cycle_prime[j]);
        }

        Ok((claim, r_address, r_cycle_prime))
    }

    /// Verifier: re-derive challenges and check the sequence of K+T messages.
    pub fn verify_non_interactive(eval_claim: F, log_k: usize, log_t: usize, transcript: &mut VerifierTranscript<F>) -> Result<(F, Vec<F>, Vec<F>), Error> {
        let mut r_address = Vec::with_capacity(log_k);
        let mut r_cycle_prime = Vec::with_capacity(log_t);
        let mut claim = eval_claim;

        for _ in 0..log_k {
            let round_msg = transcript.read_field_vec();
            r_address.push(transcript.sample_field_vector(1)[0]);
            claim = check_round_msg_consistency_quadratic(&round_msg, claim, *r_address.last().unwrap());
        }
        for _ in 0..log_t {
            let round_msg = transcript.read_field_vec();
            r_cycle_prime.push(transcript.sample_field_vector(1)[0]);
            claim = check_round_msg_consistency_deg_generic(&round_msg, claim, *r_cycle_prime.last().unwrap());
        }

        Ok((claim, r_address, r_cycle_prime))
    }

    pub fn round_message_k_variables_round(eq_r: &[F], addr_M_d: &Vec<Vec<F>>, z_cur: &[F], i_round: usize, d: usize) -> [F; 3] {
        debug_assert_eq!(addr_M_d.len(), d);

        let t = eq_r.len();
        let two = F::ONE + F::ONE;

        let row_len = |b: usize| addr_M_d[b].len() / t; // row length for a chunk b
        let chunk_of = |phys: usize| d - 1 - phys;      // map physical bit (LSB-first) to MSB-first chunk index

        let cur_chunk = chunk_of(i_round);
        debug_assert_eq!(row_len(cur_chunk), 2, "current chunk must be width 2");
        debug_assert_eq!(z_cur.len(), 1usize << (d - i_round), "z_cur length must be 2^(d - i_round)");

        let (mut g0, mut g1, mut g2) = (F::ZERO, F::ZERO, F::ZERO);
        for j in 0..t {
            let e = eq_r[j];

            // product of already-bound bits (folded into width-1 rows)
            let mut w = F::ONE;
            for phys in 0..i_round {
                let b = chunk_of(phys);
                w = w * addr_M_d[b][j];
            }

            // current bit: take a0/a1 from the width-2 row
            let row_cur = &addr_M_d[cur_chunk][j * 2 .. j * 2 + 2];
            let a0 = row_cur[0];
            let a1 = row_cur[1];

            // suffix index (LSB-first) over remaining physical bits (excluding current)
            let mut idx_rest: usize = 0;
            let mut shift: usize = 0;
            for phys in i_round+1 .. d {
                let b = chunk_of(phys);
                let r = &addr_M_d[b][j * 2 .. j * 2 + 2];
                let bit = if r[1] != F::ZERO { 1usize } else { 0usize };
                idx_rest |= bit << shift;
                shift += 1;
            }

            // current bit at shift 0
            let idx0 = (idx_rest << 1) | 0;
            let idx1 = (idx_rest << 1) | 1;
            let z0 = z_cur[idx0];
            let z1 = z_cur[idx1];

            g0 = g0 + e * w * a0 * z0;
            g1 = g1 + e * w * a1 * z1;

            // multilinear extension at 2 (quadratic)
            let a2 = a0 + two * (a1 - a0);
            let z2 = z0 + two * (z1 - z0);
            g2 = g2 + e * w * a2 * z2;
        }

        [g0, g1, g2]
    }

    /// Computes round message for the final log_t rounds.
    /// Determines the number of lagrange coefficients necessary based on the d parameter.
    /// The round message needs d+2 evaluations to interpolate the product within the shout
    /// argument.
    pub fn round_message_t_variables_generic(
        eq_r: &[F],
        rae_chunks: &Vec<Vec<F>>,
        val_raddr: F,
    ) -> Vec<F> {
        let n = eq_r.len();
        for c in rae_chunks { debug_assert_eq!(c.len(), n); }

        // determine the number of evaluations needed to interpolate the round msg
        let d = rae_chunks.len();
        let n_evaluations_needed = d + 2; 

        // Precompute integer field elements 0..m-1
        let mut xs = Vec::with_capacity(n_evaluations_needed);
        let mut x = F::ZERO;
        for _ in 0..n_evaluations_needed { xs.push(x); x = x + F::ONE; }

        let mut g = vec![F::ZERO; n_evaluations_needed];

        let combo = |a0: F, a1: F, x: F| -> F { a0 + (a1 - a0) * x };

        for base in (0..n).step_by(2) {
            let j0 = base;
            let j1 = base + 1;

            let e0 = eq_r[j0];
            let e1 = eq_r[j1];

            for (k, &x) in xs.iter().enumerate() {
                // eq interpolation at x
                let mut prod = combo(e0, e1, x);

                // Multiply d RAE_i interpolations at x into the product of the shout argument
                for rae in rae_chunks.iter() {
                    prod = prod * combo(rae[j0], rae[j1], x);
                }

                // accumulate
                g[k] = g[k] + val_raddr * prod;
            }
        }
        g
    }
}

#[allow(non_snake_case)]
#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        compiler::circuit::{Circuit, example_circuit_log_k_4_valid, example_circuit_log_k_8_valid},
        core::utils::{fold_mle_low_to_high, d_dim_one_hot_matrix, flatten_matrix, tensor_expand, inner_product},
    };

    type F = FermatPrimeField;
    type K = FermatTower<FermatPrimeField>;

    fn run_shout_general_d_non_interactive(c: Circuit<F, K>, d: usize,valid_claim: bool) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let M = c.A;
        let val = c.z;
        let raw = c.raw_addresses_A;

        let (k, t) = (M[0].len(), M.len());
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);

        // r_cycle and eval claim
        let r_cycle = (0..log_t).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_r_cycle = tensor_expand(&r_cycle);
        let rv = (0..t).map(|i| val[raw[i] as usize]).collect::<Vec<F>>();
        let vM = if valid_claim { inner_product(&eq_r_cycle, &rv) } else { inner_product(&eq_r_cycle, &rv) + F::ONE };

        // d-chunked address polynomials
        let M_d = d_dim_one_hot_matrix::<F>(&raw, k, d);
        let addr_M_d = (0..d).map(|i| flatten_matrix(&M_d[i])).collect::<Vec<Vec<F>>>();

        // Prove
        let shout = ShoutReadCheckDlogK::new(val.clone(), addr_M_d.clone(), vM, r_cycle.clone(), log_k, log_t, d);
        let mut prover_transcript = ProverTranscript::<F>::new(0u64);
        let (claim_p, r_addr_p, r_cyc_p) = shout.prove_non_interactive(&mut prover_transcript).unwrap();

        // Verify
        let mut verifier_transcript = prover_transcript.to_verifier();
        let (claim_v, r_addr_v, r_cyc_v) = ShoutReadCheckDlogK::verify_non_interactive(vM, log_k, log_t, &mut verifier_transcript).unwrap();

        assert_eq!(claim_p, claim_v);
        assert_eq!(r_addr_p, r_addr_v);
        assert_eq!(r_cyc_p, r_cyc_v);

        // Optional: reconstruct final claim from openings (same strategy as other tests)
        validate_openings_d_log_k(
            claim_v, &val, &addr_M_d, &r_cycle, &r_cyc_v, &r_addr_v, log_k, log_t, d
        );
    }

    fn validate_openings_d_log_k(
        final_sumcheck_claim: F,
        val: &Vec<F>, addr_M_d: &Vec<Vec<F>>,
        r_cycle: &Vec<F>, r_cycle_prime: &Vec<F>, r_address: &Vec<F>,
        log_k: usize, log_t: usize, d: usize,
    ) {
        assert_eq!(log_k % d, 0);
        assert_eq!(log_k, d);

        let val_at_r_address = {
            let mut val_fold = val.clone();
            for i in 0..log_k { fold_mle_low_to_high(&mut val_fold, r_address[i]); }
            val_fold[0]
        };

        let mut rae_prod = F::ONE;
        for i in 0..d {
            let b = d - 1 - i; // mapped chunk for phys bit i
            let mut rae_i_fold = addr_M_d[b].clone();
            let mut eval_point = Vec::with_capacity(1 + log_t);
            eval_point.push(r_address[i]);
            eval_point.extend(r_cycle_prime.iter().copied());
            for &r in &eval_point { fold_mle_low_to_high(&mut rae_i_fold, r); }
            rae_prod = rae_prod * rae_i_fold[0];
        }

        let eq_r_cycle_opening = {
            let mut v = tensor_expand(&r_cycle);
            for &r in r_cycle_prime { fold_mle_low_to_high(&mut v, r); }
            v[0]
        };

        let opening_check = val_at_r_address * rae_prod * eq_r_cycle_opening;
        assert_eq!(opening_check, final_sumcheck_claim);
    }

    #[test] fn test_shout_log_k_equals_4_with_d_equals_log_k_non_interactive_valid() { 
        let circuit = example_circuit_log_k_4_valid::<F, K>();
        let d = circuit.z.len().ilog2() as usize;
        run_shout_general_d_non_interactive(circuit, d, true); 
    }

    #[test] 
    #[should_panic] 
    fn test_shout_log_k_equals_4_with_d_equals_log_k_non_interactive_invalid() { 
        let circuit = example_circuit_log_k_4_valid::<F, K>();
        let d = circuit.z.len().ilog2() as usize;
        run_shout_general_d_non_interactive(circuit, d, false); 
    }

    #[test] fn test_shout_log_k_equals_8_with_d_equals_log_k_non_interactive_valid() { 
        let circuit = example_circuit_log_k_8_valid::<F, K>();
        let d = circuit.z.len().ilog2() as usize;
        run_shout_general_d_non_interactive(circuit, d, true); 
    }
    
    #[test] 
    #[should_panic] 
    fn test_shout_log_k_equals_8_with_d_equals_log_k_non_interactive_invalid() { 
        let circuit = example_circuit_log_k_8_valid::<F, K>();
        let d = circuit.z.len().ilog2() as usize;
        run_shout_general_d_non_interactive(circuit, d, false); 
    }
}
