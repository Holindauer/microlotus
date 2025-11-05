use crate::{
    field::field::Field,
    core::{utils::{fold_mle_low_to_high, tensor_expand, Error}, transcript::{ProverTranscript, VerifierTranscript}},
    sumcheck::sumcheck::{check_round_msg_consistency_quadratic, check_round_msg_consistency_deg_generic},
};

/// Shout prover for general d
#[allow(non_snake_case)]
pub struct ShoutReadCheckGeneralD<F: Field> {
    pub eval_claim: F,
    pub val: Vec<F>,
    pub addr_M_d: Vec<Vec<F>>,
    pub eq_r_cycle: Vec<F>,
    pub log_k: usize,
    pub log_t: usize,
    pub d: usize,
}

#[allow(non_snake_case)]
impl <F: Field> ShoutReadCheckGeneralD<F> {
    /// Assumes a commitment has already been made to the address polynomials.
    pub fn new(
        val: Vec<F>, addr_M_d: Vec<Vec<F>>, 
        eval_claim: F, r_cycle: Vec<F>,
        log_k: usize, log_t: usize, d: usize,
    ) -> Self {
        Self { eval_claim, val, addr_M_d, eq_r_cycle: tensor_expand(&r_cycle), log_k, log_t, d }
    }

    /// prove SHOUT w/ general d
    pub fn prove_non_interactive(self, transcript: &mut ProverTranscript<F>) -> Result<(F, Vec<F>, Vec<F>), Error> {

        // polynomials to fold
        let (mut fold_val, mut fold_addr_M_d, mut fold_eq_r_cycle) = 
            (self.val, self.addr_M_d, self.eq_r_cycle);

        // set initial sumcheck claim
        let mut claim = self.eval_claim;

        // holds challenges sampled across sumcheck rounds
        let mut r_address = Vec::with_capacity(self.log_k);     // first log_k rounds
        let mut r_cycle_prime = Vec::with_capacity(self.log_t); // final log_t rounds

        // first log_k rounds: quadratic messages
        for i in 0..self.log_k {
            // compute round msg, write to transcript
            let g = Self::round_message_k_variables_round(&fold_eq_r_cycle, &fold_addr_M_d, &fold_val, i, self.d, self.log_k);
            transcript.write_field_vec(&g);

            // sample challenge, determine next round claim. Determining the next round claim
            // is more of a sanity check, not strictly necessary on the prover side.
            r_address.push(transcript.sample_field_vector(1)[0]);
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
            let bits_per_chunk = self.log_k / self.d;
            let b = self.d - 1 - (i / bits_per_chunk);

            // Now that we have selected the correct address polynomial, we must also fold it at
            // the correct variable position, which in this case is always 0.
            let fold_position_in_chunk = 0;
            fold_chunk_by_bit(&mut fold_addr_M_d[b], fold_position_in_chunk, r_address[i]);
        }

        // final log_t rounds: deg-(d+1) messages
        for j in 0..self.log_t {
            // compute round msg, write to transcript
            let g = Self::round_message_t_variables_generic(&fold_eq_r_cycle, &fold_addr_M_d, fold_val[0]);
            transcript.write_field_vec(&g);

            // sample challenge, determine next round claim. Determining the next round claim
            // is more of a sanity check, not strictly necessary on the prover side.
            r_cycle_prime.push(transcript.sample_field_vector(1)[0]);
            claim = check_round_msg_consistency_deg_generic(&g, claim, r_cycle_prime[j]);

            // folding for the final log_t rounds is more straightforward that the first log_k rounds.
            // This is becasue we have already dealt with the tricky indexing/selection logic in the 
            // first log_k rounds, collapsing all of the k_i variables via interpolation. This does mean 
            // that the degree of the folded polynomials now is larger, which is why we determine the 
            // number of lagrange coefficients necessary based on the d parameter.
            for i in 0..self.d { fold_mle_low_to_high(&mut fold_addr_M_d[i], r_cycle_prime[j]); }
            fold_mle_low_to_high(&mut fold_eq_r_cycle, r_cycle_prime[j]);
        }

        Ok((claim, r_address, r_cycle_prime))
    }

    // Verifies the provers sumcheck proof. Openings must be proven on top of this to verify the sumcheck reduction.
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

    /// Computes the round message for the first log_k rounds of SHOUT.
    /// 
    /// The logic here is more complicated than in a standard sumcheck round message computation
    /// because in the SHOUT general d case, there are d address polynomials and across the first
    /// log_k rounds, a specific address polynomial is folded per round. The log_k challenges are
    /// split into d chunks whereby each of the d address polynomials are folded at their specific
    /// challenge points before the next round polynomial is folded for its chunks.
    /// 
    /// Conceptually, this function looks at which address bits have already been folded,
    /// isolates the current bit to bind, and determines how the remaining bits influence
    /// the output of the polynomial. 
    pub fn round_message_k_variables_round(
        eq_r: &[F],
        addr_M_d: &Vec<Vec<F>>,
        z_cur: &[F],
        i_round: usize,
        d: usize,
        d_log_k: usize,
    ) -> [F; 3] {
        debug_assert_eq!(addr_M_d.len(), d);
        let two = F::ONE + F::ONE;

        // eq_r isn’t changing during these rounds — it represents the Eq polynomial
        // for the cycle variables (which we’re not touching yet).
        let t = eq_r.len();

        // Figure out which chunk of the address bits we’re working in.
        // Each chunk handles multiple address bits, so we first find
        // the chunk index (b) and which bit within that chunk we’re at.
        let bits_per_chunk = d_log_k / d;            // number of bits per chunk
        let b = d - 1 - (i_round / bits_per_chunk);  // index of the chunk
        let within = i_round % bits_per_chunk;       // index of the bit that was folded 
        let radix = 1 << bits_per_chunk;             // radix of the chunk (related to d-dimension one hot matrix construction)

        // The row width is how many entries the chunk currently has per cycle j.
        // It halves every time a bit in that chunk is folded.
        let row_len = |b: usize| addr_M_d[b].len() / t;
        let current_chunk_width = row_len(b);
        let expected_width = radix >> within;
        debug_assert_eq!(current_chunk_width, expected_width);

        // z_cur represents the part of the Val polynomial that still depends
        // on unfixed bits. As we go through rounds, its length halves each time.
        debug_assert_eq!(z_cur.len(), 1usize << (d_log_k - i_round));

        // helper func to map a global bit index (i_round) to its chunk.
        let chunk_of = |phys: usize| d - 1 - (phys / bits_per_chunk);

        // lagrange coefficient accumulators comprising the round msg
        let (mut g0, mut g1, mut g2) = (F::ZERO, F::ZERO, F::ZERO);

        // iterate j across the t cycles, forming g0, g1, g2.
        for j in 0..t {
            // eq_r(j) is fixed across the j iter for the first log_k rounds
            let eq_r_j = eq_r[j];

            // build the product of address terms that have already been completely folded 
            // (i.e. all bits in that chunk are bound).
            let mut address_product_fixed = F::ONE;
            for b_idx in 0..d {
                let chunk_start_bit = (d - 1 - b_idx) * bits_per_chunk;
                if chunk_start_bit < i_round {

                    // This chunk has had at least some of its bits bound already.
                    let bits_bound_in_chunk = (i_round - chunk_start_bit).min(bits_per_chunk);
                    let current_width = addr_M_d[b_idx].len() / t;

                    if bits_bound_in_chunk == bits_per_chunk {
                        // That means this chunk is fully folded — it’s collapsed to
                        // just one value per row, so we multiply it into w.
                        debug_assert_eq!(current_width, 1);
                        address_product_fixed *= addr_M_d[b_idx][j];
                    }
                    // skip current chunk here, as it is partially folded and are dealt with in the below loop.
                }
            }

            // retrieve the row of the current chunk for the cycle j. 
            let row = &addr_M_d[b][j * current_chunk_width .. (j + 1) * current_chunk_width];

            // seperately accumulate the values where the lsb is 0/1
            let (address_unfixed_0, address_unfixed_1) = split_row_by_bit_and_accumulate(row, 0);

            // this loop accounts for the remaining unfixed/unfolded bits in the chunk
            let mut idx_rest = 0usize;
            let mut shift = 0usize;
            for phys in (i_round + 1)..d_log_k {
                let b_rest = chunk_of(phys);
                let chunk_width_rest = row_len(b_rest);
                let row_rest = &addr_M_d[b_rest][j * chunk_width_rest .. (j + 1) * chunk_width_rest];

                // If this future bit lives in the same chunk as our current bit,
                // we need to adjust its position since folding shrinks the chunk.
                let w_orig = phys % bits_per_chunk;
                let pos_in_current = if b_rest == b {
                    debug_assert!(w_orig > within);
                    w_orig - within
                } else {
                    w_orig
                };

                // Each row entry is like a one-hot vector; if the upper half (hi)
                // is nonzero, it means that bit is “1” in this configuration.
                let (_lo, hi) = split_row_by_bit_and_accumulate(row_rest, pos_in_current);
                let bit = if hi != F::ZERO { 1 } else { 0 };
                idx_rest |= bit << shift;
                shift += 1;
            }

            // Use that index to get the relevant z values for the two
            // current-bit settings (0 and 1). These represent the “rest of the world”
            // beyond this bit, holding everything else fixed.
            let z0 = z_cur[(idx_rest << 1) | 0];
            let z1 = z_cur[(idx_rest << 1) | 1];

            // g0/g1 is the overall sum when lsb is 0/1
            // the inner multiplicative term incorporates both the fixed and unfixed portions 
            // of the address polynomial product into the full address product. As well as the 
            // other mutliplicative terms of the full argument.
            g0 += eq_r_j * (address_product_fixed * address_unfixed_0) * z0;
            g1 += eq_r_j * (address_product_fixed * address_unfixed_1) * z1;

            // here we do the same as above, but interpolated the values at g2
            let z2 = z0 + two * (z1 - z0);
            let address_unfixed_2 = address_unfixed_0 + two * (address_unfixed_1 - address_unfixed_0);
            g2 += eq_r_j * address_product_fixed * address_unfixed_2 * z2;
        }

        [g0, g1, g2]
    }

    /// Computes round message for the final log_t rounds. Determines the number of lagrange coefficients 
    /// necessary based on the d parameter. The round message needs d+2 evaluations to interpolate the product 
    /// within the shout sumcheck argument.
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

            let (e0, e1) = (eq_r[j0], eq_r[j1]);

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

/// seperately accumulates the values of a row whereby the lsb is 0/1.
fn split_row_by_bit_and_accumulate<F: Field>(row: &[F], within: usize) -> (F, F) {
    let stride = 1usize << within;
    let block  = stride << 1;
    let mut s0 = F::ZERO;
    let mut s1 = F::ZERO;
    for base in (0..row.len()).step_by(block) {
        for u in 0..stride {
            s0 = s0 + row[base + u];
            s1 = s1 + row[base + u + stride];
        }
    }
    (s0, s1)
}


fn fold_chunk_by_bit<F: Field>(v: &mut Vec<F>, within: usize, r: F) {
    let stride = 1usize << within;
    let block  = stride << 1;
    let one_minus_r = F::ONE - r;
    let mut out = vec![F::ZERO; v.len() / 2];
    let mut k = 0;
    for base in (0..v.len()).step_by(block) {
        for u in 0..stride {
            out[k] = one_minus_r * v[base + u] + r * v[base + u + stride];
            k += 1;
        }
    }
    *v = out;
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
        let shout = ShoutReadCheckGeneralD::new(val.clone(), addr_M_d.clone(), vM, r_cycle.clone(), log_k, log_t, d);
        let mut prover_transcript = ProverTranscript::<F>::new(0u64);
        let (claim_p, r_addr_p, r_cyc_p) = shout.prove_non_interactive(&mut prover_transcript).unwrap();

        // Verify
        let mut verifier_transcript = prover_transcript.to_verifier();
        let (claim_v, r_addr_v, r_cyc_v) = ShoutReadCheckGeneralD::verify_non_interactive(vM, log_k, log_t, &mut verifier_transcript).unwrap();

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
        let bits_per = log_k / d;

        let val_at_r_address = {
            let mut val_fold = val.clone();
            for i in 0..log_k { fold_mle_low_to_high(&mut val_fold, r_address[i]); }
            val_fold[0]
        };

        let mut rae_prod = F::ONE;
        for b_idx in 0..d {
            // Map chunk index (MSB-first) to physical bits (LSB-first)
            // Chunk b_idx (MSB-first) corresponds to bits [(d-1-b_idx)*bits_per .. (d-b_idx)*bits_per]
            let chunk_start_bit = (d - 1 - b_idx) * bits_per;
            let mut rae_i_fold = addr_M_d[b_idx].clone();
            // Fold with all r_address values for this chunk's bits using fold_chunk_by_bit
            // (to match the K-phase folding)
            for bit_offset in 0..bits_per {
                let phys_bit = chunk_start_bit + bit_offset;
                fold_chunk_by_bit(&mut rae_i_fold, 0, r_address[phys_bit]);
            }
            // Then fold with r_cycle_prime values using fold_mle_low_to_high (to match the T-phase)
            for &r in r_cycle_prime { fold_mle_low_to_high(&mut rae_i_fold, r); }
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

    #[test] 
    fn test_shout_log_k_equals_4_with_d_eq_log_k_non_interactive_valid() { 
        let circuit = example_circuit_log_k_4_valid::<F, K>();
        let d = circuit.z.len().ilog2() as usize;
        run_shout_general_d_non_interactive(circuit, d, true); 
    }

    #[test] 
    fn test_shout_log_k_equals_4_with_d_le_log_k_non_interactive_valid() { 
        let circuit = example_circuit_log_k_4_valid::<F, K>();
        let d = 2;
        let log_k = circuit.z.len().ilog2() as usize;
        assert_eq!(log_k % d, 0);
        run_shout_general_d_non_interactive(circuit, d, true); 
    }

    #[test] 
    fn test_shout_log_k_equals_4_with_d_eq_1_non_interactive_valid() { 
        let circuit = example_circuit_log_k_4_valid::<F, K>();
        let d = 1;
        let log_k = circuit.z.len().ilog2() as usize;
        assert_eq!(log_k % d, 0);
        run_shout_general_d_non_interactive(circuit, d, true); 
    }

    #[test] 
    fn test_shout_log_k_equals_8_with_d_eq_log_k_non_interactive_valid() { 
        let circuit = example_circuit_log_k_8_valid::<F, K>();
        let d = circuit.z.len().ilog2() as usize;
        run_shout_general_d_non_interactive(circuit, d, true); 
    }

    #[test] 
    fn test_shout_log_k_equals_8_with_d_le_log_k_non_interactive_valid() { 
        let circuit = example_circuit_log_k_8_valid::<F, K>();
        let d = 2;
        let log_k = circuit.z.len().ilog2() as usize;
        assert_eq!(log_k % d, 0);
        run_shout_general_d_non_interactive(circuit, d, true); 
    }

    #[test] 
    fn test_shout_log_k_equals_8_with_d_eq_1_non_interactive_valid() { 
        let circuit = example_circuit_log_k_8_valid::<F, K>();
        let d = 1;
        let log_k = circuit.z.len().ilog2() as usize;
        assert_eq!(log_k % d, 0);
        run_shout_general_d_non_interactive(circuit, d, true); 
    }

    #[test] 
    #[should_panic] 
    fn test_shout_log_k_equals_4_with_d_eq_log_k_non_interactive_invalid() { 
        let circuit = example_circuit_log_k_4_valid::<F, K>();
        let d = circuit.z.len().ilog2() as usize;
        run_shout_general_d_non_interactive(circuit, d, false); 
    }

    #[test] 
    #[should_panic]
    fn test_shout_log_k_equals_4_with_d_le_log_k_non_interactive_invalid() { 
        let circuit = example_circuit_log_k_4_valid::<F, K>();
        let d = 2;
        let log_k = circuit.z.len().ilog2() as usize;
        assert_eq!(log_k % d, 0);
        run_shout_general_d_non_interactive(circuit, d, false); 
    }

    #[test] 
    #[should_panic]
    fn test_shout_log_k_equals_4_with_d_eq_1_non_interactive_invalid() { 
        let circuit = example_circuit_log_k_4_valid::<F, K>();
        let d = 1;
        let log_k = circuit.z.len().ilog2() as usize;
        assert_eq!(log_k % d, 0);
        run_shout_general_d_non_interactive(circuit, d, false); 
    }
    
    #[test] 
    #[should_panic] 
    fn test_shout_log_k_equals_8_with_d_eq_log_k_non_interactive_invalid() { 
        let circuit = example_circuit_log_k_8_valid::<F, K>();
        let d = circuit.z.len().ilog2() as usize;
        run_shout_general_d_non_interactive(circuit, d, false); 
    }

    #[test] 
    #[should_panic] 
    fn test_shout_log_k_equals_8_with_d_le_log_k_non_interactive_invalid() { 
        let circuit = example_circuit_log_k_8_valid::<F, K>();
        let d = 2;
        let log_k = circuit.z.len().ilog2() as usize;
        assert_eq!(log_k % d, 0);
        run_shout_general_d_non_interactive(circuit, d, false); 
    }

    #[test] 
    #[should_panic] 
    fn test_shout_log_k_equals_8_with_d_eq_1_non_interactive_invalid() { 
        let circuit = example_circuit_log_k_8_valid::<F, K>();
        let d = 1;
        let log_k = circuit.z.len().ilog2() as usize;
        assert_eq!(log_k % d, 0);
        run_shout_general_d_non_interactive(circuit, d, false); 
    }
}
