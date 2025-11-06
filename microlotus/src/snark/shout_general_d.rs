use crate::{
    field::field::Field,
    core::{utils::{fold_mle_low_to_high, tensor_expand, Error, lerp}, transcript::{ProverTranscript, VerifierTranscript}},
    sumcheck::sumcheck::{check_round_msg_consistency_quadratic, check_round_msg_consistency_deg_generic},
    profile,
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
    pub fn new(val: Vec<F>, addr_M_d: Vec<Vec<F>>, eval_claim: F, r_cycle: Vec<F>, log_k: usize, log_t: usize, d: usize) -> Self {
        Self { eval_claim, val, addr_M_d, eq_r_cycle: tensor_expand(&r_cycle), log_k, log_t, d }
    }

    /// prove SHOUT w/ general d
    pub fn prove_non_interactive(self, transcript: &mut ProverTranscript<F>) -> Result<(F, Vec<F>, Vec<F>), Error> {
        profile!("ShoutReadCheckGeneralD::prove_non_interactive");
        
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
            let g = Self::round_message_k_variables(&fold_eq_r_cycle, &fold_addr_M_d, &fold_val, i, self.d, self.log_k);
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
            let g = Self::round_message_j_variables(&fold_eq_r_cycle, &fold_addr_M_d, fold_val[0]);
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
        profile!("ShoutReadCheckGeneralD::verify_non_interactive");
        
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
    /// The logic here is more complicated than in a more standard sumcheck round message due to the 
    /// product of d address polynomials within the argument. At each of the log_k rounds, one of the d
    /// address polynomials is folded. The challenges are split into d chunks, whereby each address poly
    /// corresponds to one of these chunks, and must be have each of the challenges within the chunk
    /// folded into it prior to the folding of the next address poly.
    /// 
    /// This complicates the round msg computation because at certain rounds, some of the addres polynomials
    /// still have k_i variables remaining free, whereas others have already been completely folded. This
    /// is handled in the logic below by first accumulating the product of the address polynomials which have
    /// been completely folded. Then, for the unfolded address polynomials, it accumulates over the remaining
    /// k_i variables before incorporating both of these quantities into the lagrange coefficients of the 
    /// univariate round message. This is loosely the sparse dense sumcheck technique from lasso.
    pub fn round_message_k_variables(eq_r: &[F], addr_M_d: &Vec<Vec<F>>, z: &[F], round_index: usize, d: usize, log_k: usize) -> [F; 3] {
        profile!("ShoutReadCheckGeneralD::round_message_k_variables");
        
        debug_assert_eq!(addr_M_d.len(), d);
        let two = F::ONE + F::ONE;

        // eq_r isn’t changing during these rounds it represents the Eq polynomial
        // for the cycle variables (which we’re not touching yet).
        let t = eq_r.len();

        // Determine which challenge chunk we are in based on the current round index,
        // as well as which index within the challenge chunk we are at.
        let elements_per_challenge_chunk = log_k / d;              
        let challenge_chunk_idx = d - 1 - (round_index / elements_per_challenge_chunk); 
        let index_within_challenge_chunk = round_index % elements_per_challenge_chunk;

        // The row width is how many entries the chunk currently has per cycle j.
        // It halves every time a bit in that chunk is folded.
        let row_len = |challenge_chunk_idx: usize| addr_M_d[challenge_chunk_idx].len() / t;
        let current_chunk_width = row_len(challenge_chunk_idx);

        // helper func to map the round index to the current chunk
        let chunk_of = |phys: usize| d - 1 - (phys / elements_per_challenge_chunk);

        // lagrange coefficient accumulators comprising the round msg
        let (mut g0, mut g1, mut g2) = (F::ZERO, F::ZERO, F::ZERO);
        for j in 0..t {

            // eq_r(j) is fixed across the j iter for the first log_k rounds
            let eq_r_j = eq_r[j];

            // Here we accumulate the product of the address polynomials which have already been 
            // completely folded w/ the remaining variables fixed at the current j index. The 
            // unfolded variables are handled in the downstream loop.
            let mut address_product_fixed = F::ONE;
            for b_idx in 0..d {
                let chunk_start_index = (d - 1 - b_idx) * elements_per_challenge_chunk;

                // if the chunk start bit is less than the current round index, it means that the 
                // variables of this chunk have already been folded. Note that we do not branch if at
                // the current round index, because it may not have been completely folded yet, and 
                // still requires accumulation across the remaining k variables for this j point.
                if chunk_start_index < round_index {
                    // Here we determine how many variables have already been bound in the chunk.
                    let variables_bound_in_chunk = (round_index - chunk_start_index).min(elements_per_challenge_chunk);

                    // If we enter this branch, it means we have completely folded the k variables of this chunk
                    // and can accumulate its product into the address product as a constant.
                    if variables_bound_in_chunk == elements_per_challenge_chunk {
                        address_product_fixed *= addr_M_d[b_idx][j];
                    }
                }
            }

            // retrieve the row of the address polynomial corresponding to the current 
            // challenge chunk for this cycle j at the current round index.
            let address_row = &addr_M_d[challenge_chunk_idx][j * current_chunk_width .. (j + 1) * current_chunk_width];

            // accumulate the address poly for this challenge chunk where where the lsb is 0/1
            let (address_unfixed_0, address_unfixed_1) = split_row_by_bit_and_accumulate(address_row, 0);

            // Even though this outer loop iterates over the cycle rows j, we can still infer the k index of 
            // the dense mle z that corresponds to this row. Each address polynomial is one-hot, meaning every 
            // row j has exactly one nonzero entry indicating which address bits are active for that row.
            //
            // For this round, we’ve already identified which of the d address polynomials is currently being 
            // folded. The remaining chunks still contain one-hot rows for their unfixed bits, and by reading 
            // those nonzero positions we can reconstruct the full binary address k marking the z evaluation 
            // that this row j refers to. Building that bit address gives us the exact position in the dense z 
            // mle to retireve during round message computation.
            let mut z_log_k_index_base = 0usize;
            let mut shift = 0usize;
            for bit_idx in (round_index + 1)..log_k {

                // determine which address polynomial contains the remaining unfixed variable
                let challenge_chunk_index_rest = chunk_of(bit_idx);

                // gather the contiguous slice of the address polynomial corresponding to the j index
                let chunk_width_rest = row_len(challenge_chunk_index_rest);
                let address_row_rest =
                     &addr_M_d[challenge_chunk_index_rest][j * chunk_width_rest .. (j + 1) * chunk_width_rest];

                // determine the bit within the address slice corresponding to the unfixed variable
                let local_bit_index = bit_idx % elements_per_challenge_chunk;

                // if the unfixed variable is the same as the current bit, adjust the index to account for the folding
                // of the address slice that has already occured.
                let current_bit_position = match challenge_chunk_index_rest == challenge_chunk_idx { 
                    true => local_bit_index - index_within_challenge_chunk,
                    false => local_bit_index,
                };

                // the remaining portion of the slice, starting at the current bit position is still one-hot,
                // meaning we can determine the current bit of the k value from the nonzero position.
                let (_, hi) = split_row_by_bit_and_accumulate(address_row_rest, current_bit_position);
                let bit_value = if hi != F::ZERO { 1 } else { 0 };

                // build up the bit address of the log k index by incorporating the current bit value into the log base.
                z_log_k_index_base |= bit_value << shift;
                shift += 1;
            }

            // For the given j point, access the value of z where the first variable is fixed at 0/1. 
            let z0 = z[(z_log_k_index_base << 1) | 0];
            let z1 = z[(z_log_k_index_base << 1) | 1];

            // g0/g1 is the overall sum when lsb is 0/1
            // the inner multiplicative term incorporates both the fixed and unfixed portions 
            // of the address polynomial product into the full address product. As well as the 
            // other mutliplicative terms of the full argument.
            g0 += eq_r_j * (address_product_fixed * address_unfixed_0) * z0;
            g1 += eq_r_j * (address_product_fixed * address_unfixed_1) * z1;

            // interpolate the value of the z mle w/ first variable fixed at 2, rest at what remains of j
            let z2 = z0 + two * (z1 - z0);

            // interpolate the value of the unfixed portion of the address polynomial for the point j
            // where the first variable is fixed at 2, rest at what remains of j
            let address_unfixed_2 = address_unfixed_0 + two * (address_unfixed_1 - address_unfixed_0);

            // accumulate into the g(2) lagrange coefficient the value of the overall argument at point j
            // where the first variable is fixed at 2, rest at what remains of j
            g2 += eq_r_j * address_product_fixed * address_unfixed_2 * z2;
        }

        [g0, g1, g2]
    }

    /// Computes round message for the final log_t rounds. Determines the number of lagrange coefficients 
    /// necessary based on the d parameter. The round message needs d+2 evaluations to interpolate the product 
    /// within the shout sumcheck argument.
    pub fn round_message_j_variables(eq_r: &[F], addr_M_d: &Vec<Vec<F>>, val_raddr: F) -> Vec<F> {
        profile!("ShoutReadCheckGeneralD::round_message_j_variables");
        
        let n = eq_r.len();

        // determine the number of evaluations needed to interpolate the round msg
        let d = addr_M_d.len();
        let n_evaluations_needed = d + 2; 

        // points at which to interpolate the round message
        let mut xs = Vec::with_capacity(n_evaluations_needed);
        let mut x = F::ZERO;
        for _ in 0..n_evaluations_needed { xs.push(x); x = x + F::ONE; }

        let mut g = vec![F::ZERO; n_evaluations_needed];

        for base in (0..n).step_by(2) {
            let (j_lo, j_hi) = (base, base + 1);

            let (e0, e1) = (eq_r[j_lo], eq_r[j_hi]);

            for (k, &x) in xs.iter().enumerate() {
                
                // eq interpolation at x
                let mut prod = lerp(e0, e1, x);

                // accumulate the product of folded addr polys into the overall argument for this j point
                for rae in addr_M_d.iter() {
                    prod = prod * lerp(rae[j_lo], rae[j_hi], x);
                }

                // accumulate into lagrange coeff
                g[k] = g[k] + val_raddr * prod;
            }
        }
        g
    }
}

/// seperately accumulates the values of a row whereby the lsb is 0/1.
fn split_row_by_bit_and_accumulate<F: Field>(row: &[F], within: usize) -> (F, F) {
    profile!("split_row_by_bit_and_accumulate");
    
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

/// folds an address poly chunk at the slice determined by the given bit position within the chunk.
pub fn fold_chunk_by_bit<F: Field>(v: &mut Vec<F>, within: usize, r: F) {
    profile!("fold_chunk_by_bit");
    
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
pub fn validate_openings_d_log_k<F: Field>(
    final_sumcheck_claim: F,
    val_opening: F, 
    addr_M_d_openings: &Vec<F>,
    r_cycle: &Vec<F>, 
    r_cycle_prime: &Vec<F>, 
) {
    profile!("validate_openings_d_log_k");
    
    let d = addr_M_d_openings.len();

    let mut rae_prod = F::ONE;
    for i in 0..d {
        rae_prod *= addr_M_d_openings[i];
    }

    // TODO this can be done succinctly w/ succint eq formula
    let eq_r_cycle_opening = {
        let mut v = tensor_expand(&r_cycle);
        for &r in r_cycle_prime { fold_mle_low_to_high(&mut v, r); }
        v[0]
    };

    let opening_check = val_opening * rae_prod * eq_r_cycle_opening;
    assert_eq!(opening_check, final_sumcheck_claim);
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
            claim_v, &val, &addr_M_d, &r_cycle, &r_cyc_v, &r_addr_v, log_k, d
        );
    }

    fn validate_openings_d_log_k(
        final_sumcheck_claim: F,
        val: &Vec<F>, addr_M_d: &Vec<Vec<F>>,
        r_cycle: &Vec<F>, r_cycle_prime: &Vec<F>, r_address: &Vec<F>,
        log_k: usize, d: usize,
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
