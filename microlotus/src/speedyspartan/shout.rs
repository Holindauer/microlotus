use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, eq_r_eval, fold_mle_low_to_high, lerp, tensor_expand},
    },
    field::field::Field,
    profile,
    sumcheck::sumcheck::{
        check_round_msg_deg_generic, check_round_msg_quadratic,
    },
};

/// Prefix Suffix Table Optimization for the SHOUT PIOP
pub struct PrefixSuffixTable<F: Field> {
    pub prefix_weights_free: Vec<Vec<F>>,
    pub prefix_weights_fixed: Vec<F>,
    pub indices: Vec<usize>,
    pub idx_chunks: Vec<Vec<usize>>,
    pub t: usize,
    pub d: usize,
    pub bits_per_chunk: usize,
}

/// This optimization is slightly unintuitive, but results in a significant speedup to the SHOUT
/// PIOP for general d. To understand it, note that an MLE that represents a one hot vector is
/// highly structured and sparse. This enables us to compute the folding logic without explicitly
/// performing all linear interpolations across folding pairs.
///
/// Consider the 3 variate MLE of the one hot encoding of 3  = [0 0 1 0 0 0 0 0]. In a normal high
/// to low folding pattern, we will take pairs of adjacent even/odd lagrange coefficients and linearly
/// interpolate at the folding challenge for the round.
///
/// 000: 0   -->  (1-a)*0 + a*0 = 0  | 00: 0 --> (1-b)*0 + ab = ab | i 0: ab --> (1-c)*ab + 0*ab = ab(1-c) <-- fully folded at (a, b, c)
/// 001: 0   -----^                  |           ^                 |            ^
/// 010: 1   -->  (1-a)*0 + a*1 = a  | 01: a ----^                 |            ^
/// 011: 0   -----^                  |                             |            ^
/// 100: 0   -->  (1-a)*0 + a*0 = 0  | 10: 0 --> (1-b)*0 + b*0 = 0 | i 1: 0  ---^ (1-r)*0 + r*0 = 0
/// 101: 0   -----^                  |           ^                 |
/// 110: 0   -->  (1-a)*0 + a*0 = 0  | 11: 0 ----^                 |
/// 111: 0   -----^                  |                             |
///
/// Notice however, that we are able to fold the MLE in a more efficient way by predicting the parity
/// of the bit we are folding at over the indices of the MLE (ordered in canonical order of lagrange
/// basis poly coeffs). This enables us to read the bit corresponding to the round index of the sumcheck
/// and compute the final result of the folded MLE at that index accumulating the predicted interpolation
/// factor.
///
/// It doesnt stop there though. In shout, we dont just do this for one MLE, we do it for every access
/// of the read-only memory. As a result, when we perform initial log_k rounds of the SHOUT read check
/// sumcheck, we do this 1 << log_t times. The prefix suffix table represents a table of the fully folded
/// one hot address MLEs over the first log_k rounds, multiplicatively accumulated into the lagrange
/// coefficients of the other polynomials not folded in the first log_k rounds. This is why we set the
/// initial fixed weights of the table to eq_r_cycle, because we only fold that polynomial in the latter
/// log_t rounds.
impl<F: Field> PrefixSuffixTable<F> {
    pub fn new(eq_r_cycle: Vec<F>, indices: Vec<usize>, t: usize, d: usize, log_k: usize) -> Self {
        // Maintain per-chunk (address polynomial only) and fixed k_i vars prefixes.
        // Seed the fixed prefix with eq_r_cycle so we don't multiply eq in the hot loop.
        let prefix_weights_free: Vec<Vec<F>> = vec![vec![F::ONE; t]; d];
        let prefix_weights_fixed: Vec<F> = eq_r_cycle;

        let bits_per_chunk = log_k / d;
        let mask = (1usize << bits_per_chunk) - 1;

        // d dimensional idx chunks
        let mut idx_chunks: Vec<Vec<usize>> = vec![vec![0; t]; d]; // [b_lsb][j]
        for j in 0..t {
            for b_lsb in 0..d {
                idx_chunks[b_lsb][j] = (indices[j] >> (b_lsb * bits_per_chunk)) & mask;
            }
        }

        Self {
            prefix_weights_free,
            prefix_weights_fixed,
            indices,
            idx_chunks,
            t,
            d,
            bits_per_chunk,
        }
    }

    pub fn update(&mut self, r: F, bit_chunk_idx: usize, bit_position_in_chunk: usize) {
        let one_minus_r = F::ONE - r;
        for j in 0..self.t {
            let bit = (self.idx_chunks[bit_chunk_idx][j] >> bit_position_in_chunk) & 1;
            self.prefix_weights_free[bit_chunk_idx][j] *= if bit == 0 { one_minus_r } else { r };
        }
    }

    pub fn roll_into_fixed_prefix_weights(&mut self, bit_chunk_idx: usize) {
        for j in 0..self.t {
            self.prefix_weights_fixed[j] *= self.prefix_weights_free[bit_chunk_idx][j];
            self.prefix_weights_free[bit_chunk_idx][j] = F::ONE;
        }
    }
}

/// The SHOUT PIOP for general d is a read-only memory check (look-up argument) that is
/// an extension of Generalized-Lasso. The prover and verifier agree upon the MLE ~Val(x),
/// representing a read only memory. The multilinear extension ~ra(k, t) represents a 2D
/// matrix w/ one hot rows. These rows encode the addresses of the memory access pattern
/// claimed by the prover. ~rv(j) = \sum_{k \in \{0,1\}^log(K)} Val(k) * ra(k, j) is the
/// value read by the prover at address j. There are additional booleanity checks to be
/// performed to ensure that the prover is not lying about the one hot matrices themselves,
/// but for our use case (SpeedySpartan), these matrices are committed to by the preprocessor,
/// which is a trusted party.
///
/// The prover convinces the verifier that the read access pattern is correct by sampling
/// a random address challenge r_cycle and proving the sumcheck
///
/// ~rv(r_cycle) = \sum_{k \in \{0,1\}^log(K)} Val(k) * ra(k, r_cycle)
///
/// W/ folding challenges r_address over the first log(K) rounds and r_cycle_prime sampled
/// over the final log_t rounds. By randomly sampling a point r_cycle following the commitment,
/// the verifier can be assured that so long as one of the read values is correct, the prover
/// is truthful for the rest with high probability.
///
/// In the hash-based SNARK context, opening large sparse MLEs is a major bottleneck on both
/// commitment and sumcheck runtimes. SHOUT provides a parameter d that enables the ~ra MLE
/// to be split into d different MLEs that combined restore the information necessary to
/// reconstruct the original access pattern. Note that the d-ary kronecker product of the
/// d components of a d-dimensional one hot vector is the original one hot vector.
///
/// This is done by converting each row of the read access matrix into a d-dimensional one
/// hot vector. In this way, the prover can now commit to d smaller MLEs and open each of
/// them individually, rather than opening a single very large MLE.
///
/// The sumcheck in the general d case is slightly more complicated since it works with d
/// address polynomials instead of just one. The sumcheck in this case becomes:
///
/// ~rv(r_{cycle}) =
///     \sum_{k=(k_1, ..., k_d) \in (\{0,1\}^{log(k)/d})^d, j \in \{0,1\}^{log(t)}}  
///     \tilde{eq}(r_{cycle}, j) *
///     (\prod_{i=1}^d \tilde{ra_i}(k_i, j)) *
///     \tilde{Val}(k)
///
/// Note that the first log_k rounds fold d different address (read-access) polynomials at
/// different challenges throughout the folding rounds. The log_k rounds are split into d
/// chunks of size log_k/d. The general structure of the first log_k rounds is to fold the
/// log_k/d variables in one read access polynomial at a time before moving on to the next.
/// We use a combination of the prefix-suffix table along with traditional folding logic to
/// implement the sumcheck prover. The reason is that just folding the polynomials normally
/// does not arrange them into the broader context of the sumcheck, requiring additional
/// work beyond just folding to efficiently compute the round message. The prefix-suffix
/// table is used primarily here to perform this bookkeeping. We also simultaneously fold
/// normally so that we can extract the folded results of the individual d address mles for
/// use in folding in the final log_t rounds.
#[allow(non_snake_case)]
pub struct ShoutReadCheck<F: Field> {
    pub eval_claim: F,
    pub val: Vec<F>,
    pub addr_M_d: Vec<Vec<F>>,
    pub eq_r_cycle: Vec<F>,
    pub prefix_suffix_table: PrefixSuffixTable<F>,
    pub log_k: usize,
    pub log_t: usize,
    pub d: usize,
}

#[allow(non_snake_case)]
impl<F: Field> ShoutReadCheck<F> {
    // Instatiates a new SHOUT read check instance. Sets up the prefix suffix table for the first
    // log_k rounds. Assumes a commitment has already been made to the address polynomials.
    pub fn new(
        val: Vec<F>,
        addr_M_d: Vec<Vec<F>>,
        indices: Vec<usize>,
        eval_claim: F,
        r_cycle: Vec<F>,
        log_k: usize,
        log_t: usize,
        d: usize,
    ) -> Self {
        let t = 1 << log_t;

        // Maintain per-chunk (address polynomial only) and fixed k_i vars prefixes.
        // Seed the fixed prefix with eq_r_cycle so we don't multiply eq in the hot loop.
        let eq_r_cycle = tensor_expand(&r_cycle);
        let prefix_suffix_table = PrefixSuffixTable::new(eq_r_cycle.clone(), indices, t, d, log_k);

        Self {
            eval_claim,
            val,
            addr_M_d,
            eq_r_cycle,
            prefix_suffix_table,
            log_k,
            log_t,
            d,
        }
    }

    /// Proves the SHOUT read check sumcheck for general d.
    pub fn prove(
        mut self,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(F, Vec<F>, Vec<F>, Vec<Vec<F>>, Vec<Vec<F>>), Error> {
        profile!("ShoutReadCheck::prove");

        let bits_per_chunk = self.log_k / self.d;

        // We still fold the val poly, addr_M_d poly, and eq_r_cycle, independently.
        // However, in the initial log_k rounds, we use the prefix suffix table to compute the round msg.
        let (mut fold_val, mut fold_addr_M_d, mut fold_eq_r_cycle) =
            (self.val, self.addr_M_d, self.eq_r_cycle);

        // holds challenges sampled across sumcheck rounds
        let mut r_address = Vec::with_capacity(self.log_k); // first log_k rounds
        let mut r_cycle_prime = Vec::with_capacity(self.log_t); // final log_t rounds
        let mut k_round_msgs = Vec::with_capacity(self.log_k);
        let mut j_round_msgs = Vec::with_capacity(self.log_t);

        // set initial sumcheck claim
        let mut claim = self.eval_claim;
        for k_idx in 0..self.log_k {
            let bit_chunk_idx = k_idx / bits_per_chunk;
            let bit_position_in_chunk = k_idx % bits_per_chunk;

            let g = ShoutReadCheck::round_message_k_variables(
                &fold_val,
                &self.prefix_suffix_table,
                bit_chunk_idx,
                bit_position_in_chunk,
                k_idx,
            );
            transcript.absorb_field_vec(&g);
            k_round_msgs.push(g.to_vec());

            r_address.push(transcript.squeeze_field_elm());

            claim = check_round_msg_quadratic(&k_round_msgs[k_idx], claim, r_address[k_idx]);

            // update prefix for the active chunk
            self.prefix_suffix_table
                .update(r_address[k_idx], bit_chunk_idx, bit_position_in_chunk);

            // fold (these are used later in the log_t rounds)
            fold_mle_low_to_high(&mut fold_val, r_address[k_idx]);
            let b_msb = self.d - 1 - bit_chunk_idx;
            ShoutReadCheck::fold_addr_chunk_by_bit(&mut fold_addr_M_d[b_msb], 0, r_address[k_idx]);

            // if var chunk complete, roll into prefix weights for the fixed variables
            if bit_position_in_chunk + 1 == bits_per_chunk {
                self.prefix_suffix_table
                    .roll_into_fixed_prefix_weights(bit_chunk_idx);
            }
        }

        // at this point, we have folded all of the k variables in val and addr_M
        // the eq_r_cycle is also baked into that of the addr_M poly.
        for j in 0..self.log_t {
            let g = ShoutReadCheck::round_message_j_variables(
                &fold_eq_r_cycle,
                &fold_addr_M_d,
                fold_val[0],
            );
            transcript.absorb_field_vec(&g);
            j_round_msgs.push(g);

            r_cycle_prime.push(transcript.squeeze_field_elm());

            claim = check_round_msg_deg_generic(
                &j_round_msgs[j],
                claim,
                r_cycle_prime[j],
                j_round_msgs[j].len() - 1,
            );

            // folding for the final log_t rounds is more straightforward that the first log_k rounds.
            // This is becasue we have already dealt with the tricky indexing/selection logic in the
            // first log_k rounds, collapsing all of the k_i variables via interpolation. This does mean
            // that the degree of the folded polynomials now is larger, which is why we determine the
            // number of lagrange coefficients necessary based on the d parameter.
            for i in 0..self.d {
                fold_mle_low_to_high(&mut fold_addr_M_d[i], r_cycle_prime[j]);
            }
            fold_mle_low_to_high(&mut fold_eq_r_cycle, r_cycle_prime[j]);
        }

        Ok((claim, r_address, r_cycle_prime, k_round_msgs, j_round_msgs))
    }

    /// Verifies the provers sumcheck proof. Openings must be proven on top of this to verify the sumcheck reduction.
    pub fn verify(
        eval_claim: F,
        log_k: usize,
        log_t: usize,
        k_round_msgs: &[Vec<F>],
        j_round_msgs: &[Vec<F>],
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(F, Vec<F>, Vec<F>), Error> {
        profile!("ShoutReadCheck::verify");

        let mut r_address = Vec::with_capacity(log_k);
        let mut r_cycle_prime = Vec::with_capacity(log_t);
        let mut claim = eval_claim;

        for round_msg in k_round_msgs {
            transcript.absorb_field_vec(round_msg);
            r_address.push(transcript.squeeze_field_elm());
            claim = check_round_msg_quadratic(round_msg, claim, *r_address.last().unwrap());
        }
        for round_msg in j_round_msgs {
            transcript.absorb_field_vec(round_msg);
            r_cycle_prime.push(transcript.squeeze_field_elm());
            claim = check_round_msg_deg_generic(
                round_msg,
                claim,
                *r_cycle_prime.last().unwrap(),
                round_msg.len() - 1,
            );
        }

        Ok((claim, r_address, r_cycle_prime))
    }

    /// Computes the degree 3 round message for the first log_k rounds.
    #[inline(always)]
    pub fn round_message_k_variables(
        val: &Vec<F>,
        prefix_suffix_table: &PrefixSuffixTable<F>,
        bit_chunk_idx: usize,
        bit_position_in_chunk: usize,
        k_idx: usize,
    ) -> [F; 3] {
        profile!("ShoutReadCheck::round_message_k_variables");

        let two = F::ONE + F::ONE;
        let one_minus_two = F::ONE - two;

        // compute round msg
        let (mut g0, mut g1, mut g2) = (F::ZERO, F::ZERO, F::ZERO);
        for j in 0..prefix_suffix_table.t {
            let u = prefix_suffix_table.indices[j] >> k_idx;
            let base = ((u >> 1) << 1) as usize;

            let (z0, z1) = (val[base], val[base + 1]);

            let bit =
                (prefix_suffix_table.idx_chunks[bit_chunk_idx][j] >> bit_position_in_chunk) & 1;

            let prefix_weight_j = prefix_suffix_table.prefix_weights_fixed[j]
                * prefix_suffix_table.prefix_weights_free[bit_chunk_idx][j];

            if bit == 0 {
                g0 += prefix_weight_j * z0;
            } else {
                g1 += prefix_weight_j * z1;
            }

            let z_two = one_minus_two * z0 + two * z1;
            if bit == 0 {
                g2 += prefix_weight_j * one_minus_two * z_two;
            } else {
                g2 += prefix_weight_j * two * z_two;
            }
        }

        [g0, g1, g2]
    }

    /// Computes round message for the final log_t rounds. Determines the number of lagrange coefficients
    /// necessary based on the d parameter. The round message needs d+2 evaluations to interpolate the product
    /// within the shout sumcheck argument.
    pub fn round_message_j_variables(eq_r: &[F], addr_M_d: &Vec<Vec<F>>, val_raddr: F) -> Vec<F> {
        profile!("ShoutReadCheck::round_message_j_variables");

        let n = eq_r.len();

        // determine the number of evaluations needed to interpolate the round msg
        let d = addr_M_d.len();
        let n_evaluations_needed = d + 2;

        // points at which to interpolate the round message
        let mut xs = Vec::with_capacity(n_evaluations_needed);
        let mut x = F::ZERO;
        for _ in 0..n_evaluations_needed {
            xs.push(x);
            x = x + F::ONE;
        }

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

    /// folds an address poly chunk at the slice determined by the given bit position within the chunk.
    pub fn fold_addr_chunk_by_bit(v: &mut Vec<F>, within: usize, r: F) {
        profile!("ShoutReadCheck::fold_chunk_by_bit");

        let stride = 1usize << within;
        let block = stride << 1;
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

    /// Performs the final consistency check in SHOUT using verified openings.
    pub fn validate_openings_d_log_k(
        final_sumcheck_claim: F,
        val_opening: F,
        addr_M_d_openings: &Vec<F>,
        r_cycle: &Vec<F>,
        r_cycle_prime: &Vec<F>,
    ) {
        profile!("ShoutReadCheck::validate_openings_d_log_k");

        let d = addr_M_d_openings.len();
        let rae_prod = (0..d).fold(F::ONE, |acc, i| acc * addr_M_d_openings[i]);
        let eq_r_cycle_opening = eq_r_eval(&r_cycle, &r_cycle_prime);

        assert_eq!(
            val_opening * rae_prod * eq_r_cycle_opening,
            final_sumcheck_claim
        );
    }
}

#[allow(non_snake_case)]
#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::utils::{
            d_dim_one_hot_matrix, flatten_matrix, fold_mle_low_to_high, inner_product,
            tensor_expand,
        },
        field::{fermat::Fp257, field::Field, trinomial_tower::TrinomialTower16},
        speedyspartan::compiler::circuit::example_circuit_log_k_valid,
        speedyspartan::r_address_chunks_lsb,
        sumcheck::sumcheck::{
            check_round_msg_deg_generic, check_round_msg_quadratic,
        },
    };
    use rand::{Rng, SeedableRng, rngs::StdRng};

    type F = Fp257;
    type K = TrinomialTower16<Fp257>;

    fn run_shout_prefix_suffix_table_non_interactive(d: usize) {
        let mut rng = StdRng::seed_from_u64(0u64);

        // params
        let c = example_circuit_log_k_valid::<F, K>(8);

        let (k, t) = (c.n, c.m);
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);
        assert_eq!(log_k % d, 0, "log_k must be divisible by d");

        // polynomias in SHOUT
        let M_d = d_dim_one_hot_matrix::<F>(&c.raw_addresses_A, k, d);
        let addr_M_d = (0..d)
            .map(|i| flatten_matrix(&M_d[i]))
            .collect::<Vec<Vec<F>>>();
        let indices = c.raw_addresses_A;
        let val = c.z;

        // eval point for SHOUT read check
        let r_cycle: Vec<F> = (0..log_t).map(|_| F::random(&mut rng)).collect();

        // eval virtual poly rv at r_cycle
        let rv: Vec<F> = (0..t).map(|j| val[indices[j]]).collect();
        let eq_r_cycle = tensor_expand(&r_cycle);
        let vM = inner_product(&eq_r_cycle, &rv);

        let mut prover_transcript = ProofTranscript::<F>::new();
        let prover = ShoutReadCheck::new(
            val.clone(),
            addr_M_d.clone(),
            indices,
            vM,
            r_cycle.clone(),
            log_k,
            log_t,
            d,
        );

        let (claim, r_address, r_cycle_prime, _k_round_msgs, _j_round_msgs) =
            prover.prove(&mut prover_transcript).unwrap();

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
        // note: the openings are written to the transcript within the opening proof, these returned and collected
        let mut addr_M_d_openings = Vec::with_capacity(d);
        for i in 0..d {
            let eq_addr_M_eval_point = tensor_expand(&addr_M_eval_points[i]);
            addr_M_d_openings.push(inner_product(&addr_M_d[i], &eq_addr_M_eval_point));
        }

        ShoutReadCheck::validate_openings_d_log_k(
            claim,
            z_opening,
            &addr_M_d_openings,
            &r_cycle,
            &r_cycle_prime,
        );
    }

    #[test]
    fn test_shout_prefix_suffix_table_non_interactive_d1() {
        run_shout_prefix_suffix_table_non_interactive(1);
    }

    #[test]
    fn test_shout_prefix_suffix_table_non_interactive_d2() {
        run_shout_prefix_suffix_table_non_interactive(2);
    }

    #[test]
    fn test_shout_prefix_suffix_table_non_interactive_d4() {
        run_shout_prefix_suffix_table_non_interactive(4);
    }

    fn run_shout_prefix_suffix_table_algebra(d: usize) {
        let mut rng = StdRng::seed_from_u64(0u64);

        // params
        let c = example_circuit_log_k_valid::<F, K>(8);

        let (k, t) = (c.n, c.m);
        let (log_k, log_t) = (k.ilog2() as usize, t.ilog2() as usize);
        assert_eq!(log_k % d, 0, "log_k must be divisible by d");

        // polynomias in SHOUT
        let M_d = d_dim_one_hot_matrix::<F>(&c.raw_addresses_A, k, d);
        let addr_M_d = (0..d)
            .map(|i| flatten_matrix(&M_d[i]))
            .collect::<Vec<Vec<F>>>();
        let indices = c.raw_addresses_A;
        let val = c.z;

        // eval points for SHOUT read check
        let r_cycle: Vec<F> = (0..log_t).map(|_| F::random(&mut rng)).collect();
        let r_address: Vec<F> = (0..log_k).map(|_| F::random(&mut rng)).collect();
        let r_cycle_prime: Vec<F> = (0..log_t).map(|_| F::random(&mut rng)).collect();

        // eval virtual poly rv at r_cycle
        let rv: Vec<F> = (0..t).map(|j| val[indices[j]]).collect();
        let eq_r_cycle = tensor_expand(&r_cycle);
        let vM = inner_product(&eq_r_cycle, &rv);

        let bits_per_chunk = log_k / d;

        // Maintain per-chunk (address polynomial only) and fixed k_i vars prefixes.
        // Seed the fixed prefix with eq_r_cycle so we don't multiply eq in the hot loop.
        let mut prefix_suffix_table =
            PrefixSuffixTable::new(eq_r_cycle.clone(), indices, t, d, log_k);

        // We must also still fold the val poly, addr_M_d poly, and eq_r_cycle, independently.
        // However, in the initial log_k rounds, we do not compute the round msg from them.
        let mut fold_val = val.clone();
        let mut fold_addr_M_d = addr_M_d.clone();
        let mut fold_eq_r_cycle = eq_r_cycle.clone();

        // set initial sumcheck claim
        let mut claim = vM;

        for k_idx in 0..log_k {
            let bit_chunk_idx = k_idx / bits_per_chunk;
            let bit_position_in_chunk = k_idx % bits_per_chunk;

            let g = ShoutReadCheck::round_message_k_variables(
                &fold_val,
                &prefix_suffix_table,
                bit_chunk_idx,
                bit_position_in_chunk,
                k_idx,
            );

            claim = check_round_msg_quadratic(&g, claim, r_address[k_idx]);

            // update prefix for the active chunk
            prefix_suffix_table.update(r_address[k_idx], bit_chunk_idx, bit_position_in_chunk);

            // fold (these are used later in the log_t rounds)
            fold_mle_low_to_high(&mut fold_val, r_address[k_idx]);
            let b_msb = d - 1 - bit_chunk_idx;
            ShoutReadCheck::fold_addr_chunk_by_bit(&mut fold_addr_M_d[b_msb], 0, r_address[k_idx]);

            // if var chunk complete, roll into prefix weights for the fixed variables
            if bit_position_in_chunk + 1 == bits_per_chunk {
                prefix_suffix_table.roll_into_fixed_prefix_weights(bit_chunk_idx);
            }
        }

        // at this point, we have folded all of the k variables in val and addr_M
        // the eq_r_cycle is also baked into that of the addr_M poly.
        for j in 0..log_t {
            let g = ShoutReadCheck::round_message_j_variables(
                &fold_eq_r_cycle,
                &fold_addr_M_d,
                fold_val[0],
            );
            claim = check_round_msg_deg_generic(&g, claim, r_cycle_prime[j], g.len() - 1);

            // folding for the final log_t rounds is more straightforward that the first log_k rounds.
            // This is becasue we have already dealt with the tricky indexing/selection logic in the
            // first log_k rounds, collapsing all of the k_i variables via interpolation. This does mean
            // that the degree of the folded polynomials now is larger, which is why we determine the
            // number of lagrange coefficients necessary based on the d parameter.
            for i in 0..d {
                fold_mle_low_to_high(&mut fold_addr_M_d[i], r_cycle_prime[j]);
            }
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
        // note: the openings are written to the transcript within the opening proof, these returned and collected
        let mut addr_M_d_openings = Vec::with_capacity(d);
        for i in 0..d {
            let eq_addr_M_eval_point = tensor_expand(&addr_M_eval_points[i]);
            addr_M_d_openings.push(inner_product(&addr_M_d[i], &eq_addr_M_eval_point));
        }

        ShoutReadCheck::validate_openings_d_log_k(
            claim,
            z_opening,
            &addr_M_d_openings,
            &r_cycle,
            &r_cycle_prime,
        );
    }

    #[test]
    fn test_shout_prefix_suffix_table_algebra_d1() {
        run_shout_prefix_suffix_table_algebra(1);
    }

    #[test]
    fn test_shout_prefix_suffix_table_algebra_d2() {
        run_shout_prefix_suffix_table_algebra(2);
    }

    #[test]
    fn test_shout_prefix_suffix_table_algebra_d4() {
        run_shout_prefix_suffix_table_algebra(4);
    }

    // determines the interpolation factor of an index at a given bit position
    #[inline(always)]
    pub fn interp_factor_bit<F: Field>(index: usize, bit_position: usize, r: F) -> F {
        let one_minus_r = F::ONE - r;
        if ((index >> bit_position) & 1) == 0 {
            one_minus_r
        } else {
            r
        }
    }

    #[test]
    fn test_final_interpolation_factor_after_logk_rounds() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let log_k = 4;
        let k = 1 << log_k;

        let indices = (0..k)
            .map(|_| rng.random_range(0..k))
            .collect::<Vec<usize>>();
        let eval_point = (0..log_k).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let mut interpolation_factors = vec![F::ONE; k];

        for k_bit_position in 0..log_k {
            // determine the interpolation factor of the read address at cycle i for the the i'th element of the eval point.
            for (j, factor) in interpolation_factors.iter_mut().enumerate() {
                *factor *=
                    interp_factor_bit(indices[j], k_bit_position, eval_point[k_bit_position]);
            }
        }

        // expected factor for an index = prod_i interp_factor_bit(index, i, r_i)
        for j in 0..k {
            let mut expected = F::ONE;
            for i in 0..log_k {
                expected *= interp_factor_bit::<F>(indices[j], i, eval_point[i]);
            }
            assert_eq!(interpolation_factors[j], expected);
        }
    }

    #[test]
    fn test_prefix_suffix_table_logic_one_dimensional_one_hot() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let log_k = 4;
        let k = 1 << log_k;

        let dense_mle = (0..k).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let indices = (0..k)
            .map(|_| rng.random_range(0..k))
            .collect::<Vec<usize>>();

        let mut interpolation_factors = vec![F::ONE; k];

        let eval_point = (0..log_k).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let rv = (0..k).map(|i| dense_mle[indices[i]]).collect::<Vec<F>>();
        let eq_eval_point = tensor_expand(&eval_point);
        let vM = inner_product(&eq_eval_point, &rv);

        // build the interp factors as eq_r_cycle(j)
        for k_bit_position in 0..log_k {
            for (j, factor) in interpolation_factors.iter_mut().enumerate() {
                *factor *= interp_factor_bit(j, k_bit_position, eval_point[k_bit_position]);
            }
        }

        // verify interp factors work
        let mut acc = F::ZERO;
        for j in 0..k {
            acc += dense_mle[indices[j]] * interpolation_factors[j];
        }

        assert_eq!(acc, vM);
    }
}
