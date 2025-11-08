
#[allow(non_snake_case)]
#[cfg(test)]
mod tests {
    use rand::{rngs::StdRng, SeedableRng, Rng};
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        compiler::circuit::{example_circuit_log_k_valid},
        core::utils::{fold_mle_low_to_high, d_dim_one_hot_matrix, flatten_matrix, tensor_expand, inner_product, eq_r_eval},
        snark::{shout_general_d::{ShoutReadCheckGeneralD, fold_chunk_by_bit, split_row_by_bit_and_accumulate}, speedy_spartan::{r_address_chunks_lsb}},
        sumcheck::sumcheck::{check_round_msg_consistency_quadratic, check_round_msg_consistency_deg_generic},
    };

    type F = FermatPrimeField;
    type K = FermatTower<FermatPrimeField>;

    /// This data structure is what makes the shout general d sumcheck fast. It leverages the fact 
    /// that the address polynomials are highly structured one hot matrices. In the shout read check, 
    /// the z vector is the only truly dense polynomial, the others have sparse representations.
    /// And not only that, but in dense representation, the address polynomials are entirely 1 or 0 
    /// in terms of their elements. This means that the folding of the eq_r_cycle and address polynomial
    /// is subjection to optimization using the sparse-dense sumcheck technique from generalized lasso.
    /// 
    /// To illustrate this, the information necessary to create eq_r_cycle * \prod_d addr_M_d is only
    /// r_cycle and the indices that were used to form the one hot matrix M_d. And because M_d is one 
    /// hot, it only really selects indices from eq_r_cycle related using the indices of M_d. Because
    /// of this, the summation of eq_r_cycle * \prod_d addr_M_d can be computed succinctly by carefully
    /// selecting out only the necessary multiplications and additions to make based on the indices and 
    /// the point r_cycle. This is somewhat complicated by the fact that we are also folding these polynomials
    /// across rounds. This means that as we progess in rounds, we continue to bind the free variables of 
    /// these sparse polynomials w/ linear inerpolations. To account for this, while also leveraging the
    /// sparsity, we can iteratively build up the dense component corresponding to the bound suffix of 
    /// variable across rounds, and perform the prefix sum computation sparsely.
    pub struct PrefixSuffixTable<F: Field> {
        pub raw_indices: Vec<usize>,  // these are the indices which form addr_M_d
        pub dense_prefix: Vec<F>,
        pub current_bit: usize,
        pub bits_per_chunk: usize,
    }

    impl<F: Field> PrefixSuffixTable<F> {

        /// the dense prefix begins as the eq_r polynomial, which is constant across a j in the first log_k rounds of shout
        pub fn new(raw_indices: Vec<usize>, eq_r: Vec<F>, log_k: usize, d: usize) -> Self {
            let bits_per_chunk = log_k / d;
            Self { raw_indices, dense_prefix: eq_r, current_bit: 0, bits_per_chunk }
        }

        pub fn update() {

        }
    }


    // determines the interpolation factor of an index at a given bit position
    #[inline(always)]
    pub fn interp_factor_bit<F: Field>(index: usize, bit_position: usize, r: F) -> F {
        let one_minus_r = F::ONE - r;
        if ((index >> bit_position) & 1) == 0 { one_minus_r } else { r }
    }


    #[test] 
    fn test_prefix_suffix_table_logic_one_dimensional_one_hot() {

        let mut rng = StdRng::seed_from_u64(0u64);
        
        let log_k = 4;
        let k = 1 << log_k;

        // let d = 2;
        // let bits_per_chunk = log_k / d;
        // assert!(log_k % d == 0);

        let dense_mle = (0..k).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let indices = (0..k).map(|_| rng.random_range(0..k)).collect::<Vec<usize>>();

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



    #[test] 
    fn test_prefix_suffix_table_logic_one_dimensional_one_hot_sumcheck() {
        let two = F::ONE + F::ONE;

        let mut rng = StdRng::seed_from_u64(0u64);
        
        let log_k = 4;
        let k = 1 << log_k;

        let dense_mle = (0..k).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let indices = (0..k).map(|_| rng.random_range(0..k)).collect::<Vec<usize>>();

        let mut interpolation_factors = vec![F::ONE; k];

        let eval_point = (0..log_k).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let rv = (0..k).map(|i| dense_mle[indices[i]]).collect::<Vec<F>>();
        let eq_eval_point = tensor_expand(&eval_point);
        let vM = inner_product(&eq_eval_point, &rv);

        let mut claim = vM;
        let mut fold_dense_mle = dense_mle.clone();

        for k_bit_position in 0..log_k {

            // round msg
            let (mut g0, mut g1, mut g2) = (F::ZERO, F::ZERO, F::ZERO);
            for j in 0..(k >> 1) { // t = original k in this case

                let interp_factor_j = interpolation_factors[j];

                let (mut z0, mut z1, mut z2) = (F::ZERO, F::ZERO, F::ZERO);

                for k_idx in 0..(fold_dense_mle.len() >> 2) {
                    let lo = k_idx * 2;
                    let hi = lo + 1;

                    let dense_lo = fold_dense_mle[lo];
                    let dense_hi = fold_dense_mle[hi];

                    z0 += dense_lo;
                    z1 += dense_hi;
                    z2 += dense_lo + two * (dense_hi - dense_lo);
                }

                g0 += interp_factor_j * z0;
                g1 += interp_factor_j * z1;
                g2 += interp_factor_j * z2;
            }

            // update interp factors
            for (j, factor) in interpolation_factors.iter_mut().enumerate() {
                *factor *= interp_factor_bit(j, k_bit_position, eval_point[k_bit_position]);
            }

            fold_mle_low_to_high(&mut fold_dense_mle, eval_point[k_bit_position]);

            break;

        }

        // // verify interp factors work
        // let mut acc = F::ZERO;
        // for j in 0..k {
        //     acc += dense_mle[indices[j]] * interpolation_factors[j];
        // }

        // assert_eq!(acc, vM);
    }


    // ! 
    #[test]
    fn test_prefix_suffix_table_logic_one_dimensional_one_hot_sumcheck_1() {
        let mut rng = StdRng::seed_from_u64(0u64);
        
        let two = F::ONE + F::ONE;
        let log_k = 4;
        let k = 1 << log_k;
    
        // Dense table over addresses (the "Val" over k)
        let dense_mle: Vec<F> = (0..k).map(|_| F::random(&mut rng)).collect();
    
        // For each cycle row j, pick a one-hot address index
        let indices: Vec<usize> = (0..k).map(|_| rng.random_range(0..k)).collect();
    
        // rv(j) = Val(indices[j]) -- fixed in K-phase
        let rv: Vec<F> = (0..k).map(|j| dense_mle[indices[j]]).collect();
    
        // Use log_k address "challenges" (just reusing name eval_point here)
        let r_addr: Vec<F> = (0..log_k).map(|_| F::random(&mut rng)).collect();
    
        // eq_r_cycle(j) built from the same r_addr bits (toy setting)
        let eq_eval_point = tensor_expand(&r_addr);
        let vM = inner_product(&eq_eval_point, &rv); // reference
    
        // Invariant: claim should remain equal to Σ_j eq(j) * rv[j]
        let mut claim = vM;
    
        // weights[j] = eq_r_cycle(j) * product of address factors for bits < i
        let mut weights = eq_eval_point.clone();


        let mut fold_dense_mle = dense_mle.clone();
    
        for i in 0..log_k {
            let r = r_addr[i];
            let mut s0 = F::ZERO;
            let mut s1 = F::ZERO;

            for j in 0..k {
                let bit = ((indices[j] >> i) & 1) as u8; // address bit
                let wj  = weights[j];
                let vj  = rv[j];
                if bit == 0 { s0 += wj * vj; } else { s1 += wj * vj; }
            }

            let g0 = s0;
            let g1 = s1;
            let g2 = (F::ONE - two) * s0 + two * s1;

            // now the standard quadratic consistency:
            claim = check_round_msg_consistency_quadratic(&[g0, g1, g2], claim, r);

            // and update weights for next round:
            let one_minus_r = F::ONE - r;
            for j in 0..k {
                let bit = ((indices[j] >> i) & 1) as u8;
                weights[j] *= if bit == 0 { one_minus_r } else { r };
            }

            fold_mle_low_to_high(&mut fold_dense_mle, r);
        }
    
        // At the end of K-phase, claim still equals Σ_j eq(j)*rv[j] (because we never changed rv or eq)
        // assert_eq!(claim, vM);

        #[inline(always)]
        fn interp_factor_index<F: Field>(index: usize, eval_point: &[F]) -> F {
            // eq_addr(index) = ∏_i ((1-r_i) if bit_i(index)=0 else r_i)
            let mut acc = F::ONE;
            for (i, &ri) in eval_point.iter().enumerate() {
                let one_minus_ri = F::ONE - ri;
                let bit = (index >> i) & 1;
                acc *= if bit == 0 { one_minus_ri } else { ri };
            }
            acc
        }

        let expected = (0..k).fold(F::ZERO, |acc, j| {
            acc + eq_eval_point[j] * rv[j] * interp_factor_index::<F>(indices[j], &r_addr)
        });

        assert_eq!(claim, expected);




        
    }
    


    #[test]
    fn test_final_interpolation_factor_after_logk_rounds() {
        let mut rng = StdRng::seed_from_u64(0u64);
        
        let log_k = 4;
        let k = 1 << log_k;

        let indices = (0..k).map(|_| rng.random_range(0..k)).collect::<Vec<usize>>();
        let eval_point = (0..log_k).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let mut interpolation_factors = vec![F::ONE; k];

        for k_bit_position in 0..log_k {

            // determine the interpolation factor of the read address at cycle i for the the i'th element of the eval point.
            for (j, factor) in interpolation_factors.iter_mut().enumerate() {
                *factor *= interp_factor_bit(indices[j], k_bit_position, eval_point[k_bit_position]);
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
    fn test_prefix_suffix_table() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let c = example_circuit_log_k_valid::<F, K>(8);
        let log_k = c.A[0].len().ilog2() as usize;
        let indices = c.raw_addresses_A;
        let k = c.A[0].len();
        let d = 4;

        let M_d: Vec<Vec<Vec<F>>> = d_dim_one_hot_matrix::<F>(&indices, k, d);

        let r = (0..log_k).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_r = tensor_expand(&r);

        let mut prefix_suffix_table = PrefixSuffixTable::<F>::new(indices, eq_r, log_k, d);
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
            let g = round_message_k_variables(&fold_eq_r_cycle, &fold_addr_M_d, &fold_val, i, d, log_k);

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

    #[test]
    fn test_d_dim_one_hot_booleanity() {
        let c = example_circuit_log_k_valid::<F, K>(8);
        let raw = c.raw_addresses_A;
        let k = c.A[0].len();
        let d = 4;

        let M_d: Vec<Vec<Vec<F>>> = d_dim_one_hot_matrix::<F>(&raw, k, d);

        for M_i in M_d {     // Vec<Vec<F>>
            for row in M_i { // Vec<F>

                // check one hotness of each row
                let mut one_hot_count = 0;
                for component in row {
                    if component == F::ONE {
                        one_hot_count += 1;
                    }
                }
                assert_eq!(one_hot_count, 1);
            }
        }
    }


}