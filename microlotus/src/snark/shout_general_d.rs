use crate::{
    field::field::Field,
    core::utils::{fold_mle_low_to_high, tensor_expand},
};

// round msg for the log_k rounds of shout general d
#[allow(non_snake_case)]
pub fn round_message_k_variables_round<F: Field>(
    eq_r: &[F], addr_M_d: &Vec<Vec<F>>, z_cur: &[F], i_round: usize, d: usize
) -> [F; 3] {

    let t = eq_r.len();
    debug_assert_eq!(addr_M_d.len(), d);

    // row length for a chunk b
    let row_len = |b: usize| addr_M_d[b].len() / t;

    // map physical variable index (LSB-first) -> MSB-first chunk index
    let chunk_of = |phys: usize| d - 1 - phys;

    let cur_chunk = chunk_of(i_round);
    debug_assert_eq!(row_len(cur_chunk), 2, "current chunk must be width 2");

    // z_cur packs (phys=i_round .. d-1) bits LSB-first, with current bit at shift 0
    debug_assert_eq!(z_cur.len(), 1usize << (d - i_round));

    let mut g0 = F::ZERO;
    let mut g1 = F::ZERO;
    let mut g2 = F::ZERO;
    let two = F::ONE + F::ONE;

    for j in 0..t {
        let e = eq_r[j];

        // weight from previously bound bits phys=0..i_round-1 (their chunks are width 1)
        let mut w = F::ONE;
        for phys in 0..i_round {
            let b = chunk_of(phys);
            w = w * addr_M_d[b][j];
        }

        // current chunk values a0, a1 at row j
        let row_cur = &addr_M_d[cur_chunk][j * 2 .. j * 2 + 2];
        let a0 = row_cur[0];
        let a1 = row_cur[1];

        // build idx_rest from suffix phys=(i_round+1 .. d-1), LSB-first, skipping current
        let mut idx_rest: usize = 0;
        let mut shift: usize = 0;
        for phys in i_round+1 .. d {
            let b = chunk_of(phys);
            debug_assert_eq!(row_len(b), 2, "suffix chunk {} must be width 2", b);
            let r = &addr_M_d[b][j * 2 .. j * 2 + 2];
            let bit = if r[1] != F::ZERO { 1usize } else { 0usize };
            idx_rest |= bit << shift;
            shift += 1;
        }

        // indices into z_cur for current bit forced to 0/1:
        // current bit is at shift 0, then the rest starts at shift 1
        let idx0 = (0usize << 0) | (idx_rest << 1);
        let idx1 = (1usize << 0) | (idx_rest << 1);

        let z0 = z_cur[idx0];
        let z1 = z_cur[idx1];

        // accumulate g0 (k_i=0) and g1 (k_i=1)
        g0 = g0 + e * w * a0 * z0;
        g1 = g1 + e * w * a1 * z1;

        // quadratic value at 2 via multilinear extension
        let a2 = a0 + two * (a1 - a0);
        let z2 = z0 + two * (z1 - z0);
        g2 = g2 + e * w * a2 * z2;
    }

    [g0, g1, g2]
}

// degree 6 round msg for shout final log_t rounds
pub fn round_message_t_variables_deg6<F: Field>(
    eq_r: &[F],
    rae_chunks: &Vec<Vec<F>>,
    val_raddr: F,
) -> [F; 6] {
    let n = eq_r.len();
    for c in rae_chunks { debug_assert_eq!(c.len(), n); }

    let zero = F::ZERO;
    let one  = F::ONE;
    let two  = one + one;
    let three = two + one;
    let four  = two + two;
    let five  = four + one;
    let xs = [zero, one, two, three, four, five];

    let mut g = [F::ZERO; 6];

    let combo = |a0: F, a1: F, x: F| -> F { a0 + (a1 - a0) * x };

    for base in (0..n).step_by(2) {
        let j0 = base;
        let j1 = base + 1;

        // Eq at the pair
        let eq0 = eq_r[j0];
        let eq1 = eq_r[j1];

        for (k, &x) in xs.iter().enumerate() {
            let mut prod = combo(eq0, eq1, x);
            for rae in rae_chunks.iter() {
                let r0 = rae[j0];
                let r1 = rae[j1];
                prod = prod * combo(r0, r1, x);
            }
            g[k] = g[k] + val_raddr * prod;
        }
    }

    g
}

// check sumcheck round w/ degree 6 univariate round message polynomial 
// computes degree 6 lagrange interpolation evaluated at r
pub fn check_round_msg_consistency_deg6<F: Field>(s: &[F; 6], prev_claim: F, r: F) -> F {
    assert_eq!(s.len(), 6);

    // check sumcheck round message consistency
    assert_eq!(s[0] + s[1], prev_claim);

    let zero = F::ZERO;
    let one  = F::ONE;
    let two  = one + one;
    let three = two + one;
    let four  = two + two;
    let five  = four + one;

    let xs = [zero, one, two, three, four, five];

    // lagrange
    let mut acc = F::ZERO;
    for i in 0..6 {
        let xi = xs[i];
        let mut denom = F::ONE;
        let mut num   = F::ONE;
        for j in 0..6 {
            if i == j { continue; }
            let xj = xs[j];
            denom = denom * (xi - xj);
            num   = num   * (r  - xj);
        }

        let li = num * denom.invert();
        acc = acc + s[i] * li;
    }
    acc
}

// helper for validating final round claim can be reconstructed from openings
#[allow(non_snake_case)]
pub fn validate_openings_d_log_k<F: Field>(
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
        // Map physical LSB-first variable index i to MSB-first chunk index b,
        // to match the K-round mapping used in the round messages/ folds.
        let b = d - 1 - i;

        let r_addr_ki = r_address[i];
        let mut rae_i_eval_point = vec![r_addr_ki];
        rae_i_eval_point.extend(r_cycle_prime.clone());
        assert_eq!(rae_i_eval_point.len(), log_k + 1);

        // Use the mapped chunk b for the opening
        let mut rae_i_fold = addr_M_d[b].clone();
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

#[allow(non_snake_case)]
#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        compiler::circuit::example_circuit_valid,
        core::utils::{fold_mle_low_to_high, d_dim_one_hot_matrix, flatten_matrix, tensor_expand, inner_product},
        sumcheck::sumcheck::check_round_msg_consistency_quadratic,
    };

    type F = FermatPrimeField;
    type K = FermatTower<FermatPrimeField>;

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

        let mut claim = vM;
        let mut fold_val = val.clone();
        let mut fold_addr_M_d = addr_M_d.clone();
        for i in 0..log_k {
            // round msg
            let g = round_message_k_variables_round(&eq_r_cycle, &fold_addr_M_d, &fold_val, i, d);
            claim = check_round_msg_consistency_quadratic(&g, claim, r_address[i]);
        
            // fold
            fold_mle_low_to_high(&mut fold_val, r_address[i]);
            fold_mle_low_to_high(&mut fold_addr_M_d[d - 1 - i], r_address[i]); // msb to lsb
        }

        assert_eq!(fold_val.len(), 1);
        assert_eq!(fold_addr_M_d.len(), d);
        for i in 0..d { assert_eq!(fold_addr_M_d[i].len(), 1 << log_t); }

        let mut fold_eq_r_cycle = eq_r_cycle.clone();
        for j in 0..log_t {
            // round msg
            let g = round_message_t_variables_deg6::<F>(&fold_eq_r_cycle, &fold_addr_M_d, fold_val[0]);
            claim = check_round_msg_consistency_deg6(&g, claim, r_cycle_prime[j]);

            // fold
            for i in 0..d { fold_mle_low_to_high(&mut fold_addr_M_d[i], r_cycle_prime[j]); }
            fold_mle_low_to_high(&mut fold_eq_r_cycle, r_cycle_prime[j]);
        }

        // folding should have reduced everything to a single evaluation
        assert_eq!(fold_eq_r_cycle.len(), 1);
        assert_eq!(fold_addr_M_d.len(), d);
        for i in 0..d { assert_eq!(fold_addr_M_d[i].len(), 1); }

        validate_openings_d_log_k(
            claim,
            &val, &addr_M_d, 
            &r_cycle, &r_cycle_prime, &r_address, 
            log_k, log_t, d
        );
    }
}