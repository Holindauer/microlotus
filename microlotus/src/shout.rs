use crate::field::Field;
use crate::speedy_spartan::{round_message, check_round_msg_consistency_cubic};
use crate::utils::fold_mle_low_to_high;
use crate::sumcheck::{check_round_msg_consistency_quadratic};

// flattens an m x n matrix into a vector of length m*n
#[allow(non_snake_case)]
pub fn flatten_matrix<F: Field>(M: &Vec<Vec<F>>) -> Vec<F> {
    let (m, n) = (M.len(), M[0].len());
    let mut v = vec![F::ZERO; m*n];
    for j in 0..m {
        for k in 0..n { v[j*n + k] = M[j][k]; }
    }
    v
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        circuit::example_circuit,
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        utils::{tensor_expand, inner_product},
    };

    type F = FermatTower<FermatPrimeField>;

    // invoked for first k variables in shout
    #[allow(non_snake_case)]
    fn round_message_k_variables<F: Field>(eq_r: &[F], addr_M: &[F], z: &[F]) -> [F; 3] {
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

                let a0 = row[k_lo];
                let a1 = row[k_hi];
                let da = a1 - a0;

                let z0 = z[k_lo];
                let z1 = z[k_hi];
                let dz = z1 - z0;

                // g(0), g(1)
                g0 += e * a0 * z0;
                g1 += e * a1 * z1;

                // g(2) = e * (a0 + 2*da) * (z0 + 2*dz)
                g2 += e * (a0 + two * da) * (z0 + two * dz);
            }
        }

        [g0, g1, g2]
    }

    // invoked for the remaining j variables in shout
    #[allow(non_snake_case)]
    fn round_message_j_variables<F: Field>(eq_r: &[F], addr_M: &[F], z: &[F]) -> [F; 3] {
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
            let de = e1 - e0;

            let row0 = &addr_M[j_lo * n .. (j_lo + 1) * n];
            let row1 = &addr_M[j_hi * n .. (j_hi + 1) * n];

            for k in 0..n {
                let a0 = row0[k];
                let a1 = row1[k];
                let da = a1 - a0;

                let zk = z[k]; // constant in this round

                // g(0), g(1)
                g0 += e0 * a0 * zk;
                g1 += e1 * a1 * zk;

                // g(2) = (e0 + 2*de) * (a0 + 2*da) * zk
                g2 += (e0 + two * de) * (a0 + two * da) * zk;
            }
        }

        [g0, g1, g2]
    }

    #[allow(non_snake_case)]
    #[test]
    fn test_speedy_spartan_shout() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // ! pre-processing phase produces: 
        // - A,B,C matrices where each row is a one hot vector that
        //   indexes an element from the witness vector 
        // - q_l, q_r, q_o, q_m, q_c polynomials which determine the 
        //   wiring of the circuit. These polynomials select the type
        //   of operation to perform across the circuit
        // - addr_A, addr_B, addr_C vectors representing the mle of the 
        //   A, B, C matrices (flattened)
        let circuit = example_circuit::<F>();

        let A = circuit.A;
        let B = circuit.B;
        let C = circuit.C;

        let q_l = circuit.q_l;
        let q_r = circuit.q_r;
        let q_o = circuit.q_o;
        let q_m = circuit.q_m;
        let q_c = circuit.q_c;

        let addr_A = flatten_matrix(&A);
        let addr_B = flatten_matrix(&B);
        let addr_C = flatten_matrix(&C);

        let m = A.len();             // num constraints
        let n = A[0].len();  // num witness elms + io
        let s = m.ilog2() as usize;
        let s_prime = n.ilog2() as usize;

        // ! Online phase:

        // ! Step 1:
        // The prover purports a witness (lookup table) that satisfies the circuit
        let lookup_table = circuit.z;
        let n = lookup_table.len();  // num witness elms + io
        // TODO commit to the witness here

        // ! Step 2:
        // The verifier samples \tau, and sends to the prover
        let tau = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let mut eq_tau = tensor_expand(&tau);        

        // ! Step 3:
        // The prover and verifier engage in a zerocheck protocol on f(x) to ensure that 
        // the circuit is satisfied at every row, ie the wiring for the provers witness 
        // correctly produces zero across all rows
        //
        // sumcheck claim:
        // 0 = \sum_{x \in \{0,1\}^s} f(x) * eq(x, \tau)
        //  f(x) =  q_l(x)*zA(x) + q_r(x)*zB(x) + q_o(x)*zC(x) + q_m(x)*zA(x)*zB(x) + q_c(x)
        //
        // This reduces to eval claim f(r) * eq(r, \tau) = c 

        // zA, zB, zC are mle of Az, Bz, Cz
        let mut zA = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + A[i][j] * lookup_table[j])).collect::<Vec<F>>();
        let mut zB = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + B[i][j] * lookup_table[j])).collect::<Vec<F>>();
        let mut zC = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + C[i][j] * lookup_table[j])).collect::<Vec<F>>();
            
        // sumcheck challenges
        let r = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_r = tensor_expand(&r);

        // compute zerocheck claim
        let mut claim = F::ZERO;
        for x in 0..(1 << s) {
            claim += q_l[x] * zA[x] +
                q_r[x] * zB[x] +
                q_o[x] * zC[x] +
                q_m[x] * zA[x] * zB[x] +
                q_c[x];
        }
        assert_eq!(claim, F::ZERO); // valid circuit is zero across domain

        let (mut zA_fold, mut zB_fold, mut zC_fold) = (zA.clone(), zB.clone(), zC.clone());
        let (mut q_l_fold, mut q_r_fold, mut q_o_fold, mut q_m_fold, mut q_c_fold) = (q_l.clone(), q_r.clone(), q_o.clone(), q_m.clone(), q_c.clone());
        let mut eq_tau_fold = eq_tau.clone();

        // compute z_A(r), z_B(r), z_C(r), q_l(r), q_r(r), q_o(r), q_m(r), q_c(r)
        for i in 0..s {
            // compute the round message
            let g = round_message(&zA_fold, &zB_fold, &zC_fold, &q_l_fold, &q_r_fold, &q_o_fold, &q_m_fold, &q_c_fold);
            claim = check_round_msg_consistency_cubic(&g, claim, r[i]);

            // fold each mle
            fold_mle_low_to_high(&mut zA_fold, r[i]);
            fold_mle_low_to_high(&mut zB_fold, r[i]);
            fold_mle_low_to_high(&mut zC_fold, r[i]);
            fold_mle_low_to_high(&mut q_l_fold, r[i]);
            fold_mle_low_to_high(&mut q_r_fold, r[i]);
            fold_mle_low_to_high(&mut q_o_fold, r[i]);
            fold_mle_low_to_high(&mut q_m_fold, r[i]);
            fold_mle_low_to_high(&mut q_c_fold, r[i]);
            fold_mle_low_to_high(&mut eq_tau_fold, r[i]);
        }
        for folded in [&eq_tau_fold, &zA_fold, &zB_fold, &zC_fold, &q_l_fold, &q_r_fold, &q_o_fold, &q_m_fold, &q_c_fold] {
            assert_eq!(folded.len(), 1);
        }

        // c is the final sumcheck claim, f(r) * eq(r, \tau)
        let c = eq_tau_fold[0] * (
            q_l_fold[0] * zA_fold[0] + 
            q_r_fold[0] * zB_fold[0] + 
            q_o_fold[0] * zC_fold[0] + 
            q_m_fold[0] * zA_fold[0] * zB_fold[0] + 
            q_c_fold[0]
        );

        // TODO verifier checks this...

        // ! Step 4: 
        // prover sends vA <- ~zA(r), vB <- ~zB(r), vC <- ~zC(r)
        let vA = inner_product(&eq_r, &zA);
        let vB = inner_product(&eq_r, &zB);
        let vC = inner_product(&eq_r, &zC);

        // ! Step 5:
        // verifier computes vl <- ~q_l(r), vr <- ~q_r(r), vo <- ~q_o(r), vm <- ~q_m(r), vc <- ~q_c(r)
        // and checks that c = e (vl * vA + vr * vB + vo * vC + vm * vA * vB + vc)
        // where e = eq(r, \tau)
        let vl = inner_product(&eq_r, &q_l);
        let vr = inner_product(&eq_r, &q_r);
        let vo = inner_product(&eq_r, &q_o);
        let vm = inner_product(&eq_r, &q_m);
        let vc = inner_product(&eq_r, &q_c);

        let e = inner_product(&eq_r, &eq_tau);

        assert_eq!(c, e * (vl * vA + vr * vB + vo * vC + vm * vA * vB + vc));

        // ! Step 6
        // apply shout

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

        let mut lookup_table_fold = lookup_table.clone();
        let mut addr_A_fold = addr_A.clone();
        let mut eq_r_fold = eq_r.clone();
        let r_address: Vec<F> = (0..s_prime).map(|_| F::random(&mut rng)).collect();
        let r_cycle: Vec<F> = (0..s_prime).map(|_| F::random(&mut rng)).collect();

        // first log(K) rounds
        let mut claim_A = vA;
        for i in 0..s_prime {
            println!("round {}", i);
            let g = round_message_k_variables(&eq_r_fold, &addr_A_fold, &lookup_table_fold);
            claim_A = check_round_msg_consistency_quadratic(&g, claim_A, r_address[i]);

            fold_mle_low_to_high(&mut lookup_table_fold, r_address[i]);
            fold_mle_low_to_high(&mut addr_A_fold, r_address[i]);
        }

        // after the first log(K) rounds, the lookup table should be folded completely
        // the addr_A polynomial should be half the vars and should match the eq
        assert_eq!(lookup_table_fold.len(), 1);
        assert_eq!(addr_A_fold.len(), 1 << s_prime);
        assert_eq!(eq_r.len(), addr_A_fold.len());

        println!("size of lookup_table_fold: {}", lookup_table_fold.len());
        println!("size of addr_A_fold: {}", addr_A_fold.len());

        for i in 0..s {
            println!("round {}", i);

            let g = round_message_j_variables(&eq_r_fold, &addr_A_fold, &lookup_table_fold);
            claim_A = check_round_msg_consistency_quadratic(&g, claim_A, r_cycle[i]);

            fold_mle_low_to_high(&mut eq_r_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut addr_A_fold, r_cycle[i]);
        }

        // everything has been folded completely
        assert_eq!(eq_r_fold.len(), 1);          // eq_r(r_cycle)
        assert_eq!(addr_A_fold.len(), 1);       // addr_A(r_address, r_cycle)
        assert_eq!(lookup_table_fold.len(), 1); // lookup_table(r_address)


        let eq_r_cycle = tensor_expand(&r_cycle);
        let eq_r_address = tensor_expand(&r_address);

        let mut r_cycle_concat_r_address = r_address.clone();
        r_cycle_concat_r_address.extend(&r_cycle);

        let eq_r_concat_r_cycle_r_address = tensor_expand(&r_cycle_concat_r_address);

        let eq_r_at_r_cycle  = inner_product(&eq_r, &eq_r_cycle); //eq_r_fold[0];
        let addr_A_at_r_address_r_cycle = inner_product(&addr_A, &eq_r_concat_r_cycle_r_address);
        let lookup_table_at_r_address = inner_product(&lookup_table, &eq_r_address);

        let true_final_claim = eq_r_at_r_cycle * addr_A_at_r_address_r_cycle * lookup_table_at_r_address;

        let final_claim = eq_r_fold[0] * addr_A_fold[0] * lookup_table_fold[0];
        assert_eq!(claim_A, final_claim);
        assert_eq!(final_claim, true_final_claim);
    }


    // d=1
    #[allow(non_snake_case)]
    #[test]
    fn test_address_polynomials() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_circuit::<F>();

        let lookup_table = circuit.z;

        let A = circuit.A;
        let B = circuit.B;
        let C = circuit.C;

        let m = A.len();             // num constraints
        let n = lookup_table.len();  // num witness elms + io
        let s = m.ilog2() as usize;


        // z_A, z_B, z_C are mle of Az, Bz, Cz
        let z_A = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + A[i][j] * lookup_table[j])).collect::<Vec<F>>();
        let z_B = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + B[i][j] * lookup_table[j])).collect::<Vec<F>>();
        let z_C = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + C[i][j] * lookup_table[j])).collect::<Vec<F>>();
            
        // these are the random challenges sampled by the verifier for the speedy spartan sumcheck
        let r = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_r = tensor_expand(&r);

        let vA = inner_product(&eq_r, &z_A);
        let vB = inner_product(&eq_r, &z_B);
        let vC = inner_product(&eq_r, &z_C);

        let addr_A = flatten_matrix(&A);
        let addr_B = flatten_matrix(&B);
        let addr_C = flatten_matrix(&C);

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