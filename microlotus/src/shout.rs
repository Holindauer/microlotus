use crate::field::Field;
use crate::speedy_spartan::{round_message, check_round_msg_consistency_cubic};
use crate::utils::fold_mle_low_to_high;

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
        let s = m.ilog2() as usize;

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


        // // actual sumcheck
        // for j in 0..m {
        //     for k in 0..n {

        //     }
        // }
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