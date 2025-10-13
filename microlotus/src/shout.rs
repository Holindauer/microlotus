use crate::field::Field;

// invoked for first k variables in shout
#[allow(non_snake_case)]
pub fn round_message_k_variables<F: Field>(eq_r: &[F], addr_M: &[F], z: &[F]) -> [F; 3] {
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
pub fn round_message_j_variables<F: Field>(eq_r: &[F], addr_M: &[F], z: &[F]) -> [F; 3] {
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

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        circuit::example_circuit,
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        utils::{tensor_expand, inner_product, flatten_matrix},
    };

    type F = FermatTower<FermatPrimeField>;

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