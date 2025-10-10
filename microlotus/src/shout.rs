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

    // flattens an m x n matrix into a vector of length m*n
    #[allow(non_snake_case)]
    fn flatten_matrix<F: Field>(M: &Vec<Vec<F>>) -> Vec<F> {
        let (m, n) = (M.len(), M[0].len());
        let mut v = vec![F::ZERO; m*n];
        for j in 0..m {
            for k in 0..n { v[j*n + k] = M[j][k]; }
        }
        v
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