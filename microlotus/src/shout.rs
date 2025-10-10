#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        circuit::example_circuit,
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        utils::{tensor_expand, inner_product},
//         fri::FRI, random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak,
    };

    type F = FermatTower<FermatPrimeField>;

    // K is the size of the lookup table
    const LOG_K: usize = 3;
    const K: usize = 1 << LOG_K; 

    // T is the number of cycles needed to perform each read across
    // the gate evaluations
    const NUM_INPUTS: usize = 2;
    const T: usize = 2 * (K - NUM_INPUTS); 

    const LOG_INV_RATE: usize = 1;


    // d=1
    #[allow(non_snake_case)]
    #[test]
    fn test_address_polynomials() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_circuit::<F>();

        let addr_A = circuit.addr_A;
        let addr_B = circuit.addr_B;
        let addr_C = circuit.addr_C;

        let lookup_table = circuit.z;

        let A = circuit.A;
        let B = circuit.B;
        let C = circuit.C;

        let m = A.len();             // num constraints
        let n = lookup_table.len();  // num witness elms + io
        let s = m.ilog2() as usize;


        // z_A, z_B, z_C are mle of Az, Bz, Cz
        let mut z_A = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + A[i][j] * lookup_table[j])).collect::<Vec<F>>();
        let mut z_B = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + B[i][j] * lookup_table[j])).collect::<Vec<F>>();
        let mut z_C = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + C[i][j] * lookup_table[j])).collect::<Vec<F>>();
            
        // these are the random challenges sampled by the verifier for the speedy spartan sumcheck
        let r = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_r = tensor_expand(&r);

        let vA = inner_product(&eq_r, &z_A);
        let vB = inner_product(&eq_r, &z_B);
        let vC = inner_product(&eq_r, &z_C);

        // TODO sumcheck on vM = eq(r, j) * addr_M(k, j) * z(k) for M in {A,B,C}
    }
}