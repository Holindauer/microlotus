#[cfg(test)]
#[allow(non_snake_case)]
mod tests {
    use crate::{
        core::{test_utils::random_mle},
        field::{falcon::Fp12289, field::Field, FalconOddPrimeTower16},
    };
    use rand::{SeedableRng, rngs::StdRng};
    use std::collections::HashSet;

    type F = Fp12289;
    type K = FalconOddPrimeTower16;
    
    /// Builds the LogUp multiplicity table of a witness vector with respect to a lookup table 
    fn multiplicity_table<F: Field>(witness: &[F], table: &[F]) -> Vec<F> {

        let mut multiplicity_table = vec![F::ZERO; table.len()];

        for w in witness {
            for t in 0..table.len() {
                if *w == table[t] {
                    multiplicity_table[t] = multiplicity_table[t] + F::ONE;
                }
            }
        }

        multiplicity_table
    }

    #[test]
    fn test_logup_rational_identity() {
        const FALCON_MODULUS: u32 = 12289;
        let mut rng = StdRng::seed_from_u64(0);

        let n = 10;
        let witness = random_mle::<F>(&mut rng, n);

        // the table in this case is just the enumeration of field elements
        // the field used for this test is small enough that this is feasible
        let table = (0..FALCON_MODULUS)
            .map(|i| Fp12289(i as u16))
            .collect::<Vec<F>>();

        let m = multiplicity_table(&witness, &table);


        let gamma = F::random(&mut rng);

        // sum_{i in 2^n} 1 / (gamma + w_i)
        let mut lddx_sum_from_witness = F::ZERO;
        for w in witness {
            lddx_sum_from_witness += (gamma + w).invert();
        }

        // sum_{x in H} m(x) / (gamma + t(x))
        let mut lddx_sum_from_table = F::ZERO;
        for x in 0..table.len() {
            if m[x] == F::ZERO {
                continue;
            }
            lddx_sum_from_table += m[x] * (gamma + table[x]).invert();
        }

        assert_eq!(lddx_sum_from_witness, lddx_sum_from_table);
    }

    #[test]
    fn test_multiplicity_function() {
        const FALCON_MODULUS: u32 = 12289;
        let mut rng = StdRng::seed_from_u64(0);

        let n = 10;
        let witness = random_mle::<F>(&mut rng, n);

        // the table in this case is just the enumeration of field elements
        // the field used for this test is small enough that this is feasible
        let table = (0..FALCON_MODULUS)
            .map(|i| Fp12289(i as u16))
            .collect::<Vec<F>>();

        let m = multiplicity_table(&witness, &table);

        let mut multiplicity_table_sum = F::ZERO;
        let mut remembered: HashSet<F> = HashSet::new();

        for w in witness.clone() {
            let w_integer_value = w.0 as u32;
            if remembered.contains(&w) {
                continue;
            }
            remembered.insert(w);

            multiplicity_table_sum += m[w_integer_value as usize];
        }

        // multiplicity table sum should be equal to the size of the witness
        assert_eq!(multiplicity_table_sum, Fp12289(witness.len() as u16));


        // can we reproduce the witness from the multiplicity table?
        // out of order, but should match as a multiset
        let mut reproduced_witness = Vec::with_capacity(witness.len());
        for (i, m) in m.iter().enumerate() {
            let value = Fp12289(i as u16);
            for _ in 0..m.0 as usize {
                reproduced_witness.push(value);
            }
        }

        // sort original and reproduced witness to test multiset equality
        let mut original_witness = witness;
        original_witness.sort_by_key(|x| x.0);
        reproduced_witness.sort_by_key(|x| x.0);
        assert_eq!(original_witness, reproduced_witness);
    }
}