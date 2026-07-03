use crate::field::field::Field;

/// Builds the LogUp multiplicity table of a witness vector with respect to a lookup table.
pub fn multiplicity_table<F: Field>(witness: &[F], table: &[F]) -> Vec<F> {
    let mut multiplicity_table = vec![F::ZERO; table.len()];

    for w in witness {
        for (t, table_entry) in table.iter().enumerate() {
            if *w == *table_entry {
                multiplicity_table[t] += F::ONE;
            }
        }
    }

    multiplicity_table
}

#[cfg(test)]
#[allow(non_snake_case)]
mod tests {
    use super::*;
    use crate::{
        core::{
            test_utils::random_mle,
            utils::{batch_invert, tensor_expand},
        },
        field::{
            FalconOddPrimeTower16, extension_field::ExtensionField, falcon::Fp12289, field::Field,
        },
    };
    use rand::{SeedableRng, rngs::StdRng};
    use std::collections::HashSet;

    type F = Fp12289;
    type K = FalconOddPrimeTower16;

    const FALCON_MODULUS: usize = 12289;

    #[test]
    fn test_logup_single_column_sumcheck_identity() {
        let mut rng = StdRng::seed_from_u64(0);

        let n = 10;
        let witness = random_mle::<F>(&mut rng, n);
        let table: Vec<F> = (0..FALCON_MODULUS).map(|i| Fp12289(i as u16)).collect();
        let m = multiplicity_table(&witness, &table);
        let gamma = K::random(&mut rng);

        // for i in 0..n,  h_w[i] = 1/(γ + w_i),
        let phi_witness: Vec<K> = witness.iter().map(|w| gamma + K::lift(*w)).collect();
        let h_w = batch_invert(&phi_witness);

        // for i in |F_q|, h_t[i] = m_i/(γ + t_i)
        let phi_table: Vec<K> = table.iter().map(|t| gamma + K::lift(*t)).collect();
        let h_t: Vec<K> = batch_invert(&phi_table)
            .into_iter()
            .zip(m.iter())
            .map(|(inv, &mx)| K::lift(mx) * inv)
            .collect();

        // check the h_w, h_t tables are well formed in the field
        for i in 0..h_w.len() {
            assert_eq!(h_w[i] * phi_witness[i] - K::ONE, K::ZERO);
        }
        for i in 0..h_t.len() {
            assert_eq!(h_t[i] * phi_table[i] - K::lift(m[i]), K::ZERO);
        }

        // check sum claim equality
        let direct_sum_w: K = h_w.iter().copied().fold(K::ZERO, |acc, x| acc + x);
        let direct_sum_t: K = h_t.iter().copied().fold(K::ZERO, |acc, x| acc + x);
        assert_eq!(direct_sum_w, direct_sum_t);

        // Q(x) = h_w(x) + λ·eq(z,x)·(h_w(x)·(γ + w(x)) − 1)
        let z: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
        let eq_z = tensor_expand(&z);
        let lambda = K::random(&mut rng);

        // test sum direct from the relavant oracles
        let mut sum_w = K::ZERO;
        for i in 0..(1 << n) {
            sum_w += h_w[i] + lambda * eq_z[i] * (h_w[i] * phi_witness[i] - K::ONE);
        }
        assert_eq!(sum_w, direct_sum_w);
    }

    #[test]
    fn test_logup_rational_identity() {
        let mut rng = StdRng::seed_from_u64(0);

        let n = 10;
        let witness = random_mle::<F>(&mut rng, n);

        // the table in this case is just the enumeration of field elements
        // the field used for this test is small enough that this is feasible
        let table = (0..FALCON_MODULUS)
            .map(|i| Fp12289(i as u16))
            .collect::<Vec<F>>();
        let m = multiplicity_table(&witness, &table);

        let gamma = K::random(&mut rng);

        // sum_{i in 2^n} 1 / (gamma + w_i)
        let mut lddx_sum_from_witness = K::ZERO;
        for w in witness {
            lddx_sum_from_witness += (gamma + K::lift(w)).invert();
        }

        // sum_{x in H} m(x) / (gamma + t(x))
        let mut lddx_sum_from_table = K::ZERO;
        for x in 0..table.len() {
            if m[x] == F::ZERO {
                continue;
            }
            lddx_sum_from_table += K::lift(m[x]) * (gamma + K::lift(table[x])).invert();
        }

        assert_eq!(lddx_sum_from_witness, lddx_sum_from_table);
    }

    #[test]
    fn test_multiplicity_function() {
        let mut rng = StdRng::seed_from_u64(0);

        let n = 10;
        let witness = random_mle::<F>(&mut rng, n);

        // the table in this case is just the enumeration of all field elements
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
        // it will be out of order, but should match as a multiset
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
