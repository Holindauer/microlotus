use crate::field::{field::Field, falcon::Fp12289};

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

const FALCON_Q: u16 = 12289;
const LIMB_BITS: u32 = 9;

/// center coefficients over the range [0, q/2), taking their absolute value
pub fn falcon_signature_coeff_unsigned_magnitude(coeff_int_value: u16) -> u16 {
    match coeff_int_value <= FALCON_Q / 2 {
        true => coeff_int_value,
        false => FALCON_Q - coeff_int_value,
    }
}

/// decompose into 3 u16 limbs from a maximum 26 bit unsigned integer
pub fn limb_decompose_over_unit(x: u32) -> [u16; 3] {
    [
        (x % (1 << LIMB_BITS)) as u16, 
        ((x / (1 << LIMB_BITS)) % (1 << LIMB_BITS)) as u16, 
        ((x / ((1 << LIMB_BITS))) / (1 << LIMB_BITS)) as u16
    ]
}

/// converts an Fp12289 coefficient into a 3-limb decomposition 
/// representing the squared normalized unsigned magnitude
pub fn limb_decomposed_squared_normalized_coeff_map(coeff: Fp12289) -> [Fp12289; 3] {
    let limbs = limb_decompose_over_unit(
        (falcon_signature_coeff_unsigned_magnitude(coeff.0) as u32).pow(2)
    );
    [Fp12289(limbs[0]), Fp12289(limbs[1]), Fp12289(limbs[2])]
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
        ring_iop::test_vectors::falcon_multisig as tv,
    };
    use rand::{SeedableRng, rngs::StdRng};
    use std::collections::HashSet;

    type F = Fp12289;
    type K = FalconOddPrimeTower16;

    #[test]
    fn test_logup_non_interactive_valid() {
        let mut rng = StdRng::seed_from_u64(0);

        // one Falcon signature: s0 || s1 (512 + 512 coeffs)
        let log_n = (tv::RING_DEGREE.ilog2() + 1) as usize;
        let n = 1 << log_n;
        assert_eq!(log_n, 10);
        assert_eq!(n, 2 * 512);

        // load one signature from the test vectors
        let witness: Vec<F> = tv::S0[0]
            .iter()
            .chain(tv::S1[0].iter())
            .map(|&c| Fp12289(c))
            .collect();
        assert_eq!(witness.len(), n);

        let table: Vec<F> = (0..FALCON_Q).map(|i| Fp12289(i as u16)).collect();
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
        let z: Vec<K> = (0..log_n).map(|_| K::random(&mut rng)).collect();
        let eq_z = tensor_expand(&z);
        let lambda = K::random(&mut rng);

        // test sum direct from the relevant oracles
        let mut sum_w = K::ZERO;
        for i in 0..n {
            sum_w += h_w[i] + lambda * eq_z[i] * (h_w[i] * phi_witness[i] - K::ONE);
        }
        assert_eq!(sum_w, direct_sum_w);
    }

    #[test]
    fn test_logup_single_column_sumcheck_identity() {
        let mut rng = StdRng::seed_from_u64(0);

        let n = 10;
        let witness = random_mle::<F>(&mut rng, n);
        let table: Vec<F> = (0..FALCON_Q).map(|i| Fp12289(i as u16)).collect();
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
        let table = (0..FALCON_Q)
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
        let table = (0..FALCON_Q)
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

    #[test]
    fn test_limb_decompose_recompose_all_field_elements() {
        const LIMB_UNIT: u32 = 1 << 9;
        for i in 0..FALCON_Q {
            let coeff = Fp12289(i as u16);
            let expected_mag = falcon_signature_coeff_unsigned_magnitude(coeff.0);

            let squared = (expected_mag as u32) * (expected_mag as u32);
            let limbs = limb_decompose_over_unit(squared);
            let [l0, l1, l2] = limbs;
            let recomposed =
                l0 as u32 + LIMB_UNIT * l1 as u32 + LIMB_UNIT * LIMB_UNIT * l2 as u32;
            assert_eq!(recomposed, squared);

            let mapped_limbs = limb_decomposed_squared_normalized_coeff_map(coeff);
            assert_eq!(mapped_limbs, [Fp12289(limbs[0]), Fp12289(limbs[1]), Fp12289(limbs[2])]);

            let recovered_squared = mapped_limbs[0].0 as u32
                + LIMB_UNIT * mapped_limbs[1].0 as u32
                + LIMB_UNIT * LIMB_UNIT * mapped_limbs[2].0 as u32;
            let recovered_mag = (recovered_squared as f64).sqrt() as u32;
            assert_eq!(recovered_mag * recovered_mag, recovered_squared);
            assert_eq!(recovered_mag as u16, expected_mag);
        }
    }
}
