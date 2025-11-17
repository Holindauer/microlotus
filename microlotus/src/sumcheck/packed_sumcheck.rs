#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{fermat::FermatPrimeField, univariate_extension::UnivariateExtension, extension_field::ExtensionField, field::Field},
        pcs::ring_switching::unpack_mle,
        core::utils::inner_product,
    };
    use rand::{rngs::StdRng, SeedableRng};

    // K = Z_{257}[X]/(X^16-3), degree 16 extension of Z_{257} w/ |K|>2^128
    type F = FermatPrimeField;
    type K = UnivariateExtension<F>; 

    const KAPPA: usize = K::LOG_DEGREE;
    const SMALL_FIELD_LOG_N: usize = 12;
    const PACKED_LOG_N: usize = SMALL_FIELD_LOG_N - KAPPA;

    // Build univariate extension field elm w/ negative powers
    // b_0 + b_1 * x^-1 + b_2 * x^-2 + ... + b_15 * x^-15
    //
    // in our univariate extension field, all operations are modulo x^16 - 3
    // which gives the identity x^16 = 3. Though, for different constant terms
    // in the binomial modulus, this can be adjusted so long as x^16 - c remains
    // irreducible.
    //
    // So for the negative powers,
    //
    // x^16 = 3
    // (x^16)^-1 = 3^-1
    // x^-16 = 3^-1
    //
    // x^-1 = x^(15 - 16) = x^15 * x^-16 = x^15 * 3^-1
    // x^2 = x^(14 - 16) = x^14 * x^-16 = x^14 * 3^-1
    // ...
    // x^15 = x^(1 - 16) = x^1 * x^-16 = x^1 * 3^-1
    //
    // Or more generally,
    // x^i = x^(-i mod 16) * 3^-1
    #[inline(always)]
    fn invert_univariate_extension_powers(x: K, inverse_binomial_modulus_constant_term: F) -> K {
        let mut coeffs = [F::ZERO; 1 << K::LOG_DEGREE]; 
        coeffs[0] = x.coeffs[0]; // Y^0 term unaffected
        for i in 1..(1 << K::LOG_DEGREE) {
            coeffs[16 - i] = inverse_binomial_modulus_constant_term * x.coeffs[i];
        }
        K::new(coeffs)
    }

    fn invert_powers_of_elements_in_mle_over_univariate_extension_field(
        mle: &mut Vec<K>,
        inverse_binomial_modulus_constant_term: F
    ) {
        for i in 0..mle.len() {
            mle[i] = invert_univariate_extension_powers(mle[i], inverse_binomial_modulus_constant_term);
        }
    }

    #[test]
    fn test_packed_sum() {
        let mut rng = StdRng::seed_from_u64(0);

        let packed_mle_a = (0..(1 << PACKED_LOG_N)).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let packed_mle_b = (0..(1 << PACKED_LOG_N)).map(|_| K::random(&mut rng)).collect::<Vec<K>>();

        let unpacked_mle_a = unpack_mle(&packed_mle_a);
        let unpacked_mle_b_positive_powers = unpack_mle(&packed_mle_b);

        let sum_coeffs_positive_powers = inner_product(&unpacked_mle_a, &unpacked_mle_b_positive_powers);

        let three_inv = (F::ONE + F::ONE + F::ONE).invert();
        let mut packed_mle_b_negative_powers = packed_mle_b.clone();
        invert_powers_of_elements_in_mle_over_univariate_extension_field(
            &mut packed_mle_b_negative_powers, three_inv);

        let packed_sum_negative_powers: K = inner_product(&packed_mle_a, &packed_mle_b_negative_powers);
        let constant_term_sum_negative_powers = packed_sum_negative_powers.coeffs[0];

        assert_eq!(constant_term_sum_negative_powers, sum_coeffs_positive_powers);
    }

    #[test]
    fn test_packed_sum_and_unpacked_sum_are_related() {
        let mut rng = StdRng::seed_from_u64(0);

        // random packed mle
        let packed_mle = 
            (0..(1 << PACKED_LOG_N)).map(|_| K::random(&mut rng)).collect::<Vec<K>>();

        // sum the packed mle
        let packed_sum: K = packed_mle.iter().fold(K::ZERO, |sum, x| sum + *x);

        // unpack sub field elements of the sum over the packed mle
        let basis_decomposed_packed_sum: Vec<F> = 
            UnivariateExtension::<F>::basis_decompose(packed_sum).collect();

        // sum this decomposition
        let sum_of_basis_decomposed_packed_sum: F = 
            basis_decomposed_packed_sum.iter().fold(F::ZERO, |sum, x| sum + *x);

        // unpack the packed mle into its associated small field mle
        let small_field_mle: Vec<F> = unpack_mle(&packed_mle);

        // sum the small field mle
        let small_field_sum: F = small_field_mle.iter().fold(F::ZERO, |sum, x| sum + *x);

        assert_eq!(
            sum_of_basis_decomposed_packed_sum, 
            small_field_sum
        );
    }

    #[test]
    fn constant_term_of_product_matches_dot_prod_with_negative_powers() {
        let mut rng = StdRng::seed_from_u64(0);

        // two univariate extension field elements
        let a = K::random(&mut rng);
        let b_positive_powers = K::random(&mut rng);
    
        let three_inv = (F::ONE + F::ONE + F::ONE).invert();
        let b_negative_powers = invert_univariate_extension_powers(b_positive_powers, three_inv);

        // multiply the pos/neg power a b elements
        let product = a * b_negative_powers;
        let const_term = product.coeffs[0];

        // compute the dot product of the basefield coeffs of a and b
        let dot = inner_product(&a.coeffs.to_vec(), &b_positive_powers.coeffs.to_vec());
    
        assert_eq!(const_term, dot);
    }
}