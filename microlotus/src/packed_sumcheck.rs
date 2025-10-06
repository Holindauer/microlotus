#[cfg(test)]
mod tests {
    use crate::{
        field::{fermat::FermatPrimeField, univariate_extension::UnivariateExtension, extension_field::ExtensionField, field::Field},
        pcs::large_to_small_field_mle,
        utils::{inner_product, random_mle},
    };
    use rand::{rngs::StdRng, SeedableRng};

    // K = Z_{257}[X]/(X^16-2), degree 16 extension of Z_{257} w/ |K|>2^128
    type F = FermatPrimeField;
    type K = UnivariateExtension<F>; 

    const KAPPA: usize = K::LOG_DEGREE;
    const SMALL_FIELD_LOG_N: usize = 12;
    const PACKED_LOG_N: usize = SMALL_FIELD_LOG_N - KAPPA;


    #[test]
    fn test_negative_powers() {
        let mut rng = StdRng::seed_from_u64(0);

        let f = K::random(&mut rng);
        let g = K::random(&mut rng);

        let f_coeffs: Vec<F> = f.coeffs.to_vec();
        let g_coeffs: Vec<F> = g.coeffs.to_vec();


        let dot = inner_product(&f_coeffs, &g_coeffs);
    }

    #[test]
    fn test_subfield_one_half() {
        let two = F::ONE + F::ONE;
        let one_half = two.invert();

        assert_eq!(one_half * two, F::ONE);
    }

    #[test]
    fn test() {
        let mut rng = StdRng::seed_from_u64(0);

        let log_n = 16;

        // a_0 + a_1 * x + a_2 * x^2 + ... + a_15 * x^15
        let a = K::random(&mut rng);

        // b_0 + b_1 * x^-1 + b_2 * x^-2 + ... + b_15 * x^-15
        //
        // in the univariate extension field, all operations are modulo x^16 - 2
        // which gives the identity x^16 = 2
        //
        // So for the negative powers,
        //
        // x^16 = 2
        // (x^16)^-1 = 2^-1
        // x^-16 = 2^-1
        //
        // x^-1 = x^(15 - 16) = x^15 * x^-16 = x^15 * 2^-1
        // x^2 = x^(14 - 16) = x^14 * x^-16 = x^14 * 2^-1
        // ...
        // x^15 = x^(1 - 16) = x^1 * x^-16 = x^1 * 2^-1
        //
        // Or more generally,
        // x^i = x^(-i mod 16) * 2^-1
        let mut b = K::random(&mut rng);

        let b_og = b.clone();

        let one_half = (F::ONE + F::ONE).invert();

        let mut c = [F::ZERO; 1 << K::LOG_DEGREE]; // 16
        c[0] = b_og.coeffs[0];
        for k in 1..(1 << K::LOG_DEGREE) {
            c[16 - k] = one_half * b_og.coeffs[k];
        }
        let b = K::new(c);
        

        let product = a * b;
        let const_term = product.coeffs[0];
        let dot = inner_product(&a.coeffs.to_vec(), &b_og.coeffs.to_vec());

        assert_eq!(const_term, dot);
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
        let small_field_mle: Vec<F> = large_to_small_field_mle(&packed_mle);

        // sum the small field mle
        let small_field_sum: F = small_field_mle.iter().fold(F::ZERO, |sum, x| sum + *x);

        assert_eq!(
            sum_of_basis_decomposed_packed_sum, 
            small_field_sum
        );
    }
}