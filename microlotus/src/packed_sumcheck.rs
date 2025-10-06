#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{fermat::FermatPrimeField, univariate_extension::UnivariateExtension, extension_field::ExtensionField, field::Field},
        pcs::large_to_small_field_mle,
        utils::{inner_product, tensor_expand, random_mle}
    };
    use rand::{rngs::StdRng, SeedableRng};

    // K = Z_{257}[X]/(X^16-3), degree 16 extension of Z_{257} w/ |K|>2^128
    type F = FermatPrimeField;
    type K = UnivariateExtension<F>; 

    const KAPPA: usize = K::LOG_DEGREE;
    const SMALL_FIELD_LOG_N: usize = 12;
    const PACKED_LOG_N: usize = SMALL_FIELD_LOG_N - KAPPA;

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
        let small_field_sum: F = 
            small_field_mle.iter().fold(F::ZERO, |sum, x| sum + *x);

        assert_eq!(
            sum_of_basis_decomposed_packed_sum, 
            small_field_sum
        );
    }
}