use crate::{
    core::utils::{Error, inner_product},
    field::{extension_field::ExtensionField, field::Field},
    sumcheck::{
        bivariate_mlecheck::BivariateMLECheckProver,
        sumcheck::{FoldDirection, SumcheckProver},
    },
};
use std::marker::PhantomData;

/// Assumes a unviariate extension field
#[derive(Clone, Debug)]
pub struct PackedSumcheck<F, K>
where
    F: Field,
    K: ExtensionField<F>,
{
    mlecheck_prover: BivariateMLECheckProver<K>,
    unpacked_claim: F,
    _phantom: PhantomData<(F, K)>,
}

/// NOTE: the verify will need to check that the packed and unpacked claims are consistent
impl<F, K> PackedSumcheck<F, K>
where
    F: Field,
    K: ExtensionField<F>,
{
    pub fn new(
        packed_mle_a: Vec<K>,
        packed_mle_b: Vec<K>,
        unpacked_claim: F,
        fold_direction: FoldDirection,
    ) -> Self {
        // create mle b w/ negative powers for each ext field elm
        let three_inv = (F::ONE + F::ONE + F::ONE).invert();
        let mut packed_mle_b_negative_powers = packed_mle_b.clone();
        invert_powers_of_elements_in_mle_over_univariate_extension_field(
            &mut packed_mle_b_negative_powers,
            three_inv,
        );

        // sanity check that the constant term of the packed sum where b has negative powers
        // matches the original unpacked claim
        let packed_sum_negative_powers: K =
            inner_product(&packed_mle_a, &packed_mle_b_negative_powers);
        let constant_term_sum_negative_powers = packed_sum_negative_powers.first_basis_element();

        assert_eq!(constant_term_sum_negative_powers, unpacked_claim);

        let mlecheck_prover = BivariateMLECheckProver::new(
            packed_mle_a,
            packed_mle_b_negative_powers,
            packed_sum_negative_powers,
            fold_direction,
        );

        Self {
            mlecheck_prover,
            unpacked_claim,
            _phantom: PhantomData,
        }
    }

    pub fn unpacked_claim(&self) -> F {
        self.unpacked_claim
    }

    pub fn packed_claim(&self) -> K {
        self.mlecheck_prover.claim
    }
}

// The underlying sumcheck is unchanged aside in the packed sumcheck protocol
impl<F, K> SumcheckProver<K> for PackedSumcheck<F, K>
where
    F: Field,
    K: ExtensionField<F>,
{
    fn execute(&mut self) -> Result<Vec<K>, Error> {
        self.mlecheck_prover.execute()
    }

    fn fold(&mut self, challenge: K) -> Result<(), Error> {
        self.mlecheck_prover.fold(challenge)
    }

    fn finalize(self) -> Result<Vec<K>, Error> {
        self.mlecheck_prover.finalize()
    }
}

pub fn invert_powers_of_elements_in_mle_over_univariate_extension_field<
    F: Field,
    K: ExtensionField<F>,
>(
    mle: &mut Vec<K>,
    inverse_binomial_modulus_constant_term: F,
) {
    for i in 0..mle.len() {
        mle[i] =
            K::invert_univariate_extension_powers(mle[i], inverse_binomial_modulus_constant_term);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{test_utils::random_mle, utils::inner_product},
        field::{
            extension_field::ExtensionField, fermat::Fp257, field::Field,
            univariate_extension::UnivariateExtension,
        },
        pcs::ring_switching::unpack_mle,
        sumcheck::sumcheck::check_round_msg_consistency_quadratic,
    };
    use rand::{SeedableRng, rngs::StdRng};

    // K = Z_{257}[X]/(X^16-3), degree 16 extension of Z_{257} w/ |K|>2^128
    type F = Fp257;
    type K = UnivariateExtension<F>;

    const KAPPA: usize = K::LOG_DEGREE;
    const SMALL_FIELD_LOG_N: usize = 12;
    const PACKED_LOG_N: usize = SMALL_FIELD_LOG_N - KAPPA;

    // drives the sumcheck interactive protocol, returning the final round message
    fn run_packed_sumcheck_interactive(valid_claim: bool) {
        let mut rng = StdRng::seed_from_u64(0);

        let packed_mle_a = random_mle::<K>(&mut rng, PACKED_LOG_N);
        let packed_mle_b = random_mle::<K>(&mut rng, PACKED_LOG_N);

        let unpacked_mle_a = unpack_mle(&packed_mle_a);
        let unpacked_mle_b = unpack_mle(&packed_mle_b);

        let unpacked_claim = inner_product(&unpacked_mle_a, &unpacked_mle_b);

        let mut prover = PackedSumcheck::new(
            packed_mle_a,
            packed_mle_b,
            unpacked_claim,
            FoldDirection::HighToLow,
        );

        let packed_claim = prover.packed_claim();
        let packed_claim_constant_coeff = packed_claim.first_basis_element();
        let unpacked_claim = prover.unpacked_claim();
        assert_eq!(packed_claim_constant_coeff, unpacked_claim);

        let challenges = (0..PACKED_LOG_N)
            .map(|_| K::random(&mut rng))
            .collect::<Vec<_>>();

        let mut claim = if valid_claim {
            prover.packed_claim()
        } else {
            prover.packed_claim() + K::ONE
        };

        for round in 0..PACKED_LOG_N {
            let g = prover.execute().unwrap();
            let next_claim = check_round_msg_consistency_quadratic(&g, claim, challenges[round]);
            prover.fold(challenges[round]).unwrap();
            claim = next_claim;
        }

        // final sumcheck check
        let final_msg = prover.finalize().unwrap();
        let final_claim = final_msg[0] * final_msg[1];
        assert_eq!(final_claim, claim, "final product check failed");
    }

    #[test]
    fn test_packed_sumcheck_non_interactive_valid() {
        run_packed_sumcheck_interactive(true);
    }

    #[test]
    #[should_panic]
    fn test_packed_sumcheck_non_interactive_invalid() {
        run_packed_sumcheck_interactive(false);
    }

    #[test]
    fn test_packed_sum() {
        let mut rng = StdRng::seed_from_u64(0);

        let packed_mle_a = random_mle::<K>(&mut rng, PACKED_LOG_N);
        let packed_mle_b = random_mle::<K>(&mut rng, PACKED_LOG_N);

        let unpacked_mle_a = unpack_mle(&packed_mle_a);
        let unpacked_mle_b_positive_powers = unpack_mle(&packed_mle_b);

        let sum_coeffs_positive_powers =
            inner_product(&unpacked_mle_a, &unpacked_mle_b_positive_powers);

        let three_inv = (F::ONE + F::ONE + F::ONE).invert();
        let mut packed_mle_b_negative_powers = packed_mle_b.clone();
        invert_powers_of_elements_in_mle_over_univariate_extension_field(
            &mut packed_mle_b_negative_powers,
            three_inv,
        );

        let packed_sum_negative_powers: K =
            inner_product(&packed_mle_a, &packed_mle_b_negative_powers);
        let constant_term_sum_negative_powers = packed_sum_negative_powers.coeffs[0];

        assert_eq!(
            constant_term_sum_negative_powers,
            sum_coeffs_positive_powers
        );
    }

    #[test]
    fn test_packed_sum_and_unpacked_sum_are_related() {
        let mut rng = StdRng::seed_from_u64(0);

        // random packed mle
        let packed_mle = random_mle::<K>(&mut rng, PACKED_LOG_N);

        // sum the packed mle
        let packed_sum: K = packed_mle.iter().fold(K::ZERO, |sum, x| sum + *x);

        // unpack sub field elements of the sum over the packed mle
        let basis_decomposed_packed_sum: Vec<F> =
            UnivariateExtension::<F>::basis_decompose(packed_sum).collect();

        // sum this decomposition
        let sum_of_basis_decomposed_packed_sum: F = basis_decomposed_packed_sum
            .iter()
            .fold(F::ZERO, |sum, x| sum + *x);

        // unpack the packed mle into its associated small field mle
        let small_field_mle: Vec<F> = unpack_mle(&packed_mle);

        // sum the small field mle
        let small_field_sum: F = small_field_mle.iter().fold(F::ZERO, |sum, x| sum + *x);

        assert_eq!(sum_of_basis_decomposed_packed_sum, small_field_sum);
    }

    #[test]
    fn constant_term_of_product_matches_dot_prod_with_negative_powers() {
        let mut rng = StdRng::seed_from_u64(0);

        // two univariate extension field elements
        let a = K::random(&mut rng);
        let b_positive_powers = K::random(&mut rng);

        let three_inv = (F::ONE + F::ONE + F::ONE).invert();
        let b_negative_powers = K::invert_univariate_extension_powers(b_positive_powers, three_inv);

        // multiply the pos/neg power a b elements
        let product = a * b_negative_powers;
        let const_term = product.coeffs[0];

        // compute the dot product of the basefield coeffs of a and b
        let dot = inner_product(&a.coeffs.to_vec(), &b_positive_powers.coeffs.to_vec());

        assert_eq!(const_term, dot);
    }
}
