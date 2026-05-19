use crate::field::field::Field;

// Extension field over a subfield SF
pub trait ExtensionField<SF: Field>: Field {
    // log degree of the extension field over the subfield
    const LOG_DEGREE: usize;

    // Lifts a subfield element to the extension field
    fn lift(f: SF) -> Self;

    // decomposes an extension field element into its subfield basis elements
    // returns an iterator over the subfield basis elements
    fn basis_decompose(f: Self) -> impl Iterator<Item = SF>;

    // recombines a vector of subfield elements into an extension field element
    fn recombine_bases(bases: Vec<SF>) -> Self;

    fn first_basis_element(&self) -> SF;

    // only for univariate extension fields
    fn invert_univariate_extension_powers(
        x: Self,
        inverse_binomial_modulus_constant_term: SF,
    ) -> Self;
}
