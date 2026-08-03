mod codec;
mod degree16;
mod degree4;
mod degree8;
mod subfield;

pub use degree4::{FalconOddPrimeTower4, OddPrimeTower4};
pub use degree8::{FalconOddPrimeTower8, OddPrimeTower8, tau3_mul_lazy_set};
pub use degree16::{
    FalconOddPrimeTower16, OddPrimeTower16, tau4_inv, tau4_mul_karatsuba_add,
    tau4_mul_karatsuba_set, tau4_mul_lazy_set,
};
pub use subfield::OddPrimeTowerSubfield;

use crate::field::{extension_field::ExtensionField, field::Field};

/// Operations shared by odd-prime tower extensions for optimized use in
/// protocols over odd-prime tower field extensions.
pub trait OddPrimeTowerExtension<SF: Field>: ExtensionField<SF> {
    /// Multiplication of a tower extension by scalars in the subfield is a polynomial
    /// multiplication by a scalar, which may be performed as a scaling of the coefficient
    /// vector, rather than the full karatsuba-style mul.
    fn scale_subfield(&self, scalar: SF) -> Self;

    /// Raw u64 coefficient accumulator for delayed-reduction sums.
    type Acc: Copy;
    fn zero_acc() -> Self::Acc;

    /// Add an unreduced tower product to `acc`. Inputs must be canonical.
    fn mul_lazy_acc(a: &Self, b: &Self, acc: &mut Self::Acc);
    const ACC_MUL_CAP: usize;

    /// Add a canonical tower element coefficientwise without reduction.
    fn add_acc(x: &Self, acc: &mut Self::Acc);

    /// Add a tower element times a subfield scalar without reduction.
    fn scale_subfield_acc(x: &Self, scalar: SF, acc: &mut Self::Acc);

    /// Reduce every accumulator coefficient modulo the subfield modulus.
    fn reduce_acc(acc: &Self::Acc) -> Self;

    /// Compute `lo + r·(hi−lo)` with one reduction per output coefficient.
    fn fold_step(lo: &Self, hi: &Self, r: &Self) -> Self;
}

#[cfg(test)]
pub(super) fn assert_accumulator_ops<SF, T>(rng: &mut impl rand::Rng)
where
    SF: OddPrimeTowerSubfield,
    T: OddPrimeTowerExtension<SF>,
{
    let mut mul_acc = T::zero_acc();
    let mut mul_eager = T::ZERO;
    let mut add_acc = T::zero_acc();
    let mut add_eager = T::ZERO;
    let mut scale_acc = T::zero_acc();
    let mut scale_eager = T::ZERO;

    for _ in 0..1_000 {
        let a = T::random(rng);
        let b = T::random(rng);
        T::mul_lazy_acc(&a, &b, &mut mul_acc);
        mul_eager += a * b;

        T::add_acc(&a, &mut add_acc);
        add_eager += a;

        let scalar = SF::random(rng);
        T::scale_subfield_acc(&a, scalar, &mut scale_acc);
        scale_eager += a * T::lift(scalar);
    }

    assert_eq!(T::reduce_acc(&mul_acc), mul_eager);
    assert_eq!(T::reduce_acc(&add_acc), add_eager);
    assert_eq!(T::reduce_acc(&scale_acc), scale_eager);

    for _ in 0..10_000 {
        let lo = T::random(rng);
        let hi = T::random(rng);
        let r = T::random(rng);
        assert_eq!(T::fold_step(&lo, &hi, &r), lo + r * (hi - lo));
    }

    let x = T::random(rng);
    assert_eq!(T::fold_step(&x, &x, &T::random(rng)), x);
    assert_eq!(T::fold_step(&x, &T::random(rng), &T::ZERO), x);
    let hi = T::random(rng);
    assert_eq!(T::fold_step(&x, &hi, &T::ONE), hi);
}
