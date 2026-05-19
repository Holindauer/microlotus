use super::{extension_field::ExtensionField, field::Field};
use rand::Rng;
use std::{
    fmt::Debug,
    ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};

const MODULUS: u64 = (1 << 31) - (1 << 27) + 1;

#[inline(always)]
pub fn modulo(value: u64) -> u64 {
    value % MODULUS
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BabyBearField(pub u64);

impl Field for BabyBearField {
    const ZERO: Self = Self(0);
    const ONE: Self = Self(1);
    const N_BYTES: usize = 8;

    fn is_zero(&self) -> bool {
        self.0 == 0
    }

    fn invert(&self) -> Self {
        assert!(!self.is_zero(), "Cannot compute inverse of zero");

        // Fermat's little theorem: a^(p-1) ≡ 1 (mod p)
        // a^(-1) ≡ a^(p-2) (mod p)
        let mut result = 1u64;
        let mut base = self.0;
        let mut exp = MODULUS - 2;

        while exp > 0 {
            if exp & 1 == 1 {
                result = modulo(result * base);
            }
            base = modulo(base * base);
            exp >>= 1;
        }

        Self(result)
    }

    fn random(rng: &mut impl Rng) -> Self {
        Self(rng.random_range(0..MODULUS))
    }

    fn from_bytes(bytes: &[u8]) -> Self {
        assert_eq!(bytes.len(), Self::N_BYTES);
        let mut u64_bytes = [0u8; 8];
        u64_bytes.copy_from_slice(bytes);
        let value = u64::from_le_bytes(u64_bytes);
        Self(modulo(value))
    }

    fn to_bytes(&self) -> Vec<u8> {
        self.0.to_le_bytes().to_vec()
    }
}

impl Add for BabyBearField {
    type Output = Self;

    fn add(self, other: Self) -> Self::Output {
        Self(modulo(self.0 + other.0))
    }
}

impl Mul for BabyBearField {
    type Output = Self;

    fn mul(self, other: Self) -> Self::Output {
        Self(modulo(self.0 * other.0))
    }
}

impl Sub for BabyBearField {
    type Output = Self;

    fn sub(self, other: Self) -> Self::Output {
        if self.0 >= other.0 {
            Self(self.0.wrapping_sub(other.0))
        } else {
            Self(self.0.wrapping_add(MODULUS).wrapping_sub(other.0))
        }
    }
}

impl Neg for BabyBearField {
    type Output = Self;

    fn neg(self) -> Self::Output {
        Self(MODULUS.wrapping_sub(self.0))
    }
}

impl AddAssign for BabyBearField {
    fn add_assign(&mut self, other: Self) {
        *self = *self + other;
    }
}

impl SubAssign for BabyBearField {
    fn sub_assign(&mut self, other: Self) {
        *self = *self - other;
    }
}

impl MulAssign for BabyBearField {
    fn mul_assign(&mut self, other: Self) {
        *self = *self * other;
    }
}

// Occasionally, for testing purposes, it is useful to have a degree
// 0 extension field with simple arithmetic for development.
impl ExtensionField<BabyBearField> for BabyBearField {
    const LOG_DEGREE: usize = 0;
    fn lift(f: BabyBearField) -> Self {
        f
    }
    fn basis_decompose(f: Self) -> impl Iterator<Item = BabyBearField> {
        vec![f].into_iter()
    }
    fn recombine_bases(bases: Vec<BabyBearField>) -> Self {
        bases[0]
    }
    fn first_basis_element(&self) -> BabyBearField {
        *self
    }
    fn invert_univariate_extension_powers(_x: Self, _i: BabyBearField) -> Self {
        unimplemented!()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field_unit_tests;

    field_unit_tests!(
        mod baby_bear_field_unit,
        F = crate::field::BabyBearField,
        n_bytes = 8
    );
}
