use super::{extension_field::ExtensionField, field::Field as MicrolotusField};
use ark_ff::{AdditiveGroup, Field as ArkField, Fp64, MontBackend, MontConfig, PrimeField, Zero};
use rand::Rng;
use std::{
    fmt::Debug,
    ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};

// 2^64 - 2^32 + 1
pub const GOLDILOCKS_MODULUS_U64: u64 = 0xFFFF_FFFF_0000_0001;

#[derive(MontConfig)]
#[modulus = "18446744069414584321"]
#[generator = "7"]
pub struct GoldilocksArkConfig;

/// The arkworks Goldilocks prime field.
pub type ArkGoldilocks = Fp64<MontBackend<GoldilocksArkConfig, 1>>;

/// Wrapper around arkworks Fp64 elm
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct GoldilocksField(pub ArkGoldilocks);

impl GoldilocksField {
    #[inline(always)]
    pub fn inner(&self) -> &ArkGoldilocks {
        &self.0
    }

    #[inline(always)]
    pub fn into_inner(self) -> ArkGoldilocks {
        self.0
    }

    #[inline(always)]
    pub fn from_u64(x: u64) -> Self {
        Self(ArkGoldilocks::from(x))
    }

    #[inline(always)]
    pub fn to_u64(self) -> u64 {
        let bigint = PrimeField::into_bigint(self.0);
        bigint.0[0]
    }
}

impl MicrolotusField for GoldilocksField {
    const ZERO: Self = Self(AdditiveGroup::ZERO);
    const ONE: Self = Self(ArkField::ONE);
    const N_BYTES: usize = 8;

    #[inline(always)]
    fn is_zero(&self) -> bool {
        self.0.is_zero()
    }

    #[inline(always)]
    fn invert(&self) -> Self {
        assert!(!self.is_zero(), "Cannot compute inverse of zero");
        Self(self.0.inverse().unwrap())
    }

    #[inline(always)]
    fn random(rng: &mut impl Rng) -> Self {
        Self::from_u64(rng.random_range(0..GOLDILOCKS_MODULUS_U64))
    }

    #[inline(always)]
    fn from_bytes(bytes: &[u8]) -> Self {
        assert_eq!(bytes.len(), Self::N_BYTES);
        let mut u64_bytes = [0u8; 8];
        u64_bytes.copy_from_slice(bytes);
        let x = u64::from_le_bytes(u64_bytes);
        Self::from_u64(x)
    }

    #[inline(always)]
    fn to_bytes(&self) -> Vec<u8> {
        self.to_u64().to_le_bytes().to_vec()
    }
}

impl Add for GoldilocksField {
    type Output = Self;

    #[inline(always)]
    fn add(self, other: Self) -> Self::Output {
        Self(self.0 + other.0)
    }
}

impl Sub for GoldilocksField {
    type Output = Self;

    #[inline(always)]
    fn sub(self, other: Self) -> Self::Output {
        Self(self.0 - other.0)
    }
}

impl Mul for GoldilocksField {
    type Output = Self;

    #[inline(always)]
    fn mul(self, other: Self) -> Self::Output {
        Self(self.0 * other.0)
    }
}

impl Neg for GoldilocksField {
    type Output = Self;

    #[inline(always)]
    fn neg(self) -> Self::Output {
        Self(-self.0)
    }
}

impl AddAssign for GoldilocksField {
    #[inline(always)]
    fn add_assign(&mut self, other: Self) {
        self.0 += other.0;
    }
}

impl SubAssign for GoldilocksField {
    #[inline(always)]
    fn sub_assign(&mut self, other: Self) {
        self.0 -= other.0;
    }
}

impl MulAssign for GoldilocksField {
    #[inline(always)]
    fn mul_assign(&mut self, other: Self) {
        self.0 *= other.0;
    }
}

// trivial ext
impl ExtensionField<GoldilocksField> for GoldilocksField {
    const LOG_DEGREE: usize = 0;
    #[inline(always)]
    fn lift(f: GoldilocksField) -> Self {
        f
    }
    #[inline(always)]
    fn basis_decompose(f: Self) -> impl Iterator<Item = GoldilocksField> {
        vec![f].into_iter()
    }
    #[inline(always)]
    fn recombine_bases(bases: Vec<GoldilocksField>) -> Self {
        bases[0]
    }
    #[inline(always)]
    fn first_basis_element(&self) -> GoldilocksField {
        *self
    }
    fn invert_univariate_extension_powers(_x: Self, _i: GoldilocksField) -> Self {
        unimplemented!()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field_unit_tests;

    field_unit_tests!(
        mod goldilocks_field_unit,
        F = crate::field::GoldilocksField,
        n_bytes = 8
    );
}
