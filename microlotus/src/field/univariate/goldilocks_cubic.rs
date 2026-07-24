use crate::field::{
    field::Field as MicrolotusField,
    goldilocks::{ArkGoldilocks, GoldilocksField},
};
use ark_ff::{AdditiveGroup, Field, Fp3, Fp3Config, MontFp, Zero};
use rand::Rng;
use std::{
    fmt::Debug,
    ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};

/// This config matches the cubic goldilocks config in whir
pub struct F3Config64;

impl Fp3Config for F3Config64 {
    type Fp = ArkGoldilocks;

    const NONRESIDUE: Self::Fp = MontFp!("2");

    const FROBENIUS_COEFF_FP3_C1: &'static [Self::Fp] = &[
        MontFp!("1"),
        MontFp!("4294967295"),
        MontFp!("18446744065119617025"),
    ];

    const FROBENIUS_COEFF_FP3_C2: &'static [Self::Fp] = &[
        MontFp!("1"),
        MontFp!("18446744065119617025"),
        MontFp!("4294967295"),
    ];

    const TWO_ADICITY: u32 = 32;

    const QUADRATIC_NONRESIDUE_TO_T: Fp3<Self> =
        Fp3::new(MontFp!("5944137876247729999"), MontFp!("0"), MontFp!("0"));

    #[allow(clippy::unreadable_literal)]
    const TRACE_MINUS_ONE_DIV_TWO: &'static [u64] =
        &[0x80000002fffffffe, 0x80000002fffffffc, 0x7ffffffe];
}

/// cubic ext arkworks
pub type ArkGoldilocksCubic = Fp3<F3Config64>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct GoldilocksCubic(pub ArkGoldilocksCubic);

impl GoldilocksCubic {
    pub fn new(c0: GoldilocksField, c1: GoldilocksField, c2: GoldilocksField) -> Self {
        Self(ArkGoldilocksCubic::new(
            c0.into_inner(),
            c1.into_inner(),
            c2.into_inner(),
        ))
    }

    pub fn random(rng: &mut impl Rng) -> Self {
        // Generate random base field elements and combine them
        let c0 = GoldilocksField::random(rng);
        let c1 = GoldilocksField::random(rng);
        let c2 = GoldilocksField::random(rng);
        Self::new(c0, c1, c2)
    }

    #[inline(always)]
    pub fn inner(&self) -> &ArkGoldilocksCubic {
        &self.0
    }

    #[inline(always)]
    pub fn into_inner(self) -> ArkGoldilocksCubic {
        self.0
    }

    #[inline(always)]
    pub fn coeffs(&self) -> (GoldilocksField, GoldilocksField, GoldilocksField) {
        (
            GoldilocksField(self.0.c0),
            GoldilocksField(self.0.c1),
            GoldilocksField(self.0.c2),
        )
    }

    #[inline(always)]
    pub fn lift(f: GoldilocksField) -> Self {
        Self(ArkGoldilocksCubic::new(
            f.into_inner(),
            AdditiveGroup::ZERO,
            AdditiveGroup::ZERO,
        ))
    }
}

impl MicrolotusField for GoldilocksCubic {
    const ZERO: Self = Self(ArkGoldilocksCubic::ZERO);
    const ONE: Self = Self(ArkGoldilocksCubic::ONE);
    const N_BYTES: usize = 24; // 3 * 8 bytes

    #[inline(always)]
    fn is_zero(&self) -> bool {
        self.0.c0.is_zero() && self.0.c1.is_zero() && self.0.c2.is_zero()
    }

    #[inline(always)]
    fn invert(&self) -> Self {
        assert!(!self.is_zero(), "Cannot compute inverse of zero");
        Self(self.0.inverse().unwrap())
    }

    #[inline(always)]
    fn random(rng: &mut impl Rng) -> Self {
        GoldilocksCubic::random(rng)
    }

    #[inline(always)]
    fn from_bytes(bytes: &[u8]) -> Self {
        assert_eq!(bytes.len(), Self::N_BYTES);
        let c0_bytes = &bytes[0..8];
        let c1_bytes = &bytes[8..16];
        let c2_bytes = &bytes[16..24];
        let c0 = GoldilocksField::from_bytes(c0_bytes);
        let c1 = GoldilocksField::from_bytes(c1_bytes);
        let c2 = GoldilocksField::from_bytes(c2_bytes);
        Self::new(c0, c1, c2)
    }

    #[inline(always)]
    fn to_bytes(&self) -> Vec<u8> {
        let (c0, c1, c2) = self.coeffs();
        let mut result = Vec::with_capacity(Self::N_BYTES);
        result.extend_from_slice(&c0.to_bytes());
        result.extend_from_slice(&c1.to_bytes());
        result.extend_from_slice(&c2.to_bytes());
        result
    }
}

impl Add for GoldilocksCubic {
    type Output = Self;

    #[inline(always)]
    fn add(self, other: Self) -> Self::Output {
        Self(self.0 + other.0)
    }
}

impl Sub for GoldilocksCubic {
    type Output = Self;

    #[inline(always)]
    fn sub(self, other: Self) -> Self::Output {
        Self(self.0 - other.0)
    }
}

impl Mul for GoldilocksCubic {
    type Output = Self;

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self::Output {
        Self(self.0 * rhs.0)
    }
}

impl Neg for GoldilocksCubic {
    type Output = Self;

    #[inline(always)]
    fn neg(self) -> Self::Output {
        Self(-self.0)
    }
}

impl AddAssign for GoldilocksCubic {
    #[inline(always)]
    fn add_assign(&mut self, other: Self) {
        self.0 += other.0;
    }
}

impl SubAssign for GoldilocksCubic {
    #[inline(always)]
    fn sub_assign(&mut self, other: Self) {
        self.0 -= other.0;
    }
}

impl MulAssign for GoldilocksCubic {
    #[inline(always)]
    fn mul_assign(&mut self, other: Self) {
        self.0 *= other.0;
    }
}

impl crate::core::proof::ProofEncodingField for GoldilocksCubic {
    fn proof_encoding() -> crate::core::proof::ProofFieldEncoding {
        use crate::core::proof::{display_type_name, field_type_name};
        crate::core::proof::ProofFieldEncoding {
            tower_type: display_type_name(field_type_name::<GoldilocksCubic>()),
            tower_bytes: Self::N_BYTES,
            log_ext_degree: 0,
            ext_degree: 3,
            base_field_type: display_type_name(field_type_name::<GoldilocksField>()),
            base_field_bytes: GoldilocksField::N_BYTES,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field_unit_tests;

    field_unit_tests!(
        mod goldilocks_cubic_unit,
        F = crate::field::GoldilocksCubic,
        n_bytes = 24
    );
}
