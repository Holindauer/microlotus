use super::arithmetic::{invert_8, multiply_8};
use crate::field::{
    extension_field::ExtensionField,
    fermat::{Fp257, Fp65537},
    field::Field,
};
use core::convert::TryInto;
use rand::Rng;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

const EXTENSION_DEGREE_8: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TrinomialTower8<SF: Field> {
    pub coeffs: [SF; EXTENSION_DEGREE_8],
}

impl<SF: Field> TrinomialTower8<SF> {
    pub fn new(coeffs: [SF; EXTENSION_DEGREE_8]) -> Self {
        Self { coeffs }
    }

    pub fn all_ones() -> Self {
        Self {
            coeffs: [SF::ONE; EXTENSION_DEGREE_8],
        }
    }

    const fn lift_subfield(f: SF) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE_8];
        coeffs[0] = f;
        Self { coeffs }
    }

    #[inline]
    fn mul_tower(&self, rhs: &Self) -> Self {
        let mut out = [SF::ZERO; EXTENSION_DEGREE_8];
        multiply_8::<SF>(&mut out, &self.coeffs, &rhs.coeffs);
        Self { coeffs: out }
    }

    fn inv_tower(&self) -> Self {
        let mut out = [SF::ZERO; EXTENSION_DEGREE_8];
        invert_8::<SF>(&mut out, &self.coeffs);
        Self { coeffs: out }
    }
}

// Handle size/byte specific logic Fp257 independently
impl Field for TrinomialTower8<Fp257> {
    const ZERO: Self = TrinomialTower8 {
        coeffs: [Fp257::ZERO; EXTENSION_DEGREE_8],
    };
    const ONE: Self = {
        let mut coeffs = [Fp257::ZERO; EXTENSION_DEGREE_8];
        coeffs[0] = Fp257::ONE;
        TrinomialTower8 { coeffs }
    };
    const N_BYTES: usize = 9; // 8 coeffs, 9 bits per coeff. 8 bytes for all lo, 1 byte for hi.

    fn is_zero(&self) -> bool {
        *self == Self::ZERO
    }

    fn invert(&self) -> Self {
        debug_assert!(!self.is_zero(), "Cannot compute inverse of zero");

        if self.coeffs[1..].iter().all(|&c| c.is_zero()) {
            let mut coeffs = [Fp257::ZERO; EXTENSION_DEGREE_8];
            coeffs[0] = self.coeffs[0].invert();
            return TrinomialTower8 { coeffs };
        }
        self.inv_tower()
    }

    fn random(rng: &mut impl Rng) -> Self {
        let mut coeffs = [crate::field::Fp257::ZERO; EXTENSION_DEGREE_8];
        for i in 0..EXTENSION_DEGREE_8 {
            coeffs[i] = crate::field::Fp257::random(rng);
        }
        TrinomialTower8 { coeffs }
    }

    /// from compressed representation: 9 bits per coeff, 1 byte low, 1 bit high
    fn from_bytes(bytes: &[u8]) -> Self {
        debug_assert_eq!(bytes.len(), Self::N_BYTES);
        // lo
        let mut lo = [0u8; EXTENSION_DEGREE_8];
        lo.copy_from_slice(&bytes[..EXTENSION_DEGREE_8]);
        let hi = bytes[8];
        let mut coeffs = [Fp257::ZERO; EXTENSION_DEGREE_8];
        for i in 0..EXTENSION_DEGREE_8 {
            let hi_bit = ((hi >> i) & 1) as u8;
            coeffs[i] = Fp257::from_bytes(&[lo[i], hi_bit]);
        }
        TrinomialTower8 { coeffs }
    }

    /// to compressed representation: 9 bits per coeff, 1 byte low, 1 bit high
    fn to_bytes(&self) -> Vec<u8> {
        let mut lo = [0u8; EXTENSION_DEGREE_8];
        let mut hi: u8 = 0;
        for (i, &coeff) in self.coeffs.iter().enumerate() {
            let bytes = coeff.to_bytes();
            lo[i] = bytes[0];
            hi |= (((bytes[1] & 1) as u8) << i) as u8;
        }
        let hi_bytes = hi.to_le_bytes();
        let mut out = Vec::with_capacity(9);
        out.extend_from_slice(&lo);
        out.extend_from_slice(&hi_bytes);
        out
    }
}

/// Handle size/byte specific logic Fp65537 independently
impl Field for TrinomialTower8<Fp65537> {
    const ZERO: Self = TrinomialTower8 {
        coeffs: [Fp65537::ZERO; EXTENSION_DEGREE_8],
    };
    const ONE: Self = {
        let mut coeffs = [Fp65537::ZERO; EXTENSION_DEGREE_8];
        coeffs[0] = Fp65537::ONE;
        TrinomialTower8 { coeffs }
    };
    const N_BYTES: usize = 18; // 8 coeffs, 17 bits per coeff. 16 bytes for all lo, 2 bytes for hi.

    fn is_zero(&self) -> bool {
        *self == Self::ZERO
    }

    fn invert(&self) -> Self {
        debug_assert!(!self.is_zero(), "Cannot compute inverse of zero");

        if self.coeffs[1..].iter().all(|&c| c.is_zero()) {
            let mut coeffs = [Fp65537::ZERO; EXTENSION_DEGREE_8];
            coeffs[0] = self.coeffs[0].invert();
            return TrinomialTower8 { coeffs };
        }
        self.inv_tower()
    }

    fn random(rng: &mut impl Rng) -> Self {
        let mut coeffs = [Fp65537::ZERO; EXTENSION_DEGREE_8];
        for i in 0..EXTENSION_DEGREE_8 {
            coeffs[i] = Fp65537::random(rng);
        }
        TrinomialTower8 { coeffs }
    }

    /// from compressed representation: 17 bits per coeff, 2 bytes low, 1 bit high
    fn from_bytes(bytes: &[u8]) -> Self {
        debug_assert_eq!(bytes.len(), Self::N_BYTES);

        // lo
        let mut lo = [0u16; EXTENSION_DEGREE_8];
        for i in 0..EXTENSION_DEGREE_8 {
            lo[i] = u16::from_le_bytes([bytes[i * 2], bytes[i * 2 + 1]]);
        }
        let hi = u16::from_le_bytes([bytes[16], bytes[17]]);
        let mut coeffs = [Fp65537::ZERO; EXTENSION_DEGREE_8];
        for i in 0..EXTENSION_DEGREE_8 {
            let hi_bit = ((hi >> i) & 1) as u32;
            let value = lo[i] as u32 | (hi_bit << 16);
            coeffs[i] = Fp65537::from_bytes(&value.to_le_bytes());
        }
        TrinomialTower8 { coeffs }
    }

    /// to compressed representation: 17 bits per coeff, 2 bytes low, 1 bit high
    fn to_bytes(&self) -> Vec<u8> {
        let mut lo_bytes = Vec::with_capacity(16);
        let mut hi: u16 = 0;
        for (i, &coeff) in self.coeffs.iter().enumerate() {
            let bytes = coeff.to_bytes();
            let value = u32::from_le_bytes(bytes.try_into().unwrap());
            lo_bytes.extend_from_slice(&(value as u16).to_le_bytes());
            hi |= (((value >> 16) & 1) as u16) << i;
        }
        let hi_bytes = hi.to_le_bytes();
        let mut out = Vec::with_capacity(18);
        out.extend_from_slice(&lo_bytes);
        out.extend_from_slice(&hi_bytes);
        out
    }
}

impl<F: Field> ExtensionField<F> for TrinomialTower8<F>
where
    TrinomialTower8<F>: Field,
{
    const LOG_DEGREE: usize = 3;

    fn lift(f: F) -> Self {
        Self::lift_subfield(f)
    }
    fn basis_decompose(f: Self) -> impl Iterator<Item = F> {
        f.coeffs.into_iter()
    }
    fn recombine_bases(bases: Vec<F>) -> Self {
        Self {
            coeffs: bases.try_into().unwrap(),
        }
    }
    fn first_basis_element(&self) -> F {
        self.coeffs[0]
    }
    fn invert_univariate_extension_powers(_x: Self, _i: F) -> Self {
        unimplemented!()
    }
}

impl<SF: Field> Neg for TrinomialTower8<SF> {
    type Output = Self;
    fn neg(self) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE_8];
        for i in 0..EXTENSION_DEGREE_8 {
            coeffs[i] = -self.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: Field> Add for TrinomialTower8<SF> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE_8];
        for i in 0..EXTENSION_DEGREE_8 {
            coeffs[i] = self.coeffs[i] + rhs.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: Field> Sub for TrinomialTower8<SF> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE_8];
        for i in 0..EXTENSION_DEGREE_8 {
            coeffs[i] = self.coeffs[i] - rhs.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: Field> Mul for TrinomialTower8<SF> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.mul_tower(&rhs)
    }
}

impl<SF: Field> AddAssign for TrinomialTower8<SF> {
    fn add_assign(&mut self, rhs: Self) {
        for i in 0..EXTENSION_DEGREE_8 {
            self.coeffs[i] += rhs.coeffs[i];
        }
    }
}

impl<SF: Field> SubAssign for TrinomialTower8<SF> {
    fn sub_assign(&mut self, rhs: Self) {
        for i in 0..EXTENSION_DEGREE_8 {
            self.coeffs[i] -= rhs.coeffs[i];
        }
    }
}

impl<SF: Field> MulAssign for TrinomialTower8<SF> {
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{Fp257, Fp65537},
        field_unit_tests,
    };
    field_unit_tests!(mod fermat_257_tower_8_unit, F = TrinomialTower8<Fp257>, n_bytes = 9);
    field_unit_tests!(mod fermat_65537_tower_8_unit, F = TrinomialTower8<Fp65537>, n_bytes = 18);
}
