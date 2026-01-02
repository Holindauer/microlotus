use super::field::Field;
use std::{fmt::{Debug, Display}, ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign}};
use rand::Rng;

const MODULUS_FERMAT_257: u16 = 257;
const MODULUS_FERMAT_65537: u32 = 65537;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Fp257(pub u16);

impl Field for Fp257 {
    const ZERO: Self = Self(0);
    const ONE: Self = Self(1);
    const N_BYTES: usize = 2;

    fn is_zero(&self) -> bool {
        self.0 == 0
    }

    fn invert(&self) -> Self {
        assert!(!self.is_zero(), "Cannot compute inverse of zero");

        // Fermat's little theorem: a^(p-1) ≡ 1 (mod p)
        // a^(-1) ≡ a^(p-2) (mod p)
        let mut result = 1u16;
        let mut base = self.0;
        let mut exp = MODULUS_FERMAT_257 - 2; // 255

        while exp > 0 {
            if exp & 1 == 1 {
                // Need u32 for multiplication since 256 * 256 = 65536 > u16::MAX
                result = mod_257_u32(result as u32 * base as u32);
            }
            base = mod_257_u32(base as u32 * base as u32);
            exp >>= 1;
        }

        Self(result)
    }

    fn random(rng: &mut impl Rng) -> Self {
        Self(rng.random_range(0..MODULUS_FERMAT_257))
    }

    fn from_bytes(bytes: &[u8]) -> Self {
        assert_eq!(bytes.len(), Self::N_BYTES);
        let mut u16_bytes = [0u8; 2];
        u16_bytes.copy_from_slice(bytes);
        let value = u16::from_le_bytes(u16_bytes);
        Self(mod_257_u16(value))
    }

    fn to_bytes(&self) -> Vec<u8> {
        self.0.to_le_bytes().to_vec()
    }
}

impl Add for Fp257 {
    type Output = Self;

    fn add(self, other: Self) -> Self::Output {
        // 9-bit + 9-bit fits in u16, no overflow possible
        let sum = self.0 + other.0;
        if sum >= MODULUS_FERMAT_257 {
            Self(sum - MODULUS_FERMAT_257)
        } else {
            Self(sum)
        }
    }
}

impl Mul for Fp257 {
    type Output = Self;

    fn mul(self, other: Self) -> Self::Output {
        // Use u32 to prevent overflow during multiplication
        let product = (self.0 as u32) * (other.0 as u32);
        Self(mod_257_u32(product))
    }
}

impl Sub for Fp257 {
    type Output = Self;

    fn sub(self, other: Self) -> Self::Output {
        if self.0 >= other.0 {
            Self(self.0.wrapping_sub(other.0))
        } else {
            Self(self.0.wrapping_add(MODULUS_FERMAT_257).wrapping_sub(other.0))
        }
    }
}

impl Neg for Fp257 {
    type Output = Self;

    fn neg(self) -> Self::Output {
        Self(mod_257_u16(MODULUS_FERMAT_257.wrapping_sub(self.0)))
    }
}

impl AddAssign for Fp257 {
    fn add_assign(&mut self, other: Self) {
        *self = *self + other;
    }
}

impl SubAssign for Fp257 {
    fn sub_assign(&mut self, other: Self) {
        *self = *self - other;
    }
}

impl MulAssign for Fp257 {
    fn mul_assign(&mut self, other: Self) {
        *self = *self * other;
    }
}

impl From<u8> for Fp257 {
    fn from(value: u8) -> Self {
        Self(value as u16)
    }
}

impl Display for Fp257 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

#[inline(always)]
pub fn mod_257_u16(value: u16) -> u16 {
    value % MODULUS_FERMAT_257
}

#[inline(always)]
pub fn mod_257_u32(value: u32) -> u16 {
    (value % MODULUS_FERMAT_257 as u32) as u16
}







#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Fp65537(pub u32);

impl Field for Fp65537 {
    const ZERO: Self = Self(0);
    const ONE: Self = Self(1);
    const N_BYTES: usize = 4;

    fn is_zero(&self) -> bool {
        self.0 == 0
    }

    fn invert(&self) -> Self {
        assert!(!self.is_zero(), "Cannot compute inverse of zero");

        // Fermat's little theorem: a^(p-1) ≡ 1 (mod p)
        // a^(-1) ≡ a^(p-2) (mod p)
        let mut result = 1u32;
        let mut base = self.0;
        let mut exp = MODULUS_FERMAT_65537 - 2; // 65535

        while exp > 0 {
            if exp & 1 == 1 {
                // Need u64 for multiplication since 65536 * 65536 > u32::MAX
                result = mod_65537_u64(result as u64 * base as u64);
            }
            base = mod_65537_u64(base as u64 * base as u64);
            exp >>= 1;
        }

        Self(result)
    }

    fn random(rng: &mut impl Rng) -> Self {
        Self(rng.random_range(0..MODULUS_FERMAT_65537))
    }

    fn from_bytes(bytes: &[u8]) -> Self {
        assert_eq!(bytes.len(), Self::N_BYTES);
        let mut u16_bytes = [0u8; 4];
        u16_bytes.copy_from_slice(bytes);
        let value = u32::from_le_bytes(u16_bytes);
        Self(mod_65537_u32(value))
    }

    fn to_bytes(&self) -> Vec<u8> {
        self.0.to_le_bytes().to_vec()
    }
}

impl Add for Fp65537 {
    type Output = Self;

    fn add(self, other: Self) -> Self::Output {
        // 9-bit + 9-bit fits in u16, no overflow possible
        let sum = self.0 + other.0;
        if sum >= MODULUS_FERMAT_65537 {
            Self(sum - MODULUS_FERMAT_65537)
        } else {
            Self(sum)
        }
    }
}

impl Mul for Fp65537 {
    type Output = Self;

    fn mul(self, other: Self) -> Self::Output {
        // Use u32 to prevent overflow during multiplication
        let product = self.0 * other.0;
        Self(mod_65537_u32(product))
    }
}

impl Sub for Fp65537 {
    type Output = Self;

    fn sub(self, other: Self) -> Self::Output {
        if self.0 >= other.0 {
            Self(self.0.wrapping_sub(other.0))
        } else {
            Self(self.0.wrapping_add(MODULUS_FERMAT_65537).wrapping_sub(other.0))
        }
    }
}

impl Neg for Fp65537 {
    type Output = Self;

    fn neg(self) -> Self::Output {
        Self(mod_65537_u32(MODULUS_FERMAT_65537.wrapping_sub(self.0)))
    }
}

impl AddAssign for Fp65537 {
    fn add_assign(&mut self, other: Self) {
        *self = *self + other;
    }
}

impl SubAssign for Fp65537 {
    fn sub_assign(&mut self, other: Self) {
        *self = *self - other;
    }
}

impl MulAssign for Fp65537 {
    fn mul_assign(&mut self, other: Self) {
        *self = *self * other;
    }
}

// impl From<u3> for Fp65537 {
//     fn from(value: u8) -> Self {
//         Self(value as u16)
//     }
// }

impl Display for Fp65537 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

#[inline(always)]
pub fn mod_65537_u32(value: u32) -> u32 {
    value % MODULUS_FERMAT_65537
}

#[inline(always)]
pub fn mod_65537_u64(value: u64) -> u32 {
    (value % MODULUS_FERMAT_65537 as u64) as u32
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field_unit_tests;

    field_unit_tests!(
        mod fermat_prime_257_field_unit,
        F = crate::field::Fp257,
        raw = |x: &crate::field::Fp257| x.0 as u64,
        n_bytes = 2
    );

    field_unit_tests!(
        mod fermat_prime_65537_field_unit,
        F = crate::field::Fp65537,
        raw = |x: &crate::field::Fp65537| x.0 as u64,
        n_bytes = 4
    );
}