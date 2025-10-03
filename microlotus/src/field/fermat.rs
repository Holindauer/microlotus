use super::field::Field;
use std::{fmt::{Debug, Display}, ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign}};
use rand::Rng;

const MODULUS: u16 = 257;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FermatPrimeField(pub u16);

impl Field for FermatPrimeField {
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
        let mut exp = MODULUS - 2; // 255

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
        Self(rng.random_range(0..MODULUS))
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

    // Tonelli-Shanks algorithm for p = 257
    fn sqrt(&self) -> Option<Self> {
        if self.is_zero() { return Some(*self); }
        
        // p-1 = 256 = 2^8, so Q = 1, S = 8
        const P: u16 = 257;
        const Q: u16 = 1; // (P-1) / 2^S where S=8
        const S: u16 = 8; // P-1 = Q * 2^S
        
        let legendre = self.power(((P - 1) / 2) as u32);
        if legendre.0 != 1 { 
            return None; 
        } 
        
        // Find a quadratic non-residue z
        let mut z = 3u16; // 3 is a quadratic non-residue mod 257
        while Self(z).power(((P - 1) / 2) as u32).0 == 1 {
            z += 1;
        }
        
        let z_field = Self(z);
        let mut c = z_field.power(Q as u32);
        let mut x = self.power(((Q + 1) / 2) as u32);
        let mut t = self.power(Q as u32);
        let mut m = S;
        
        while t != Self::ONE {
            let mut i = 1u16;
            let mut t2i = t * t;
            while t2i != Self::ONE {
                i += 1;
                t2i = t2i * t2i;
                debug_assert!(i < m);
            }
            let mut b = c;
            for _ in 0..(m - i - 1) {
                b = b * b;
            }
            x = x * b;
            let b2 = b * b;
            t = t * b2;
            c = b2;
            m = i;
        }
        Some(x)
    }
}

impl Add for FermatPrimeField {
    type Output = Self;

    fn add(self, other: Self) -> Self::Output {
        // 9-bit + 9-bit fits in u16, no overflow possible
        let sum = self.0 + other.0;
        if sum >= MODULUS {
            Self(sum - MODULUS)
        } else {
            Self(sum)
        }
    }
}

impl Mul for FermatPrimeField {
    type Output = Self;

    fn mul(self, other: Self) -> Self::Output {
        // Use u32 to prevent overflow during multiplication
        let product = (self.0 as u32) * (other.0 as u32);
        Self(mod_257_u32(product))
    }
}

impl Sub for FermatPrimeField {
    type Output = Self;

    fn sub(self, other: Self) -> Self::Output {
        if self.0 >= other.0 {
            Self(self.0.wrapping_sub(other.0))
        } else {
            Self(self.0.wrapping_add(MODULUS).wrapping_sub(other.0))
        }
    }
}

impl Neg for FermatPrimeField {
    type Output = Self;

    fn neg(self) -> Self::Output {
        Self(MODULUS.wrapping_sub(self.0))
    }
}

impl AddAssign for FermatPrimeField {
    fn add_assign(&mut self, other: Self) {
        *self = *self + other;
    }
}

impl SubAssign for FermatPrimeField {
    fn sub_assign(&mut self, other: Self) {
        *self = *self - other;
    }
}

impl MulAssign for FermatPrimeField {
    fn mul_assign(&mut self, other: Self) {
        *self = *self * other;
    }
}

impl From<u8> for FermatPrimeField {
    fn from(value: u8) -> Self {
        Self(value as u16)
    }
}

impl Display for FermatPrimeField {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

#[inline(always)]
pub fn mod_257_u16(value: u16) -> u16 {
    value % MODULUS
}

#[inline(always)]
pub fn mod_257_u32(value: u32) -> u16 {
    (value % MODULUS as u32) as u16
}

#[inline(always)]
pub fn pseudo_mersenne_mod_257_u16(x: u16) -> u16 {
    let (lo, hi) = (x & 0xFF, x >> 8);
    let tmp  = lo.wrapping_sub(hi);             // underflows if lo<hi
    tmp.wrapping_add(((lo < hi) as u16) * 257)  // add 257 iff underflow
}

#[inline(always)]
pub fn pseudo_mersenne_mod_257_u32(x: u32) -> u16 {
    // two folds required for u32
    let mut y = (x & 0xFFFF) + (x >> 16);
    y = (y & 0xFFFF) + (y >> 16);

    let lo = (y & 0xFF) as u16;
    let hi = (y >> 8) as u16; 

    let tmp = lo.wrapping_sub(hi);
    tmp.wrapping_add(((lo < hi) as u16) * 257)
}

const M16: u16 = 257;
const MU16: u16 = 255; // floor(2^16 / 257)

#[inline(always)]
pub fn barrett_mod_257_u16(x: u16) -> u16 {
    let q = (((x as u32) * (MU16 as u32)) >> 16) as u16;
    let mut r = x as u32 - (q as u32) * M16 as u32;
    if r >= M16 as u32 {
        r -= M16 as u32;
    }
    r as u16
}

const M32: u32 = 257;
const MU32: u32 = 0x00FF00FF; // floor(2^32 / 257)

#[inline(always)]
pub fn barrett_mod_257_u32(x: u32) -> u16 {
    let q = (((x as u64) * (MU32 as u64)) >> 32) as u32;
    let mut r = x - q * M32;
    if r >= M32 { r -= M32; }
    if r >= M32 { r -= M32; }
    r as u16
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field_unit_tests;
    use rand::{rngs::StdRng, SeedableRng};

    field_unit_tests!(
        mod fermat_prime_field_unit,
        F = crate::field::FermatPrimeField,
        raw = |x: &crate::field::FermatPrimeField| x.0 as u64,
        n_bytes = 2
    );

    #[test]
    fn test_mod_sqrt() {
        let mut rng = StdRng::seed_from_u64(0);
        let a = FermatPrimeField::random(&mut rng);
        let a_squared = a * a;
        let sqrt = a_squared.sqrt().unwrap();
        assert_eq!(sqrt * sqrt, a_squared);
    }

    #[test]
    fn test_pseudo_mersenne_mod_257_u16() {
        for v in 0..=u16::MAX {
            assert_eq!(v % MODULUS, pseudo_mersenne_mod_257_u16(v as u16));
        }
    }

    #[test]
    fn test_pseudo_mersenne_mod_257_u32() {
        // Only run all u32 values when testing in release mode
        #[cfg(not(debug_assertions))]
        for v in 0..=u32::MAX {
            assert_eq!(v % MODULUS as u32, pseudo_mersenne_mod_257_u32(v) as u32);
        }
        #[cfg(debug_assertions)]
        for v in 0..=10000 {
            assert_eq!(v % MODULUS as u32, pseudo_mersenne_mod_257_u32(v) as u32);
        }
    }

    #[test]
    fn test_barrett_mod_257_u32() {
        // Only run all u32 values when testing in release mode
        #[cfg(not(debug_assertions))]
        for v in 0..=u32::MAX {
            assert_eq!(v % MODULUS as u32, barrett_mod_257_u32(v) as u32);
        }
        #[cfg(debug_assertions)]
        for v in 0..=10000 {
            assert_eq!(v % MODULUS as u32, barrett_mod_257_u32(v) as u32);
        }
    }

    #[test]
    fn test_barrett_mod_257_u16() {
        for v in 0..=u16::MAX {
            assert_eq!(v % MODULUS as u16, barrett_mod_257_u16(v) as u16);
        }
    }
}