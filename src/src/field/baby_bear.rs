use super::{field::Field, extension_field::ExtensionField};
use std::{fmt::Debug, ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign}};
use rand::Rng;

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

    // Tonelli–Shanks with p-1 = Q * 2^S (Q=15, S=27)
    fn sqrt(&self) -> Option<Self> {

        fn legendre(a: BabyBearField) -> u64 {
            // 1 if residue, P-1 if non-residue, 0 if a ≡ 0
            if a.is_zero() { return 0; }
            let exp = (P - 1) / 2;
            a.power(exp as u32).0
        }
            
        // Baby Bear field constants
        const P: u64 = (1 << 31) - (1 << 27) + 1;
        const Q: u64 = 15; // (P-1) / 2^S where S=27
        const S: u64 = 27; // P-1 = Q * 2^S
    
        if self.is_zero() { return Some(BabyBearField::ZERO); }
        if legendre(*self) == P - 1 { return None; } // no root
        
        // Find a quadratic non-residue z. 11 works; verify and fall back if needed.
        let mut z: u64 = 11;
        if legendre(BabyBearField(z)) != P - 1 {
            z = 2;
            while legendre(BabyBearField(z)) != P - 1 { z += 1; }
        }
        
        let z_field = BabyBearField(z);
            
        let mut c = z_field.power(Q as u32);
        let mut x = self.power(((Q + 1) / 2) as u32);       
        let mut t = self.power(Q as u32);     
        let mut m = S;
        
        while t != BabyBearField::ONE {
            let mut i: u64 = 1;
            let mut t2i = t * t;
            while t2i != BabyBearField::ONE {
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
    fn lift(f: BabyBearField) -> Self { f }
    fn basis_decompose(f: Self) -> impl Iterator<Item = BabyBearField> { vec![f].into_iter() }
    fn recombine_bases(bases: Vec<BabyBearField>) -> Self { bases[0] }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field_unit_tests;
    use rand::{rngs::StdRng, SeedableRng};

    field_unit_tests!(
        mod baby_bear_field_unit,
        F = crate::field::BabyBearField,
        raw = |x: &crate::field::BabyBearField| x.0,
        n_bytes = 8
    );

    #[test]
    fn test_mod_sqrt() {
        let mut rng = StdRng::seed_from_u64(0);
        let a = BabyBearField::random(&mut rng);
        let a_squared = a * a;
        let sqrt = a_squared.sqrt().unwrap();
        assert_eq!(sqrt * sqrt, a_squared);
    }
}
