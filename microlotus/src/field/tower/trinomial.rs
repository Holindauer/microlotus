use crate::field::{
    extension_field::ExtensionField,
    fermat::{Fp257, Fp65537},
    field::Field,
};
use core::convert::TryInto;
use rand::Rng;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

const EXTENSION_DEGREE_16: usize = 16;
const EXTENSION_DEGREE_8: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TrinomialTower16<SF: Field> {
    pub coeffs: [SF; EXTENSION_DEGREE_16],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TrinomialTower8<SF: Field> {
    pub coeffs: [SF; EXTENSION_DEGREE_8],
}

/// Degree 16 Tower Extension
impl<SF: Field> TrinomialTower16<SF> {
    pub fn new(coeffs: [SF; EXTENSION_DEGREE_16]) -> Self {
        Self { coeffs }
    }

    pub fn all_ones() -> Self {
        Self {
            coeffs: [SF::ONE; EXTENSION_DEGREE_16],
        }
    }

    const fn lift_subfield(f: SF) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE_16];
        coeffs[0] = f;
        Self { coeffs }
    }

    #[inline]
    fn mul_tower(&self, rhs: &Self) -> Self {
        let mut out = [SF::ZERO; EXTENSION_DEGREE_16];
        multiply_16::<SF>(&mut out, &self.coeffs, &rhs.coeffs);
        Self { coeffs: out }
    }

    fn inv_tower(&self) -> Self {
        let mut out = [SF::ZERO; EXTENSION_DEGREE_16];
        invert_16::<SF>(&mut out, &self.coeffs);
        Self { coeffs: out }
    }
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

/// Handle size/byte specific logic Fp257 independently
impl Field for TrinomialTower16<Fp257> {
    const ZERO: Self = TrinomialTower16 {
        coeffs: [Fp257::ZERO; EXTENSION_DEGREE_16],
    };
    const ONE: Self = {
        let mut coeffs = [Fp257::ZERO; EXTENSION_DEGREE_16];
        coeffs[0] = Fp257::ONE;
        TrinomialTower16 { coeffs }
    };
    const N_BYTES: usize = 18; // 16 × 1 byte + 2 bytes = 18

    fn is_zero(&self) -> bool {
        *self == Self::ZERO
    }

    fn invert(&self) -> Self {
        debug_assert!(!self.is_zero(), "Cannot compute inverse of zero");

        if self.coeffs[1..].iter().all(|&c| c.is_zero()) {
            let mut coeffs = [Fp257::ZERO; EXTENSION_DEGREE_16];
            coeffs[0] = self.coeffs[0].invert();
            return TrinomialTower16 { coeffs };
        }
        self.inv_tower()
    }

    fn random(rng: &mut impl Rng) -> Self {
        let mut coeffs = [Fp257::ZERO; EXTENSION_DEGREE_16];
        for i in 0..EXTENSION_DEGREE_16 {
            coeffs[i] = Fp257::random(rng);
        }
        Self { coeffs }
    }

    /// from compressed representation: 9 bits per coeff, 1 byte low, 1 bit high
    fn from_bytes(bytes: &[u8]) -> Self {
        debug_assert_eq!(bytes.len(), Self::N_BYTES);
        // lo
        let mut lo = [0u8; 16];
        lo.copy_from_slice(&bytes[..16]);

        // hi
        let hi = u16::from_le_bytes([bytes[16], bytes[17]]);
        let mut coeffs = [Fp257::ZERO; 16];
        for i in 0..16 {
            let hi_bit = ((hi >> i) & 1) as u8;
            coeffs[i] = Fp257::from_bytes(&[lo[i], hi_bit]);
        }
        TrinomialTower16 { coeffs }
    }

    /// to compressed representation: 9 bits per coeff, 1 byte low, 1 bit high
    fn to_bytes(&self) -> Vec<u8> {
        let mut lo = [0u8; 16];
        let mut hi: u16 = 0;
        for (i, &coeff) in self.coeffs.iter().enumerate() {
            let bytes = coeff.to_bytes();
            lo[i] = bytes[0];
            hi |= (((bytes[1] & 1) as u16) << i) as u16;
        }
        let hi_bytes = hi.to_le_bytes();
        let mut out = Vec::with_capacity(18);
        out.extend_from_slice(&lo);
        out.extend_from_slice(&hi_bytes);
        out
    }
}

/// Handle size/byte specific logic Fp65537 independently
impl Field for TrinomialTower16<Fp65537> {
    const ZERO: Self = TrinomialTower16 {
        coeffs: [Fp65537::ZERO; EXTENSION_DEGREE_16],
    };
    const ONE: Self = {
        let mut coeffs = [Fp65537::ZERO; EXTENSION_DEGREE_16];
        coeffs[0] = Fp65537::ONE;
        TrinomialTower16 { coeffs }
    };

    const N_BYTES: usize = 34; // 17 × 2 bytes = 34

    fn is_zero(&self) -> bool {
        *self == Self::ZERO
    }

    fn invert(&self) -> Self {
        debug_assert!(!self.is_zero(), "Cannot compute inverse of zero");

        if self.coeffs[1..].iter().all(|&c| c.is_zero()) {
            let mut coeffs = [Fp65537::ZERO; EXTENSION_DEGREE_16];
            coeffs[0] = self.coeffs[0].invert();
            return TrinomialTower16 { coeffs };
        }

        self.inv_tower()
    }

    fn random(rng: &mut impl Rng) -> Self {
        let mut coeffs = [Fp65537::ZERO; EXTENSION_DEGREE_16];
        for i in 0..EXTENSION_DEGREE_16 {
            coeffs[i] = Fp65537::random(rng);
        }
        TrinomialTower16 { coeffs }
    }

    /// from compressed representation: 17 bits per coeff, 2 bytes low, 1 bit high
    fn from_bytes(bytes: &[u8]) -> Self {
        debug_assert_eq!(bytes.len(), Self::N_BYTES);

        // lo
        let mut lo = [0u16; 16];
        for i in 0..16 {
            lo[i] = u16::from_le_bytes([bytes[i * 2], bytes[i * 2 + 1]]);
        }

        // hi
        let hi = u16::from_le_bytes([bytes[32], bytes[33]]);
        let mut coeffs = [Fp65537::ZERO; 16];
        for i in 0..16 {
            let hi_bit = ((hi >> i) & 1) as u32;
            let value = lo[i] as u32 | (hi_bit << 16);
            coeffs[i] = Fp65537::from_bytes(&value.to_le_bytes());
        }

        TrinomialTower16 { coeffs }
    }

    /// to compressed representation: 17 bits per coeff, 2 bytes low, 1 bit high
    fn to_bytes(&self) -> Vec<u8> {
        let mut lo_bytes = Vec::with_capacity(32);
        let mut hi: u16 = 0;
        for (i, &coeff) in self.coeffs.iter().enumerate() {
            let bytes = coeff.to_bytes();
            let value = u32::from_le_bytes(bytes.try_into().unwrap());
            lo_bytes.extend_from_slice(&(value as u16).to_le_bytes());
            hi |= (((value >> 16) & 1) as u16) << i;
        }
        let hi_bytes = hi.to_le_bytes();
        let mut out = Vec::with_capacity(34);
        out.extend_from_slice(&lo_bytes);
        out.extend_from_slice(&hi_bytes);
        out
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

impl<F: Field> ExtensionField<F> for TrinomialTower16<F>
where
    TrinomialTower16<F>: Field,
{
    const LOG_DEGREE: usize = 4;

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

impl<SF: Field> Neg for TrinomialTower16<SF> {
    type Output = Self;
    fn neg(self) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE_16];
        for i in 0..EXTENSION_DEGREE_16 {
            coeffs[i] = -self.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: Field> Add for TrinomialTower16<SF> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE_16];
        for i in 0..EXTENSION_DEGREE_16 {
            coeffs[i] = self.coeffs[i] + rhs.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: Field> Sub for TrinomialTower16<SF> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE_16];
        for i in 0..EXTENSION_DEGREE_16 {
            coeffs[i] = self.coeffs[i] - rhs.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: Field> Mul for TrinomialTower16<SF> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.mul_tower(&rhs)
    }
}

impl<SF: Field> AddAssign for TrinomialTower16<SF> {
    fn add_assign(&mut self, rhs: Self) {
        for i in 0..EXTENSION_DEGREE_16 {
            self.coeffs[i] += rhs.coeffs[i];
        }
    }
}

impl<SF: Field> SubAssign for TrinomialTower16<SF> {
    fn sub_assign(&mut self, rhs: Self) {
        for i in 0..EXTENSION_DEGREE_16 {
            self.coeffs[i] -= rhs.coeffs[i];
        }
    }
}

impl<SF: Field> MulAssign for TrinomialTower16<SF> {
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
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

/// Macro for karatsuba multiplication/inversion for tower level N.  A macro is used
/// to inline a stack based karatsuba without explicitly defining each layer.
macro_rules! karatsuba_level {
    (
        N = $N:literal,
        H = $H:tt,
        prev  = { multiply: $multiply_recursive:ident, invert: $invert_recursive:ident },
        names = { multiply: $multiply_current:ident,  invert: $invert_current:ident }
    ) => {

        // Karatsuba multiplication:
        //
        // z0=x0 * y0;
        // z2=x1 * y1;
        // z3=(x0 + x1) * (y0 + y1);
        // z1= z3 -z2-z0
        //
        // (out_low, out_high) = out.split_at_mut(H);
        // out_low = z0 + 2 * z2
        // out_high = z1 + τ * (2 * z2), where τ is the previous tower generator
        #[inline(always)]
        pub fn $multiply_current<SF: Field>(out: &mut [SF; $N], a: &[SF; $N], b: &[SF; $N]) {

            // split both a and b into two halves
            let (x0s, x1s) = a.split_at($H);
            let (y0s, y1s) = b.split_at($H);
            let x0: &[SF; $H] = x0s.try_into().unwrap();
            let x1: &[SF; $H] = x1s.try_into().unwrap();
            let y0: &[SF; $H] = y0s.try_into().unwrap();
            let y1: &[SF; $H] = y1s.try_into().unwrap();

            // mutably split out into two halves at H
            let (out_low_s, out_high_s) = out.split_at_mut($H);
            let out_low:  &mut [SF; $H] = out_low_s.try_into().unwrap();
            let out_high: &mut [SF; $H] = out_high_s.try_into().unwrap();


            let (mut z0, mut z2, mut z3) =
                ([SF::ZERO; $H], [SF::ZERO; $H], [SF::ZERO; $H]);

            // z0 = x0 * y0
            // z2 = x1 * y1
            // by recursive call to karatsuba mul at lower level
            $multiply_recursive::<SF>(&mut z0, x0, y0);
            $multiply_recursive::<SF>(&mut z2, x1, y1);
            let (mut x0_plus_x1, mut y0_plus_y1) = ([SF::ZERO; $H], [SF::ZERO; $H]);
            for i in 0..$H {
                 x0_plus_x1[i] = x0[i] + x1[i];
                 y0_plus_y1[i] = y0[i] + y1[i];
            }

            // z3 = (x0 + x1) * (y0 + y1)
            // by recursive call to the lower level karatsuba mul
            $multiply_recursive::<SF>(&mut z3, &x0_plus_x1, &y0_plus_y1);

            // low = z0 + 2 * z2
            for i in 0..$H {
                out_low[i] = z0[i] + z2[i] + z2[i];
            }

            // high = (z3 - z2 - z0)
            let mut z1 = [SF::ZERO; $H];
            for i in 0..$H {
                z1[i] = z3[i] - z2[i] - z0[i];
            }

            // two_z2 = 2 * z2
            let mut two_z2 = z2;
            for i in 0..$H {
                two_z2[i] = two_z2[i] + two_z2[i];
            }

            // τ * (2 * z2): multiply by the previous extension generator
            let mut tau_two_z2 = [SF::ZERO; $H];
            karatsuba_level!(
                @mul_by_prev_generator $H,
                tau_two_z2,
                two_z2
            );

            // out_high = z1 + τ * (2 * z2)
            for i in 0..$H {
                out_high[i] = z1[i] + tau_two_z2[i];
            }
        }

        // Karatsuba inversion:
        //
        // t = τ * x1; s = x0 + 2 * t  (τ = previous tower generator)
        // x1^2 and x0 * s
        // denominator = x0 * s - 2 * x1^2
        // denominator^{-1}
        // out_low  = denominator_inv * s
        // out_high = - (denominator_inv * x1)
        #[inline(always)]
        pub fn $invert_current<SF: Field>(out: &mut [SF; $N], a: &[SF; $N]) {

            // split a into two halves
            let (x0s, x1s) = a.split_at($H);
            let x0: &[SF; $H] = x0s.try_into().unwrap();
            let x1: &[SF; $H] = x1s.try_into().unwrap();

            // mutably split out into two halves
            let (out_low_s, out_high_s) = out.split_at_mut($H);
            let out_low:  &mut [SF; $H] = out_low_s.try_into().unwrap();
            let out_high: &mut [SF; $H] = out_high_s.try_into().unwrap();

            // t = τ * x1; s = x0 + 2 * t
            let mut t = [SF::ZERO; $H];
            karatsuba_level!(@mul_by_prev_generator $H, t, x1);
            let mut s = [SF::ZERO; $H];
            for i in 0..$H {
                s[i] = x0[i] + t[i] + t[i];
            }

            // x1^2 and x0 * s
            // by recursive call to the lower level karatsuba mul
            let (mut x1_sq, mut x0_times_s) = ([SF::ZERO; $H], [SF::ZERO; $H]);
            $multiply_recursive::<SF>(&mut x1_sq, x1, x1);
            $multiply_recursive::<SF>(&mut x0_times_s, x0, &s);

            // denominator = x0 * s - 2 * x1^2
            let mut denominator = [SF::ZERO; $H];
            for i in 0..$H {
                denominator[i] = x0_times_s[i] - x1_sq[i] - x1_sq[i];
            }

            // denominator^{-1}
            // by recursive call to the lower level invert
            let mut denominator_inv = [SF::ZERO; $H];
            $invert_recursive::<SF>(&mut denominator_inv, &denominator);

            // out_low  = denominator_inv * s
            // by recursive call to the lower level karatsuba mul
            $multiply_recursive::<SF>(out_low, &denominator_inv, &s);

            // out_high = - (denominator_inv * x1)
            let mut tmp = [SF::ZERO; $H];
            $multiply_recursive::<SF>(&mut tmp, &denominator_inv, x1);
            for i in 0..$H {
                out_high[i] = -tmp[i];
            }
        }
    };

    // Multiply by τ, the generator of the previous extension level in the tower.
    // In coefficient form this is implemented via the trinomial reduction rules,
    // but algebraically dst = τ * src.
    (@mul_by_prev_generator $h:tt, $dst:ident, $src:ident) => {
        karatsuba_level!(@mul_by_prev_generator_impl $h, $dst, $src);
    };

    // H = 1: at the base level, multiplication by the previous generator is identity.
    (@mul_by_prev_generator_impl 1, $dst:ident, $src:ident) => {{
        $dst[0] = $src[0];
    }};

    // H = 2: multiply a0 + a1·τ by τ using τ² = 2 + 2τ.
    // τ·(a0 + a1·τ) = 2a1 + (a0 + 2a1)τ.
    (@mul_by_prev_generator_impl 2, $dst:ident, $src:ident) => {{
        $dst[0] = $src[1] + $src[1];
        $dst[1] = $src[0] + $dst[0];
    }};

    // H = 4: split a = a0 + a1·τ̂ (τ̂ = generator at H=2), compute τ·a1 recursively,
    // then τ·a = (2·a1) || (a0 + 2·(τ·a1))
    (@mul_by_prev_generator_impl 4, $dst:ident, $src:ident) => {{

        let a0: &[SF; 2] = (&$src[0..2]).try_into().unwrap();
        let a1: &[SF; 2] = (&$src[2..4]).try_into().unwrap();

        let mut tau_a1 = [SF::ZERO; 2];
        karatsuba_level!(@mul_by_prev_generator_impl 2, tau_a1, a1);

        for i in 0..2 {
            $dst[i] = $src[2+i] + $src[2+i];
            $dst[2+i] = a0[i] + tau_a1[i] + tau_a1[i];
        }
    }};

    // H = 8: same block structure as H = 4, with recursive τ on the upper half
    (@mul_by_prev_generator_impl 8, $dst:ident, $src:ident) => {{

        let a1: &[SF; 4] = (&$src[4..8]).try_into().unwrap();
        let a0: &[SF; 4] = (&$src[0..4]).try_into().unwrap();

        let mut tau_a1 = [SF::ZERO; 4];
        karatsuba_level!(@mul_by_prev_generator_impl 4, tau_a1, a1);

        for i in 0..4 {
            $dst[i] = $src[4+i] + $src[4+i];
            $dst[4+i] = a0[i] + tau_a1[i] + tau_a1[i];
        }
    }};
}

// base cases karatsuba multiplication and inversion, N=1
#[inline(always)]
fn multiply_1<SF: Field>(out: &mut [SF; 1], a: &[SF; 1], b: &[SF; 1]) {
    out[0] = a[0] * b[0];
}
#[inline(always)]
fn invert_1<SF: Field>(out: &mut [SF; 1], a: &[SF; 1]) {
    out[0] = a[0].invert();
}

karatsuba_level!(
    N=2,  H=1,
    prev  = { multiply: multiply_1, invert: invert_1 },
    names = { multiply: multiply_2, invert: invert_2 }
);
karatsuba_level!(
    N=4,  H=2,
    prev  = { multiply: multiply_2, invert: invert_2 },
    names = { multiply: multiply_4, invert: invert_4 }
);
karatsuba_level!(
    N=8,  H=4,
    prev  = { multiply: multiply_4, invert: invert_4 },
    names = { multiply: multiply_8, invert: invert_8 }
);
karatsuba_level!(
    N=16, H=8,
    prev  = { multiply: multiply_8, invert: invert_8 },
    names = { multiply: multiply_16, invert: invert_16 }
);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{Fp257, Fp65537},
        field_unit_tests,
    };

    field_unit_tests!(
        mod fermat_257_tower_16_unit,
        F = crate::field::TrinomialTower16<Fp257>,
        n_bytes = 18
    );

    field_unit_tests!(
        mod fermat_65537_tower_16_unit,
        F = crate::field::TrinomialTower16<Fp65537>,
        n_bytes = 34
    );

    field_unit_tests!(
        mod fermat_257_tower_8_unit,
        F = crate::field::TrinomialTower8<Fp257>,
        n_bytes = 9
    );

    field_unit_tests!(
        mod fermat_65537_tower_8_unit,
        F = crate::field::TrinomialTower8<Fp65537>,
        n_bytes = 18
    );
}
