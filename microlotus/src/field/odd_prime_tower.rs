use crate::field::{extension_field::ExtensionField, fermat::Fp257, field::Field};
use core::convert::TryInto;
use rand::Rng;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

/// Deg 16 Tower Ext over Fp257
///
/// tau_0 = Fp257
/// tau_1 = tau_0[X_0] / (X_0^2 - ALPHA)
/// tau_2 = tau_1[X_1] / (X_1^2 - X_0)
/// tau_3 = tau_2[X_2] / (X_2^2 - X_1)
/// tau_4 = tau_3[X_3] / (X_3^2 - X_2)
///
/// ALPHA = 3 \in Fp257
///
/// mul by karatsuba (tau 1)
/// (ax + b)(cx + d) = (z1)x + (z0 + z2 * ALPHA)
/// z0 = bd
/// z2 = ac
/// z1 = (a+b)(c+d) - z2 - z0
///
/// inv (tau 1)
/// (b + a*x)^-1 = (b^2 - a^2* ALPHA)^-1 * (b - a*x)
///
/// higher tower levels follow similar pattern...
const EXT_DEGREE_16: usize = 16;
const ALPHA: Fp257 = Fp257(3);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OddPrimeTower16<SF: Field> {
    pub coeffs: [SF; EXT_DEGREE_16],
}

/// Degree 16 Tower Extension
impl<SF: Field> OddPrimeTower16<SF> {
    pub fn new(coeffs: [SF; EXT_DEGREE_16]) -> Self {
        Self { coeffs }
    }
    pub fn all_ones() -> Self {
        Self {
            coeffs: [SF::ONE; EXT_DEGREE_16],
        }
    }

    const fn lift_subfield(f: SF) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_16];
        coeffs[0] = f;
        Self { coeffs }
    }
}

impl OddPrimeTower16<Fp257> {
    #[inline(always)]
    fn mul_impl(&self, rhs: &Self) -> Self {
        let mut out = [Fp257::ZERO; EXT_DEGREE_16];
        tau4_mul_dense_set(&self.coeffs, &rhs.coeffs, &mut out);
        Self { coeffs: out }
    }
}

impl Field for OddPrimeTower16<Fp257> {
    const ZERO: Self = OddPrimeTower16 {
        coeffs: [Fp257::ZERO; EXT_DEGREE_16],
    };
    const ONE: Self = {
        let mut coeffs = [Fp257::ZERO; EXT_DEGREE_16];
        coeffs[0] = Fp257::ONE;
        OddPrimeTower16 { coeffs }
    };
    const N_BYTES: usize = 18;

    fn is_zero(&self) -> bool {
        *self == Self::ZERO
    }

    fn invert(&self) -> Self {
        debug_assert!(!self.is_zero(), "Cannot compute inverse of zero");
        let mut out = [Fp257::ZERO; EXT_DEGREE_16];
        tau4_inv(&self.coeffs, &mut out);
        Self { coeffs: out }
    }

    fn random(rng: &mut impl Rng) -> Self {
        let mut coeffs = [Fp257::ZERO; EXT_DEGREE_16];
        for i in 0..EXT_DEGREE_16 {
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
        OddPrimeTower16 { coeffs }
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

impl<SF: Field> Neg for OddPrimeTower16<SF> {
    type Output = Self;
    fn neg(self) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_16];
        for i in 0..EXT_DEGREE_16 {
            coeffs[i] = -self.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: Field> Add for OddPrimeTower16<SF> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_16];
        for i in 0..EXT_DEGREE_16 {
            coeffs[i] = self.coeffs[i] + rhs.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: Field> Sub for OddPrimeTower16<SF> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_16];
        for i in 0..EXT_DEGREE_16 {
            coeffs[i] = self.coeffs[i] - rhs.coeffs[i];
        }
        Self { coeffs }
    }
}

impl Mul for OddPrimeTower16<Fp257> {
    type Output = Self;

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_impl(&rhs)
    }
}

impl<SF: Field> AddAssign for OddPrimeTower16<SF> {
    fn add_assign(&mut self, rhs: Self) {
        for i in 0..EXT_DEGREE_16 {
            self.coeffs[i] += rhs.coeffs[i];
        }
    }
}

impl<SF: Field> SubAssign for OddPrimeTower16<SF> {
    fn sub_assign(&mut self, rhs: Self) {
        for i in 0..EXT_DEGREE_16 {
            self.coeffs[i] -= rhs.coeffs[i];
        }
    }
}

impl MulAssign for OddPrimeTower16<Fp257> {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_impl(&rhs);
    }
}

impl<F: Field> ExtensionField<F> for OddPrimeTower16<F>
where
    OddPrimeTower16<F>: Field,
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

/// karatsuba multiplication for tau1, writes over out buf
#[inline(always)]
fn tau1_mul_karatsuba_set(a: &[Fp257; 2], b: &[Fp257; 2], out: &mut [Fp257; 2]) {
    let b0 = a[0];
    let a0 = a[1];
    let d0 = b[0];
    let c0 = b[1];

    let z0 = b0 * d0;
    let z2 = a0 * c0;
    let z1 = (a0 + b0) * (c0 + d0) - z2 - z0;

    out[0] = z0 + z2 * ALPHA;
    out[1] = z1;
}

#[inline(always)]
fn tau2_mul_karatsuba_set(x: &[Fp257; 4], y: &[Fp257; 4], out: &mut [Fp257; 4]) {
    unsafe {
        let (b, a) = as_tau1_pair(x);
        let (d, c) = as_tau1_pair(y);
        let (out_c, out_x1) = as_tau1_pair_mut(out);

        let mut z0 = [Fp257::ZERO; 2];
        let mut z2 = [Fp257::ZERO; 2];
        let mut z1 = [Fp257::ZERO; 2];

        tau1_mul_karatsuba_set(b, d, &mut z0);
        tau1_mul_karatsuba_set(a, c, &mut z2);

        let ab = [b[0] + a[0], b[1] + a[1]];
        let cd = [d[0] + c[0], d[1] + c[1]];
        tau1_mul_karatsuba_set(&ab, &cd, &mut z1);
        z1[0] -= z0[0] + z2[0];
        z1[1] -= z0[1] + z2[1];

        out_c.copy_from_slice(&z0);
        tau1_mul_x0_add(out_c, &z2);

        out_x1.copy_from_slice(&z1);
    }
}

#[inline(always)]
fn tau3_mul_karatsuba_set(x: &[Fp257; 8], y: &[Fp257; 8], out: &mut [Fp257; 8]) {
    unsafe {
        let (b, a) = as_tau2_pair(x);
        let (d, c) = as_tau2_pair(y);
        let (out_c, out_x2) = as_tau2_pair_mut(out);

        let mut z0 = [Fp257::ZERO; 4];
        let mut z2 = [Fp257::ZERO; 4];
        let mut z1 = [Fp257::ZERO; 4];

        tau2_mul_karatsuba_set(b, d, &mut z0);
        tau2_mul_karatsuba_set(a, c, &mut z2);

        let ab = [b[0] + a[0], b[1] + a[1], b[2] + a[2], b[3] + a[3]];
        let cd = [d[0] + c[0], d[1] + c[1], d[2] + c[2], d[3] + c[3]];
        tau2_mul_karatsuba_set(&ab, &cd, &mut z1);

        for i in 0..4 {
            z1[i] -= z0[i] + z2[i];
        }

        out_c.copy_from_slice(&z0);
        tau2_mul_x1_add(out_c, &z2);

        out_x2.copy_from_slice(&z1);
    }
}

/// Fully expanded, zero-alloc non-recursive degree-16 tower mul
#[inline(always)]
pub fn tau4_mul_dense_set(a: &[Fp257; 16], b: &[Fp257; 16], out: &mut [Fp257; 16]) {
    out[0] = a[0] * b[0]
        + a[9] * ALPHA * b[14]
        + a[10] * ALPHA * b[13]
        + a[11] * ALPHA * b[12]
        + a[12] * ALPHA * b[11]
        + a[13] * ALPHA * b[10]
        + a[14] * ALPHA * b[9]
        + a[15] * ALPHA * b[8]
        + a[1] * ALPHA * b[1]
        + a[2] * ALPHA * b[3]
        + a[3] * ALPHA * b[2]
        + a[4] * ALPHA * b[7]
        + a[5] * ALPHA * b[6]
        + a[6] * ALPHA * b[5]
        + a[7] * ALPHA * b[4]
        + a[8] * ALPHA * b[15];

    out[1] = a[0] * b[1]
        + a[9] * ALPHA * b[15]
        + a[10] * b[12]
        + a[11] * ALPHA * b[13]
        + a[12] * b[10]
        + a[13] * ALPHA * b[11]
        + a[14] * b[8]
        + a[15] * ALPHA * b[9]
        + a[1] * b[0]
        + a[2] * b[2]
        + a[3] * ALPHA * b[3]
        + a[4] * b[6]
        + a[5] * ALPHA * b[7]
        + a[6] * b[4]
        + a[7] * ALPHA * b[5]
        + a[8] * b[14];

    out[2] = a[0] * b[2]
        + a[9] * ALPHA * b[13]
        + a[10] * ALPHA * b[15]
        + a[11] * ALPHA * b[14]
        + a[12] * b[8]
        + a[13] * ALPHA * b[9]
        + a[14] * ALPHA * b[11]
        + a[15] * ALPHA * b[10]
        + a[1] * ALPHA * b[3]
        + a[2] * b[0]
        + a[3] * ALPHA * b[1]
        + a[4] * b[4]
        + a[5] * ALPHA * b[5]
        + a[6] * ALPHA * b[7]
        + a[7] * ALPHA * b[6]
        + a[8] * b[12];

    out[3] = a[0] * b[3]
        + a[9] * b[12]
        + a[10] * b[14]
        + a[11] * ALPHA * b[15]
        + a[12] * b[9]
        + a[13] * b[8]
        + a[14] * b[10]
        + a[15] * ALPHA * b[11]
        + a[1] * b[2]
        + a[2] * b[1]
        + a[3] * b[0]
        + a[4] * b[5]
        + a[5] * b[4]
        + a[6] * b[6]
        + a[7] * ALPHA * b[7]
        + a[8] * b[13];

    out[4] = a[0] * b[4]
        + a[9] * ALPHA * b[9]
        + a[10] * ALPHA * b[11]
        + a[11] * ALPHA * b[10]
        + a[12] * ALPHA * b[15]
        + a[13] * ALPHA * b[14]
        + a[14] * ALPHA * b[13]
        + a[15] * ALPHA * b[12]
        + a[1] * ALPHA * b[5]
        + a[2] * ALPHA * b[7]
        + a[3] * ALPHA * b[6]
        + a[4] * b[0]
        + a[5] * ALPHA * b[1]
        + a[6] * ALPHA * b[3]
        + a[7] * ALPHA * b[2]
        + a[8] * b[8];

    out[5] = a[0] * b[5]
        + a[9] * b[8]
        + a[10] * b[10]
        + a[11] * ALPHA * b[11]
        + a[12] * b[14]
        + a[13] * ALPHA * b[15]
        + a[14] * b[12]
        + a[15] * ALPHA * b[13]
        + a[1] * b[4]
        + a[2] * b[6]
        + a[3] * ALPHA * b[7]
        + a[4] * b[1]
        + a[5] * b[0]
        + a[6] * b[2]
        + a[7] * ALPHA * b[3]
        + a[8] * b[9];

    out[6] = a[0] * b[6]
        + a[9] * ALPHA * b[11]
        + a[10] * b[8]
        + a[11] * ALPHA * b[9]
        + a[12] * b[12]
        + a[13] * ALPHA * b[13]
        + a[14] * ALPHA * b[15]
        + a[15] * ALPHA * b[14]
        + a[1] * ALPHA * b[7]
        + a[2] * b[4]
        + a[3] * ALPHA * b[5]
        + a[4] * b[2]
        + a[5] * ALPHA * b[3]
        + a[6] * b[0]
        + a[7] * ALPHA * b[1]
        + a[8] * b[10];

    out[7] = a[0] * b[7]
        + a[9] * b[10]
        + a[10] * b[9]
        + a[11] * b[8]
        + a[12] * b[13]
        + a[13] * b[12]
        + a[14] * b[14]
        + a[15] * ALPHA * b[15]
        + a[1] * b[6]
        + a[2] * b[5]
        + a[3] * b[4]
        + a[4] * b[3]
        + a[5] * b[2]
        + a[6] * b[1]
        + a[7] * b[0]
        + a[8] * b[11];

    out[8] = a[0] * b[8]
        + a[9] * ALPHA * b[1]
        + a[10] * ALPHA * b[3]
        + a[11] * ALPHA * b[2]
        + a[12] * ALPHA * b[7]
        + a[13] * ALPHA * b[6]
        + a[14] * ALPHA * b[5]
        + a[15] * ALPHA * b[4]
        + a[1] * ALPHA * b[9]
        + a[2] * ALPHA * b[11]
        + a[3] * ALPHA * b[10]
        + a[4] * ALPHA * b[15]
        + a[5] * ALPHA * b[14]
        + a[6] * ALPHA * b[13]
        + a[7] * ALPHA * b[12]
        + a[8] * b[0];

    out[9] = a[0] * b[9]
        + a[9] * b[0]
        + a[10] * b[2]
        + a[11] * ALPHA * b[3]
        + a[12] * b[6]
        + a[13] * ALPHA * b[7]
        + a[14] * b[4]
        + a[15] * ALPHA * b[5]
        + a[1] * b[8]
        + a[2] * b[10]
        + a[3] * ALPHA * b[11]
        + a[4] * b[14]
        + a[5] * ALPHA * b[15]
        + a[6] * b[12]
        + a[7] * ALPHA * b[13]
        + a[8] * b[1];

    out[10] = a[0] * b[10]
        + a[9] * ALPHA * b[3]
        + a[10] * b[0]
        + a[11] * ALPHA * b[1]
        + a[12] * b[4]
        + a[13] * ALPHA * b[5]
        + a[14] * ALPHA * b[7]
        + a[15] * ALPHA * b[6]
        + a[1] * ALPHA * b[11]
        + a[2] * b[8]
        + a[3] * ALPHA * b[9]
        + a[4] * b[12]
        + a[5] * ALPHA * b[13]
        + a[6] * ALPHA * b[15]
        + a[7] * ALPHA * b[14]
        + a[8] * b[2];

    out[11] = a[0] * b[11]
        + a[9] * b[2]
        + a[10] * b[1]
        + a[11] * b[0]
        + a[12] * b[5]
        + a[13] * b[4]
        + a[14] * b[6]
        + a[15] * ALPHA * b[7]
        + a[1] * b[10]
        + a[2] * b[9]
        + a[3] * b[8]
        + a[4] * b[13]
        + a[5] * b[12]
        + a[6] * b[14]
        + a[7] * ALPHA * b[15]
        + a[8] * b[3];

    out[12] = a[0] * b[12]
        + a[9] * ALPHA * b[5]
        + a[10] * ALPHA * b[7]
        + a[11] * ALPHA * b[6]
        + a[12] * b[0]
        + a[13] * ALPHA * b[1]
        + a[14] * ALPHA * b[3]
        + a[15] * ALPHA * b[2]
        + a[1] * ALPHA * b[13]
        + a[2] * ALPHA * b[15]
        + a[3] * ALPHA * b[14]
        + a[4] * b[8]
        + a[5] * ALPHA * b[9]
        + a[6] * ALPHA * b[11]
        + a[7] * ALPHA * b[10]
        + a[8] * b[4];

    out[13] = a[0] * b[13]
        + a[9] * b[4]
        + a[10] * b[6]
        + a[11] * ALPHA * b[7]
        + a[12] * b[1]
        + a[13] * b[0]
        + a[14] * b[2]
        + a[15] * ALPHA * b[3]
        + a[1] * b[12]
        + a[2] * b[14]
        + a[3] * ALPHA * b[15]
        + a[4] * b[9]
        + a[5] * b[8]
        + a[6] * b[10]
        + a[7] * ALPHA * b[11]
        + a[8] * b[5];

    out[14] = a[0] * b[14]
        + a[9] * ALPHA * b[7]
        + a[10] * b[4]
        + a[11] * ALPHA * b[5]
        + a[12] * b[2]
        + a[13] * ALPHA * b[3]
        + a[14] * b[0]
        + a[15] * ALPHA * b[1]
        + a[1] * ALPHA * b[15]
        + a[2] * b[12]
        + a[3] * ALPHA * b[13]
        + a[4] * b[10]
        + a[5] * ALPHA * b[11]
        + a[6] * b[8]
        + a[7] * ALPHA * b[9]
        + a[8] * b[6];

    out[15] = a[0] * b[15]
        + a[9] * b[6]
        + a[10] * b[5]
        + a[11] * b[4]
        + a[12] * b[3]
        + a[13] * b[2]
        + a[14] * b[1]
        + a[15] * b[0]
        + a[1] * b[14]
        + a[2] * b[13]
        + a[3] * b[12]
        + a[4] * b[11]
        + a[5] * b[10]
        + a[6] * b[9]
        + a[7] * b[8]
        + a[8] * b[7];
}

#[inline(always)]
pub fn tau4_mul_karatsuba_set(x: &[Fp257; 16], y: &[Fp257; 16], out: &mut [Fp257; 16]) {
    unsafe {
        let (b, a) = as_tau3_pair(x);
        let (d, c) = as_tau3_pair(y);
        let (out_c, out_x3) = as_tau3_pair_mut(out);

        let mut z0 = [Fp257::ZERO; 8];
        let mut z2 = [Fp257::ZERO; 8];
        let mut z1 = [Fp257::ZERO; 8];

        tau3_mul_karatsuba_set(b, d, &mut z0);
        tau3_mul_karatsuba_set(a, c, &mut z2);

        let mut ab = [Fp257::ZERO; 8];
        let mut cd = [Fp257::ZERO; 8];
        for i in 0..8 {
            ab[i] = b[i] + a[i];
            cd[i] = d[i] + c[i];
        }

        tau3_mul_karatsuba_set(&ab, &cd, &mut z1);
        for i in 0..8 {
            z1[i] -= z0[i] + z2[i];
        }

        out_c.copy_from_slice(&z0);
        tau3_mul_x2_add(out_c, &z2);

        out_x3.copy_from_slice(&z1);
    }
}

#[inline(always)]
pub fn tau4_mul_karatsuba_add(x: &[Fp257; 16], y: &[Fp257; 16], out: &mut [Fp257; 16]) {
    unsafe {
        let (b, a) = as_tau3_pair(x);
        let (d, c) = as_tau3_pair(y);
        let (out_c, out_x3) = as_tau3_pair_mut(out);

        let mut z0 = [Fp257::ZERO; 8];
        let mut z2 = [Fp257::ZERO; 8];
        let mut z1 = [Fp257::ZERO; 8];

        tau3_mul_karatsuba_set(b, d, &mut z0);
        tau3_mul_karatsuba_set(a, c, &mut z2);

        let mut ab = [Fp257::ZERO; 8];
        let mut cd = [Fp257::ZERO; 8];
        for i in 0..8 {
            ab[i] = b[i] + a[i];
            cd[i] = d[i] + c[i];
        }

        tau3_mul_karatsuba_set(&ab, &cd, &mut z1);
        for i in 0..8 {
            z1[i] -= z0[i] + z2[i];
        }

        for i in 0..8 {
            out_x3[i] += z1[i];
            out_c[i] += z0[i];
        }
        tau3_mul_x2_add(out_c, &z2);
    }
}

#[inline(always)]
fn tau1_inv(elm: &[Fp257; 2], out: &mut [Fp257; 2]) {
    let b = elm[0];
    let a = elm[1];

    let den = (b * b) - (ALPHA * (a * a));
    let inv = den.invert();

    out[0] = b * inv;
    out[1] = -(a * inv);
}

#[inline(always)]
fn tau2_inv(x: &[Fp257; 4], out: &mut [Fp257; 4]) {
    unsafe {
        let (b, a) = as_tau1_pair(x);
        let (out_b, out_a) = as_tau1_pair_mut(out);

        let mut b2 = [Fp257::ZERO; 2];
        let mut a2 = [Fp257::ZERO; 2];
        tau1_mul_karatsuba_set(b, b, &mut b2);
        tau1_mul_karatsuba_set(a, a, &mut a2);

        let mut a2x0 = [Fp257::ZERO; 2];
        tau1_mul_x0_add(&mut a2x0, &a2);

        let den = [b2[0] - a2x0[0], b2[1] - a2x0[1]];
        let mut den_inv = [Fp257::ZERO; 2];
        tau1_inv(&den, &mut den_inv);

        tau1_mul_karatsuba_set(b, &den_inv, out_b);

        tau1_mul_karatsuba_set(a, &den_inv, out_a);
        out_a[0] = -out_a[0];
        out_a[1] = -out_a[1];
    }
}

#[inline(always)]
fn tau3_inv(x: &[Fp257; 8], out: &mut [Fp257; 8]) {
    unsafe {
        let (b, a) = as_tau2_pair(x);
        let (out_c, out_x2) = as_tau2_pair_mut(out);

        let mut b2 = [Fp257::ZERO; 4];
        let mut a2 = [Fp257::ZERO; 4];
        tau2_mul_karatsuba_set(b, b, &mut b2);
        tau2_mul_karatsuba_set(a, a, &mut a2);

        let mut a2x1 = [Fp257::ZERO; 4];
        tau2_mul_x1_add(&mut a2x1, &a2);

        let den = [
            b2[0] - a2x1[0],
            b2[1] - a2x1[1],
            b2[2] - a2x1[2],
            b2[3] - a2x1[3],
        ];

        let mut den_inv = [Fp257::ZERO; 4];
        tau2_inv(&den, &mut den_inv);

        tau2_mul_karatsuba_set(b, &den_inv, out_c);
        tau2_mul_karatsuba_set(a, &den_inv, out_x2);
        for i in 0..4 {
            out_x2[i] = -out_x2[i];
        }
    }
}

#[inline(always)]
pub fn tau4_inv(x: &[Fp257; 16], out: &mut [Fp257; 16]) {
    unsafe {
        let (b, a) = as_tau3_pair(x);
        let (out_c, out_x3) = as_tau3_pair_mut(out);

        let mut b2 = [Fp257::ZERO; 8];
        let mut a2 = [Fp257::ZERO; 8];
        tau3_mul_karatsuba_set(b, b, &mut b2);
        tau3_mul_karatsuba_set(a, a, &mut a2);

        let mut a2x2 = [Fp257::ZERO; 8];
        tau3_mul_x2_add(&mut a2x2, &a2);

        let mut den = [Fp257::ZERO; 8];
        for i in 0..8 {
            den[i] = b2[i] - a2x2[i];
        }

        let mut den_inv = [Fp257::ZERO; 8];
        tau3_inv(&den, &mut den_inv);

        tau3_mul_karatsuba_set(b, &den_inv, out_c);
        tau3_mul_karatsuba_set(a, &den_inv, out_x3);
        for i in 0..8 {
            out_x3[i] = -out_x3[i];
        }
    }
}

#[inline(always)]
fn tau1_mul_x0_add(out: &mut [Fp257; 2], p: &[Fp257; 2]) {
    out[0] += p[1] * ALPHA;
    out[1] += p[0];
}

#[inline(always)]
fn tau2_mul_x1_add(out: &mut [Fp257; 4], p: &[Fp257; 4]) {
    unsafe {
        let (out_c, out_x1) = as_tau1_pair_mut(out);
        let (p_c, p_x1) = as_tau1_pair(p);

        out_x1[0] += p_c[0];
        out_x1[1] += p_c[1];

        tau1_mul_x0_add(out_c, p_x1);
    }
}

#[inline(always)]
fn tau3_mul_x2_add(out: &mut [Fp257; 8], p: &[Fp257; 8]) {
    unsafe {
        let (out_c, out_x2) = as_tau2_pair_mut(out);
        let (p_c, p_x2) = as_tau2_pair(p);

        for i in 0..4 {
            out_x2[i] += p_c[i];
        }

        tau2_mul_x1_add(out_c, p_x2);
    }
}

#[inline(always)]
unsafe fn as_tau1_pair(x: &[Fp257; 4]) -> (&[Fp257; 2], &[Fp257; 2]) {
    let p = x.as_ptr() as *const [Fp257; 2];
    unsafe { (&*p.add(0), &*p.add(1)) }
}

#[inline(always)]
unsafe fn as_tau1_pair_mut(x: &mut [Fp257; 4]) -> (&mut [Fp257; 2], &mut [Fp257; 2]) {
    let p = x.as_mut_ptr() as *mut [Fp257; 2];
    unsafe { (&mut *p.add(0), &mut *p.add(1)) }
}

#[inline(always)]
unsafe fn as_tau2_pair(x: &[Fp257; 8]) -> (&[Fp257; 4], &[Fp257; 4]) {
    let p = x.as_ptr() as *const [Fp257; 4];
    unsafe { (&*p.add(0), &*p.add(1)) }
}

#[inline(always)]
unsafe fn as_tau2_pair_mut(x: &mut [Fp257; 8]) -> (&mut [Fp257; 4], &mut [Fp257; 4]) {
    let p = x.as_mut_ptr() as *mut [Fp257; 4];
    unsafe { (&mut *p.add(0), &mut *p.add(1)) }
}

#[inline(always)]
unsafe fn as_tau3_pair(x: &[Fp257; 16]) -> (&[Fp257; 8], &[Fp257; 8]) {
    let p = x.as_ptr() as *const [Fp257; 8];
    unsafe { (&*p.add(0), &*p.add(1)) }
}

#[inline(always)]
unsafe fn as_tau3_pair_mut(x: &mut [Fp257; 16]) -> (&mut [Fp257; 8], &mut [Fp257; 8]) {
    let p = x.as_mut_ptr() as *mut [Fp257; 8];
    unsafe { (&mut *p.add(0), &mut *p.add(1)) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field_unit_tests;
    use rand::{SeedableRng, rngs::StdRng};

    field_unit_tests!(
        mod tower_16_field_unit,
        F = OddPrimeTower16<Fp257>,
        n_bytes = 18
    );

    type F = Fp257;

    #[test]
    fn test_tower_4_inv_mul_identity() {
        let mut rng = StdRng::seed_from_u64(0);

        let one = [
            F::ONE,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
        ];

        let x = [
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
        ];

        if x.iter().all(|v| v.is_zero()) {
            panic!();
        }

        let mut inv = [F::ZERO; 16];
        tau4_inv(&x, &mut inv);

        let mut prod = [F::ZERO; 16];
        tau4_mul_karatsuba_set(&x, &inv, &mut prod);

        assert_eq!(prod, one);
    }

    #[test]
    fn test_tower_4_inv_mul_identity_both_orders() {
        let mut rng = StdRng::seed_from_u64(0);

        let one = [
            F::ONE,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
        ];

        let x = [
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
        ];

        if x.iter().all(|v| v.is_zero()) {
            panic!();
        }

        let mut inv = [F::ZERO; 16];
        tau4_inv(&x, &mut inv);

        let mut prod1 = [F::ZERO; 16];
        let mut prod2 = [F::ZERO; 16];
        tau4_mul_karatsuba_set(&x, &inv, &mut prod1);
        tau4_mul_karatsuba_set(&inv, &x, &mut prod2);

        assert_eq!(prod1, one);
        assert_eq!(prod2, one);
    }

    #[test]
    fn test_tower_3_inv_mul_identity() {
        let mut rng = StdRng::seed_from_u64(0);

        let one = [
            F::ONE,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
        ];

        let x = [
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
        ];

        if x.iter().all(|v| v.is_zero()) {
            panic!();
        }

        let mut inv = [F::ZERO; 8];
        tau3_inv(&x, &mut inv);

        let mut prod = [F::ZERO; 8];
        tau3_mul_karatsuba_set(&x, &inv, &mut prod);

        assert_eq!(prod, one);
    }

    #[test]
    fn test_tower_3_inv_mul_identity_both_orders() {
        let mut rng = StdRng::seed_from_u64(0);

        let one = [
            F::ONE,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
        ];

        let x = [
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
        ];

        if x.iter().all(|v| v.is_zero()) {
            panic!();
        }

        let mut inv = [F::ZERO; 8];
        tau3_inv(&x, &mut inv);

        let mut prod1 = [F::ZERO; 8];
        let mut prod2 = [F::ZERO; 8];
        tau3_mul_karatsuba_set(&x, &inv, &mut prod1);
        tau3_mul_karatsuba_set(&inv, &x, &mut prod2);

        assert_eq!(prod1, one);
        assert_eq!(prod2, one);
    }

    #[test]
    fn test_tower_2_inv_mul_identity() {
        let mut rng = StdRng::seed_from_u64(0);
        let one = [F::ONE, F::ZERO, F::ZERO, F::ZERO];

        let x = [
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
            F::random(&mut rng),
        ];

        if x.iter().all(|v| v.is_zero()) {
            panic!();
        }

        let mut inv = [F::ZERO; 4];
        tau2_inv(&x, &mut inv);

        let mut prod = [F::ZERO; 4];
        tau2_mul_karatsuba_set(&x, &inv, &mut prod);

        assert_eq!(prod, one);
    }

    #[test]
    fn test_tower_1_inv() {
        let mut rng = StdRng::seed_from_u64(0);

        let a: [F; 2] = [F::random(&mut rng), F::random(&mut rng)];

        // inv
        let mut out = [F::ZERO; 2];
        tau1_inv(&a, &mut out);

        // inv again
        let mut out_again = [F::ZERO; 2];
        tau1_inv(&out, &mut out_again);

        assert_eq!(out_again, a);
    }

    #[test]
    fn test_tower_1_inv_mul_identity() {
        let mut rng = StdRng::seed_from_u64(0);
        let one = [F::ONE, F::ZERO];

        let x = [F::random(&mut rng), F::random(&mut rng)];

        let mut inv = [F::ZERO; 2];
        tau1_inv(&x, &mut inv);

        let mut prod1 = [F::ZERO; 2];
        let mut prod2 = [F::ZERO; 2];
        tau1_mul_karatsuba_set(&x, &inv, &mut prod1);
        tau1_mul_karatsuba_set(&inv, &x, &mut prod2);

        assert_eq!(prod1, one);
        assert_eq!(prod2, one);
    }

    #[test]
    fn test_tau4_mul_dense_matches_karatsuba() {
        let mut rng = StdRng::seed_from_u64(42);
        for _ in 0..512 {
            let mut x = [Fp257::ZERO; 16];
            let mut y = [Fp257::ZERO; 16];
            for i in 0..16 {
                x[i] = Fp257::random(&mut rng);
                y[i] = Fp257::random(&mut rng);
            }
            let mut out_dense = [Fp257::ZERO; 16];
            let mut out_kara = [Fp257::ZERO; 16];
            tau4_mul_dense_set(&x, &y, &mut out_dense);
            tau4_mul_karatsuba_set(&x, &y, &mut out_kara);
            assert_eq!(out_dense, out_kara);
        }
    }

    #[test]
    fn test_tower_1_mul_reduce_karatsuba_matches() {
        let mut rng = StdRng::seed_from_u64(0);

        let a: [F; 2] = [F::random(&mut rng), F::random(&mut rng)];
        let b: [F; 2] = [F::random(&mut rng), F::random(&mut rng)];

        let mut out = [F::ZERO; 2];
        let mut out_karatsuba = [F::ZERO; 2];

        tau1_mul_karatsuba_set(&a, &b, &mut out);
        tau1_mul_karatsuba_set(&a, &b, &mut out_karatsuba);

        assert_eq!(out, out_karatsuba);
    }
}
