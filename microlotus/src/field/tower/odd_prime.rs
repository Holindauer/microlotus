use crate::field::{extension_field::ExtensionField, falcon::Fp12289, fermat::Fp257, field::Field};
use core::convert::TryInto;
use rand::Rng;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

/// Subfield parameters for the degree-16 odd-prime tower.
///
/// `tau_1 = tau_0[X_0] / (X_0^2 - TOWER_ALPHA)` with `TOWER_ALPHA` a non-quadratic
/// residue in the subfield. `COEFF_HI_BITS` is the number of high bits packed per
/// coefficient beyond the low byte in the tower's compressed encoding.
pub trait OddPrimeTowerSubfield: Field {
    const TOWER_ALPHA: Self;
    const COEFF_HI_BITS: usize;
}

impl OddPrimeTowerSubfield for Fp257 {
    const TOWER_ALPHA: Self = Fp257(3);
    const COEFF_HI_BITS: usize = 1;
}

impl OddPrimeTowerSubfield for Fp12289 {
    const TOWER_ALPHA: Self = Fp12289(11);
    const COEFF_HI_BITS: usize = 6;
}

/// Degree-16 tower extension over an odd prime subfield.
///
/// ```text
/// tau_0 = SF
/// tau_1 = tau_0[X_0] / (X_0^2 - TOWER_ALPHA)
/// tau_2 = tau_1[X_1] / (X_1^2 - X_0)
/// tau_3 = tau_2[X_2] / (X_2^2 - X_1)
/// tau_4 = tau_3[X_3] / (X_3^2 - X_2)
/// ```
///
/// Karatsuba multiply at `tau_1`:
/// `(ax + b)(cx + d) = (z1)x + (z0 + z2 * TOWER_ALPHA)` with `z0 = bd`, `z2 = ac`,
/// `z1 = (a+b)(c+d) - z2 - z0`. Higher levels follow the same pattern.
const EXT_DEGREE_16: usize = 16;

const fn hi_storage_bytes(n_coeffs: usize, hi_bits: usize) -> usize {
    (n_coeffs * hi_bits + 7) / 8
}

pub type FalconOddPrimeTower16 = OddPrimeTower16<Fp12289>;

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

impl<SF: OddPrimeTowerSubfield> OddPrimeTower16<SF> {
    #[inline(always)]
    fn mul_impl(&self, rhs: &Self) -> Self {
        let mut out = [SF::ZERO; EXT_DEGREE_16];
        tau4_mul_karatsuba_set(&self.coeffs, &rhs.coeffs, &mut out);
        Self { coeffs: out }
    }
}

impl<SF: OddPrimeTowerSubfield> Field for OddPrimeTower16<SF> {
    const ZERO: Self = OddPrimeTower16 {
        coeffs: [SF::ZERO; EXT_DEGREE_16],
    };
    const ONE: Self = {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_16];
        coeffs[0] = SF::ONE;
        OddPrimeTower16 { coeffs }
    };
    const N_BYTES: usize = EXT_DEGREE_16 + hi_storage_bytes(EXT_DEGREE_16, SF::COEFF_HI_BITS);

    fn is_zero(&self) -> bool {
        *self == Self::ZERO
    }

    fn invert(&self) -> Self {
        debug_assert!(!self.is_zero(), "Cannot compute inverse of zero");
        let mut out = [SF::ZERO; EXT_DEGREE_16];
        tau4_inv(&self.coeffs, &mut out);
        Self { coeffs: out }
    }

    fn random(rng: &mut impl Rng) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_16];
        for i in 0..EXT_DEGREE_16 {
            coeffs[i] = SF::random(rng);
        }
        Self { coeffs }
    }

    fn from_bytes(bytes: &[u8]) -> Self {
        debug_assert_eq!(bytes.len(), Self::N_BYTES);

        let mut lo = [0u8; EXT_DEGREE_16];
        lo.copy_from_slice(&bytes[..EXT_DEGREE_16]);

        let hi = &bytes[EXT_DEGREE_16..];
        let mut coeffs = [SF::ZERO; EXT_DEGREE_16];
        for i in 0..EXT_DEGREE_16 {
            let high = unpack_hi_bits(hi, i, SF::COEFF_HI_BITS);
            coeffs[i] = SF::from_bytes(&(lo[i] as u16 | (high << 8)).to_le_bytes());
        }
        OddPrimeTower16 { coeffs }
    }

    fn to_bytes(&self) -> Vec<u8> {
        let hi_len = hi_storage_bytes(EXT_DEGREE_16, SF::COEFF_HI_BITS);
        let mut lo = [0u8; EXT_DEGREE_16];
        let mut hi = vec![0u8; hi_len];
        for (i, &coeff) in self.coeffs.iter().enumerate() {
            let bytes = coeff.to_bytes();
            let v = u16::from_le_bytes([bytes[0], bytes[1]]);
            lo[i] = bytes[0];
            pack_hi_bits(
                &mut hi,
                i,
                SF::COEFF_HI_BITS,
                (v >> 8) & ((1 << SF::COEFF_HI_BITS) - 1),
            );
        }
        let mut out = Vec::with_capacity(Self::N_BYTES);
        out.extend_from_slice(&lo);
        out.extend_from_slice(&hi);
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

impl<SF: OddPrimeTowerSubfield> Mul for OddPrimeTower16<SF> {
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

impl<SF: OddPrimeTowerSubfield> MulAssign for OddPrimeTower16<SF> {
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

#[inline(always)]
fn unpack_hi_bits(hi: &[u8], idx: usize, hi_bits: usize) -> u16 {
    let bit_base = idx * hi_bits;
    let mut high = 0u16;
    for bit in 0..hi_bits {
        let pos = bit_base + bit;
        high |= (((hi[pos / 8] >> (pos % 8)) & 1) as u16) << bit;
    }
    high
}

#[inline(always)]
fn pack_hi_bits(hi: &mut [u8], idx: usize, hi_bits: usize, high: u16) {
    let bit_base = idx * hi_bits;
    for bit in 0..hi_bits {
        if (high >> bit) & 1 == 1 {
            let pos = bit_base + bit;
            hi[pos / 8] |= 1 << (pos % 8);
        }
    }
}

/// karatsuba multiplication for tau1, writes over out buf
#[inline(always)]
fn tau1_mul_karatsuba_set<SF: OddPrimeTowerSubfield>(a: &[SF; 2], b: &[SF; 2], out: &mut [SF; 2]) {
    let b0 = a[0];
    let a0 = a[1];
    let d0 = b[0];
    let c0 = b[1];

    let z0 = b0 * d0;
    let z2 = a0 * c0;
    let z1 = (a0 + b0) * (c0 + d0) - z2 - z0;

    out[0] = z0 + z2 * SF::TOWER_ALPHA;
    out[1] = z1;
}

#[inline(always)]
fn tau2_mul_karatsuba_set<SF: OddPrimeTowerSubfield>(x: &[SF; 4], y: &[SF; 4], out: &mut [SF; 4]) {
    unsafe {
        let (b, a) = as_tau1_pair(x);
        let (d, c) = as_tau1_pair(y);
        let (out_c, out_x1) = as_tau1_pair_mut(out);

        let mut z0 = [SF::ZERO; 2];
        let mut z2 = [SF::ZERO; 2];
        let mut z1 = [SF::ZERO; 2];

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
fn tau3_mul_karatsuba_set<SF: OddPrimeTowerSubfield>(x: &[SF; 8], y: &[SF; 8], out: &mut [SF; 8]) {
    unsafe {
        let (b, a) = as_tau2_pair(x);
        let (d, c) = as_tau2_pair(y);
        let (out_c, out_x2) = as_tau2_pair_mut(out);

        let mut z0 = [SF::ZERO; 4];
        let mut z2 = [SF::ZERO; 4];
        let mut z1 = [SF::ZERO; 4];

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

#[inline(always)]
pub fn tau4_mul_karatsuba_set<SF: OddPrimeTowerSubfield>(
    x: &[SF; 16],
    y: &[SF; 16],
    out: &mut [SF; 16],
) {
    unsafe {
        let (b, a) = as_tau3_pair(x);
        let (d, c) = as_tau3_pair(y);
        let (out_c, out_x3) = as_tau3_pair_mut(out);

        let mut z0 = [SF::ZERO; 8];
        let mut z2 = [SF::ZERO; 8];
        let mut z1 = [SF::ZERO; 8];

        tau3_mul_karatsuba_set(b, d, &mut z0);
        tau3_mul_karatsuba_set(a, c, &mut z2);

        let mut ab = [SF::ZERO; 8];
        let mut cd = [SF::ZERO; 8];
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
pub fn tau4_mul_karatsuba_add<SF: OddPrimeTowerSubfield>(
    x: &[SF; 16],
    y: &[SF; 16],
    out: &mut [SF; 16],
) {
    unsafe {
        let (b, a) = as_tau3_pair(x);
        let (d, c) = as_tau3_pair(y);
        let (out_c, out_x3) = as_tau3_pair_mut(out);

        let mut z0 = [SF::ZERO; 8];
        let mut z2 = [SF::ZERO; 8];
        let mut z1 = [SF::ZERO; 8];

        tau3_mul_karatsuba_set(b, d, &mut z0);
        tau3_mul_karatsuba_set(a, c, &mut z2);

        let mut ab = [SF::ZERO; 8];
        let mut cd = [SF::ZERO; 8];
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
fn tau1_inv<SF: OddPrimeTowerSubfield>(elm: &[SF; 2], out: &mut [SF; 2]) {
    let b = elm[0];
    let a = elm[1];

    let den = (b * b) - (SF::TOWER_ALPHA * (a * a));
    let inv = den.invert();

    out[0] = b * inv;
    out[1] = -(a * inv);
}

#[inline(always)]
fn tau2_inv<SF: OddPrimeTowerSubfield>(x: &[SF; 4], out: &mut [SF; 4]) {
    unsafe {
        let (b, a) = as_tau1_pair(x);
        let (out_b, out_a) = as_tau1_pair_mut(out);

        let mut b2 = [SF::ZERO; 2];
        let mut a2 = [SF::ZERO; 2];
        tau1_mul_karatsuba_set(b, b, &mut b2);
        tau1_mul_karatsuba_set(a, a, &mut a2);

        let mut a2x0 = [SF::ZERO; 2];
        tau1_mul_x0_add(&mut a2x0, &a2);

        let den = [b2[0] - a2x0[0], b2[1] - a2x0[1]];
        let mut den_inv = [SF::ZERO; 2];
        tau1_inv(&den, &mut den_inv);

        tau1_mul_karatsuba_set(b, &den_inv, out_b);

        tau1_mul_karatsuba_set(a, &den_inv, out_a);
        out_a[0] = -out_a[0];
        out_a[1] = -out_a[1];
    }
}

#[inline(always)]
fn tau3_inv<SF: OddPrimeTowerSubfield>(x: &[SF; 8], out: &mut [SF; 8]) {
    unsafe {
        let (b, a) = as_tau2_pair(x);
        let (out_c, out_x2) = as_tau2_pair_mut(out);

        let mut b2 = [SF::ZERO; 4];
        let mut a2 = [SF::ZERO; 4];
        tau2_mul_karatsuba_set(b, b, &mut b2);
        tau2_mul_karatsuba_set(a, a, &mut a2);

        let mut a2x1 = [SF::ZERO; 4];
        tau2_mul_x1_add(&mut a2x1, &a2);

        let den = [
            b2[0] - a2x1[0],
            b2[1] - a2x1[1],
            b2[2] - a2x1[2],
            b2[3] - a2x1[3],
        ];

        let mut den_inv = [SF::ZERO; 4];
        tau2_inv(&den, &mut den_inv);

        tau2_mul_karatsuba_set(b, &den_inv, out_c);
        tau2_mul_karatsuba_set(a, &den_inv, out_x2);
        for i in 0..4 {
            out_x2[i] = -out_x2[i];
        }
    }
}

#[inline(always)]
pub fn tau4_inv<SF: OddPrimeTowerSubfield>(x: &[SF; 16], out: &mut [SF; 16]) {
    unsafe {
        let (b, a) = as_tau3_pair(x);
        let (out_c, out_x3) = as_tau3_pair_mut(out);

        let mut b2 = [SF::ZERO; 8];
        let mut a2 = [SF::ZERO; 8];
        tau3_mul_karatsuba_set(b, b, &mut b2);
        tau3_mul_karatsuba_set(a, a, &mut a2);

        let mut a2x2 = [SF::ZERO; 8];
        tau3_mul_x2_add(&mut a2x2, &a2);

        let mut den = [SF::ZERO; 8];
        for i in 0..8 {
            den[i] = b2[i] - a2x2[i];
        }

        let mut den_inv = [SF::ZERO; 8];
        tau3_inv(&den, &mut den_inv);

        tau3_mul_karatsuba_set(b, &den_inv, out_c);
        tau3_mul_karatsuba_set(a, &den_inv, out_x3);
        for i in 0..8 {
            out_x3[i] = -out_x3[i];
        }
    }
}

#[inline(always)]
fn tau1_mul_x0_add<SF: OddPrimeTowerSubfield>(out: &mut [SF; 2], p: &[SF; 2]) {
    out[0] += p[1] * SF::TOWER_ALPHA;
    out[1] += p[0];
}

#[inline(always)]
fn tau2_mul_x1_add<SF: OddPrimeTowerSubfield>(out: &mut [SF; 4], p: &[SF; 4]) {
    unsafe {
        let (out_c, out_x1) = as_tau1_pair_mut(out);
        let (p_c, p_x1) = as_tau1_pair(p);

        out_x1[0] += p_c[0];
        out_x1[1] += p_c[1];

        tau1_mul_x0_add(out_c, p_x1);
    }
}

#[inline(always)]
fn tau3_mul_x2_add<SF: OddPrimeTowerSubfield>(out: &mut [SF; 8], p: &[SF; 8]) {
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
unsafe fn as_tau1_pair<SF>(x: &[SF; 4]) -> (&[SF; 2], &[SF; 2]) {
    let p = x.as_ptr() as *const [SF; 2];
    unsafe { (&*p.add(0), &*p.add(1)) }
}

#[inline(always)]
unsafe fn as_tau1_pair_mut<SF>(x: &mut [SF; 4]) -> (&mut [SF; 2], &mut [SF; 2]) {
    let p = x.as_mut_ptr() as *mut [SF; 2];
    unsafe { (&mut *p.add(0), &mut *p.add(1)) }
}

#[inline(always)]
unsafe fn as_tau2_pair<SF>(x: &[SF; 8]) -> (&[SF; 4], &[SF; 4]) {
    let p = x.as_ptr() as *const [SF; 4];
    unsafe { (&*p.add(0), &*p.add(1)) }
}

#[inline(always)]
unsafe fn as_tau2_pair_mut<SF>(x: &mut [SF; 8]) -> (&mut [SF; 4], &mut [SF; 4]) {
    let p = x.as_mut_ptr() as *mut [SF; 4];
    unsafe { (&mut *p.add(0), &mut *p.add(1)) }
}

#[inline(always)]
unsafe fn as_tau3_pair<SF>(x: &[SF; 16]) -> (&[SF; 8], &[SF; 8]) {
    let p = x.as_ptr() as *const [SF; 8];
    unsafe { (&*p.add(0), &*p.add(1)) }
}

#[inline(always)]
unsafe fn as_tau3_pair_mut<SF>(x: &mut [SF; 16]) -> (&mut [SF; 8], &mut [SF; 8]) {
    let p = x.as_mut_ptr() as *mut [SF; 8];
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

    field_unit_tests!(
        mod falcon_tower_16_field_unit,
        F = FalconOddPrimeTower16,
        n_bytes = 28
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
