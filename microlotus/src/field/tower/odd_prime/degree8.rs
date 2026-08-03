use super::codec::{decode_subfield_coeff, hi_storage_bytes, pack_hi_bits, unpack_hi_bits};
use super::{OddPrimeTowerExtension, OddPrimeTowerSubfield};
use crate::field::{extension_field::ExtensionField, falcon::Fp12289, field::Field};
use core::convert::TryInto;
use rand::Rng;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

/// Degree-8 tower extension over an odd prime subfield.
///
/// ```text
/// tau_0 = SF
/// tau_1 = tau_0[X_0] / (X_0^2 - TOWER_ALPHA)
/// tau_2 = tau_1[X_1] / (X_1^2 - X_0)
/// tau_3 = tau_2[X_2] / (X_2^2 - X_1)
/// ```
const EXT_DEGREE_8: usize = 8;

pub type FalconOddPrimeTower8 = OddPrimeTower8<Fp12289>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OddPrimeTower8<SF: Field> {
    pub coeffs: [SF; EXT_DEGREE_8],
}

impl<SF: Field> OddPrimeTower8<SF> {
    pub fn new(coeffs: [SF; EXT_DEGREE_8]) -> Self {
        Self { coeffs }
    }

    pub fn all_ones() -> Self {
        Self {
            coeffs: [SF::ONE; EXT_DEGREE_8],
        }
    }

    const fn lift_subfield(f: SF) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_8];
        coeffs[0] = f;
        Self { coeffs }
    }

    #[inline(always)]
    pub fn scale_subfield(&self, s: SF) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_8];
        for i in 0..EXT_DEGREE_8 {
            coeffs[i] = self.coeffs[i] * s;
        }
        Self { coeffs }
    }
}

impl<SF: OddPrimeTowerSubfield> OddPrimeTower8<SF> {
    #[inline(always)]
    fn mul_impl(&self, rhs: &Self) -> Self {
        let mut out = [SF::ZERO; EXT_DEGREE_8];
        if SF::MODULUS_U64 < (1u64 << 16) {
            tau3_mul_lazy_set(&self.coeffs, &rhs.coeffs, &mut out);
        } else {
            tau3_mul_karatsuba_set(&self.coeffs, &rhs.coeffs, &mut out);
        }
        Self { coeffs: out }
    }
}

impl<SF: OddPrimeTowerSubfield> Field for OddPrimeTower8<SF> {
    const ZERO: Self = Self {
        coeffs: [SF::ZERO; EXT_DEGREE_8],
    };
    const ONE: Self = {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_8];
        coeffs[0] = SF::ONE;
        Self { coeffs }
    };
    const N_BYTES: usize = EXT_DEGREE_8 + hi_storage_bytes(EXT_DEGREE_8, SF::COEFF_HI_BITS);

    fn is_zero(&self) -> bool {
        *self == Self::ZERO
    }

    fn invert(&self) -> Self {
        debug_assert!(!self.is_zero(), "Cannot compute inverse of zero");
        let mut out = [SF::ZERO; EXT_DEGREE_8];
        tau3_inv(&self.coeffs, &mut out);
        Self { coeffs: out }
    }

    fn random(rng: &mut impl Rng) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_8];
        for coeff in &mut coeffs {
            *coeff = SF::random(rng);
        }
        Self { coeffs }
    }

    fn from_bytes(bytes: &[u8]) -> Self {
        debug_assert_eq!(bytes.len(), Self::N_BYTES);

        let mut lo = [0u8; EXT_DEGREE_8];
        lo.copy_from_slice(&bytes[..EXT_DEGREE_8]);

        let hi = &bytes[EXT_DEGREE_8..];
        let mut coeffs = [SF::ZERO; EXT_DEGREE_8];
        for i in 0..EXT_DEGREE_8 {
            let high = unpack_hi_bits(hi, i, SF::COEFF_HI_BITS);
            coeffs[i] = decode_subfield_coeff::<SF>(lo[i], high);
        }
        Self { coeffs }
    }

    fn to_bytes(&self) -> Vec<u8> {
        let hi_len = hi_storage_bytes(EXT_DEGREE_8, SF::COEFF_HI_BITS);
        let mut lo = [0u8; EXT_DEGREE_8];
        let mut hi = vec![0u8; hi_len];
        let hi_mask = if SF::COEFF_HI_BITS >= 64 {
            u64::MAX
        } else {
            (1u64 << SF::COEFF_HI_BITS) - 1
        };
        for (i, &coeff) in self.coeffs.iter().enumerate() {
            let v = coeff.to_u64();
            lo[i] = (v & 0xff) as u8;
            pack_hi_bits(&mut hi, i, SF::COEFF_HI_BITS, (v >> 8) & hi_mask);
        }
        let mut out = Vec::with_capacity(Self::N_BYTES);
        out.extend_from_slice(&lo);
        out.extend_from_slice(&hi);
        out
    }
}

impl<SF: Field> Neg for OddPrimeTower8<SF> {
    type Output = Self;

    fn neg(self) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_8];
        for (out, value) in coeffs.iter_mut().zip(self.coeffs) {
            *out = -value;
        }
        Self { coeffs }
    }
}

impl<SF: Field> Add for OddPrimeTower8<SF> {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_8];
        for (i, out) in coeffs.iter_mut().enumerate() {
            *out = self.coeffs[i] + rhs.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: Field> Sub for OddPrimeTower8<SF> {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_8];
        for (i, out) in coeffs.iter_mut().enumerate() {
            *out = self.coeffs[i] - rhs.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: OddPrimeTowerSubfield> Mul for OddPrimeTower8<SF> {
    type Output = Self;

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_impl(&rhs)
    }
}

impl<SF: Field> AddAssign for OddPrimeTower8<SF> {
    fn add_assign(&mut self, rhs: Self) {
        for i in 0..EXT_DEGREE_8 {
            self.coeffs[i] += rhs.coeffs[i];
        }
    }
}

impl<SF: Field> SubAssign for OddPrimeTower8<SF> {
    fn sub_assign(&mut self, rhs: Self) {
        for i in 0..EXT_DEGREE_8 {
            self.coeffs[i] -= rhs.coeffs[i];
        }
    }
}

impl<SF: OddPrimeTowerSubfield> MulAssign for OddPrimeTower8<SF> {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_impl(&rhs);
    }
}

impl<F: Field> ExtensionField<F> for OddPrimeTower8<F>
where
    OddPrimeTower8<F>: Field,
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

impl<F: OddPrimeTowerSubfield> OddPrimeTowerExtension<F> for OddPrimeTower8<F> {
    type Acc = [u64; 8];
    const ACC_MUL_CAP: usize = 1 << 25;

    #[inline(always)]
    fn scale_subfield(&self, scalar: F) -> Self {
        OddPrimeTower8::scale_subfield(self, scalar)
    }

    #[inline(always)]
    fn zero_acc() -> Self::Acc {
        [0; 8]
    }

    #[inline(always)]
    fn mul_lazy_acc(a: &Self, b: &Self, acc: &mut Self::Acc) {
        let mut au = [0; 8];
        let mut bu = [0; 8];
        for i in 0..8 {
            au[i] = a.coeffs[i].to_u64();
            bu[i] = b.coeffs[i].to_u64();
        }
        let mut raw = [0; 8];
        tau3_mul_lazy(&au, &bu, F::ALPHA_U64, &mut raw);
        for i in 0..8 {
            acc[i] += raw[i];
        }
    }

    #[inline(always)]
    fn add_acc(x: &Self, acc: &mut Self::Acc) {
        for i in 0..8 {
            acc[i] += x.coeffs[i].to_u64();
        }
    }

    #[inline(always)]
    fn scale_subfield_acc(x: &Self, scalar: F, acc: &mut Self::Acc) {
        let scalar = scalar.to_u64();
        for i in 0..8 {
            acc[i] += x.coeffs[i].to_u64() * scalar;
        }
    }

    #[inline(always)]
    fn reduce_acc(acc: &Self::Acc) -> Self {
        let mut coeffs = [F::ZERO; 8];
        for i in 0..8 {
            coeffs[i] = F::from_canonical_u64(acc[i] % F::MODULUS_U64);
        }
        Self { coeffs }
    }

    #[inline(always)]
    fn fold_step(lo: &Self, hi: &Self, r: &Self) -> Self {
        let q = F::MODULUS_U64;
        let mut diff = [0; 8];
        let mut ru = [0; 8];
        for i in 0..8 {
            diff[i] = hi.coeffs[i].to_u64() + q - lo.coeffs[i].to_u64();
            ru[i] = r.coeffs[i].to_u64();
        }
        let mut raw = [0; 8];
        tau3_mul_lazy(&ru, &diff, F::ALPHA_U64, &mut raw);
        let mut coeffs = [F::ZERO; 8];
        for i in 0..8 {
            coeffs[i] = F::from_canonical_u64((raw[i] + lo.coeffs[i].to_u64()) % q);
        }
        Self { coeffs }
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
pub(super) fn tau2_mul_karatsuba_set<SF: OddPrimeTowerSubfield>(
    x: &[SF; 4],
    y: &[SF; 4],
    out: &mut [SF; 4],
) {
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
pub(super) fn tau3_mul_karatsuba_set<SF: OddPrimeTowerSubfield>(
    x: &[SF; 8],
    y: &[SF; 8],
    out: &mut [SF; 8],
) {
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

// ---------------------------------------------------------------------------
// Delayed-reduction (lazy) multiplication path
// ---------------------------------------------------------------------------

#[inline(always)]
fn tau1_mul_lazy(a: &[u64; 2], b: &[u64; 2], alpha: u64, out: &mut [u64; 2]) {
    let z0 = a[0] * b[0];
    let z2 = a[1] * b[1];
    let z1 = (a[0] + a[1]) * (b[0] + b[1]) - z2 - z0;
    out[0] = z0 + alpha * z2;
    out[1] = z1;
}

/// out += z·X0 where z is a τ1 element: (z1·X0 + z0)·X0 = α·z1 + z0·X0.
#[inline(always)]
fn tau1_x0_add_lazy(out: &mut [u64; 2], z: &[u64; 2], alpha: u64) {
    out[0] += alpha * z[1];
    out[1] += z[0];
}

#[inline(always)]
pub(super) fn tau2_mul_lazy(x: &[u64; 4], y: &[u64; 4], alpha: u64, out: &mut [u64; 4]) {
    let b = [x[0], x[1]];
    let a = [x[2], x[3]];
    let d = [y[0], y[1]];
    let c = [y[2], y[3]];

    let mut z0 = [0u64; 2];
    let mut z2 = [0u64; 2];
    let mut z1 = [0u64; 2];
    tau1_mul_lazy(&b, &d, alpha, &mut z0);
    tau1_mul_lazy(&a, &c, alpha, &mut z2);
    let ab = [b[0] + a[0], b[1] + a[1]];
    let cd = [d[0] + c[0], d[1] + c[1]];
    tau1_mul_lazy(&ab, &cd, alpha, &mut z1);
    z1[0] -= z0[0] + z2[0];
    z1[1] -= z0[1] + z2[1];

    let mut lo = z0;
    tau1_x0_add_lazy(&mut lo, &z2, alpha);
    out[0] = lo[0];
    out[1] = lo[1];
    out[2] = z1[0];
    out[3] = z1[1];
}

/// out += z·X1 where z is a τ2 element: (z_hi·X1 + z_lo)·X1 = z_hi·X0 + z_lo·X1,
/// and w·X0 on τ1 coeffs [w0, w1] is [α·w1, w0].
#[inline(always)]
fn tau2_x1_add_lazy(out: &mut [u64; 4], z: &[u64; 4], alpha: u64) {
    out[0] += alpha * z[3];
    out[1] += z[2];
    out[2] += z[0];
    out[3] += z[1];
}

#[inline(always)]
pub(super) fn tau3_mul_lazy(x: &[u64; 8], y: &[u64; 8], alpha: u64, out: &mut [u64; 8]) {
    let b = [x[0], x[1], x[2], x[3]];
    let a = [x[4], x[5], x[6], x[7]];
    let d = [y[0], y[1], y[2], y[3]];
    let c = [y[4], y[5], y[6], y[7]];

    let mut z0 = [0u64; 4];
    let mut z2 = [0u64; 4];
    let mut z1 = [0u64; 4];
    tau2_mul_lazy(&b, &d, alpha, &mut z0);
    tau2_mul_lazy(&a, &c, alpha, &mut z2);
    let ab = [b[0] + a[0], b[1] + a[1], b[2] + a[2], b[3] + a[3]];
    let cd = [d[0] + c[0], d[1] + c[1], d[2] + c[2], d[3] + c[3]];
    tau2_mul_lazy(&ab, &cd, alpha, &mut z1);
    for i in 0..4 {
        z1[i] -= z0[i] + z2[i];
    }

    let mut lo = z0;
    tau2_x1_add_lazy(&mut lo, &z2, alpha);
    out[..4].copy_from_slice(&lo);
    out[4..].copy_from_slice(&z1);
}

/// out += z·X2 where z is a τ3 element: (z_hi·X2 + z_lo)·X2 = z_hi·X1 + z_lo·X2,
/// and w·X1 on τ2 coeffs [w0, w1, w2, w3] is [α·w3, w2, w0, w1].
#[inline(always)]
pub(super) fn tau3_x2_add_lazy(out: &mut [u64; 8], z: &[u64; 8], alpha: u64) {
    out[0] += alpha * z[7];
    out[1] += z[6];
    out[2] += z[4];
    out[3] += z[5];
    out[4] += z[0];
    out[5] += z[1];
    out[6] += z[2];
    out[7] += z[3];
}

/// Delayed-reduction τ3 multiply (degree-8 tower analogue of
/// [`tau4_mul_lazy_set`]); the same bound analysis applies with one fewer
/// doubling level, so intermediates stay well below 2^47.
#[inline(always)]
pub fn tau3_mul_lazy_set<SF: OddPrimeTowerSubfield>(x: &[SF; 8], y: &[SF; 8], out: &mut [SF; 8]) {
    let alpha = SF::ALPHA_U64;
    let mut xu = [0u64; 8];
    let mut yu = [0u64; 8];
    for i in 0..8 {
        xu[i] = x[i].to_u64();
        yu[i] = y[i].to_u64();
    }

    let mut zu = [0u64; 8];
    tau3_mul_lazy(&xu, &yu, alpha, &mut zu);

    let q = SF::MODULUS_U64;
    for i in 0..8 {
        out[i] = SF::from_canonical_u64(zu[i] % q);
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
pub(super) fn tau2_inv<SF: OddPrimeTowerSubfield>(x: &[SF; 4], out: &mut [SF; 4]) {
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
pub(super) fn tau3_inv<SF: OddPrimeTowerSubfield>(x: &[SF; 8], out: &mut [SF; 8]) {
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
pub(super) fn tau3_mul_x2_add<SF: OddPrimeTowerSubfield>(out: &mut [SF; 8], p: &[SF; 8]) {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{field::fermat::Fp257, field_unit_tests};
    use rand::{SeedableRng, rngs::StdRng};

    field_unit_tests!(
        mod tower_8_field_unit,
        F = OddPrimeTower8<Fp257>,
        n_bytes = 9
    );

    field_unit_tests!(
        mod falcon_tower_8_field_unit,
        F = FalconOddPrimeTower8,
        n_bytes = 14
    );

    #[test]
    fn lazy_matches_eager_random() {
        let mut rng = StdRng::seed_from_u64(43);
        for _ in 0..10_000 {
            check_lazy_matches_eager::<Fp12289>(&mut rng);
            check_lazy_matches_eager::<Fp257>(&mut rng);
        }
    }

    fn check_lazy_matches_eager<SF: OddPrimeTowerSubfield>(rng: &mut StdRng) {
        let a = OddPrimeTower8::<SF>::random(rng);
        let b = OddPrimeTower8::<SF>::random(rng);
        let mut lazy = [SF::ZERO; 8];
        let mut eager = [SF::ZERO; 8];
        tau3_mul_lazy_set(&a.coeffs, &b.coeffs, &mut lazy);
        tau3_mul_karatsuba_set(&a.coeffs, &b.coeffs, &mut eager);
        assert_eq!(lazy, eager);
    }

    #[test]
    fn accumulator_ops_match() {
        let mut rng = StdRng::seed_from_u64(45);
        super::super::assert_accumulator_ops::<Fp12289, FalconOddPrimeTower8>(&mut rng);

        let qm1 = FalconOddPrimeTower8::new([Fp12289(12288); 8]);
        assert_eq!(FalconOddPrimeTower8::fold_step(&qm1, &qm1, &qm1), qm1);
    }

    #[test]
    fn tau3_inverse_multiplies_to_identity_in_both_orders() {
        let mut rng = StdRng::seed_from_u64(0);
        let x = OddPrimeTower8::<Fp257>::random(&mut rng);
        assert!(!x.is_zero());
        let inv = x.invert();
        assert_eq!(x * inv, OddPrimeTower8::ONE);
        assert_eq!(inv * x, OddPrimeTower8::ONE);
    }

    #[test]
    fn lower_tower_inverses_multiply_to_identity() {
        let mut rng = StdRng::seed_from_u64(0);

        let x1 = [Fp257::random(&mut rng), Fp257::random(&mut rng)];
        let mut inv1 = [Fp257::ZERO; 2];
        tau1_inv(&x1, &mut inv1);
        let mut prod1 = [Fp257::ZERO; 2];
        tau1_mul_karatsuba_set(&x1, &inv1, &mut prod1);
        assert_eq!(prod1, [Fp257::ONE, Fp257::ZERO]);

        let x2 = std::array::from_fn(|_| Fp257::random(&mut rng));
        let mut inv2 = [Fp257::ZERO; 4];
        tau2_inv(&x2, &mut inv2);
        let mut prod2 = [Fp257::ZERO; 4];
        tau2_mul_karatsuba_set(&x2, &inv2, &mut prod2);
        assert_eq!(prod2, [Fp257::ONE, Fp257::ZERO, Fp257::ZERO, Fp257::ZERO]);
    }
}
