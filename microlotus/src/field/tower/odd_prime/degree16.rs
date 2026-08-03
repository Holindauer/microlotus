use super::codec::{decode_subfield_coeff, hi_storage_bytes, pack_hi_bits, unpack_hi_bits};
use super::degree8::{
    tau3_inv, tau3_mul_karatsuba_set, tau3_mul_lazy, tau3_mul_x2_add, tau3_x2_add_lazy,
};
use super::{OddPrimeTowerExtension, OddPrimeTowerSubfield};
use crate::field::{extension_field::ExtensionField, falcon::Fp12289, field::Field};
use core::convert::TryInto;
use rand::Rng;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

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

    /// Fast path multiplication by sub-field scalars,
    /// see trait declaration for more details.
    #[inline(always)]
    pub fn scale_subfield(&self, s: SF) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_16];
        for i in 0..EXT_DEGREE_16 {
            coeffs[i] = self.coeffs[i] * s;
        }
        Self { coeffs }
    }
}

impl<SF: OddPrimeTowerSubfield> OddPrimeTower16<SF> {
    #[inline(always)]
    fn mul_impl(&self, rhs: &Self) -> Self {
        let mut out = [SF::ZERO; EXT_DEGREE_16];
        // u64 lazy mul is only sound for small subfields (e.g. Fp257 / Fp12289).
        if SF::MODULUS_U64 < (1u64 << 16) {
            tau4_mul_lazy_set(&self.coeffs, &rhs.coeffs, &mut out);
        } else {
            tau4_mul_karatsuba_set(&self.coeffs, &rhs.coeffs, &mut out);
        }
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
            coeffs[i] = decode_subfield_coeff::<SF>(lo[i], high);
        }
        OddPrimeTower16 { coeffs }
    }

    fn to_bytes(&self) -> Vec<u8> {
        let hi_len = hi_storage_bytes(EXT_DEGREE_16, SF::COEFF_HI_BITS);
        let mut lo = [0u8; EXT_DEGREE_16];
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

impl<F: OddPrimeTowerSubfield> OddPrimeTowerExtension<F> for OddPrimeTower16<F> {
    type Acc = [u64; 16];
    const ACC_MUL_CAP: usize = 1 << 22;

    #[inline(always)]
    fn scale_subfield(&self, scalar: F) -> Self {
        OddPrimeTower16::scale_subfield(self, scalar)
    }

    #[inline(always)]
    fn zero_acc() -> Self::Acc {
        [0; 16]
    }

    #[inline(always)]
    fn mul_lazy_acc(a: &Self, b: &Self, acc: &mut Self::Acc) {
        let mut au = [0; 16];
        let mut bu = [0; 16];
        for i in 0..16 {
            au[i] = a.coeffs[i].to_u64();
            bu[i] = b.coeffs[i].to_u64();
        }
        let mut raw = [0; 16];
        tau4_mul_lazy(&au, &bu, F::ALPHA_U64, &mut raw);
        for i in 0..16 {
            acc[i] += raw[i];
        }
    }

    #[inline(always)]
    fn add_acc(x: &Self, acc: &mut Self::Acc) {
        for i in 0..16 {
            acc[i] += x.coeffs[i].to_u64();
        }
    }

    #[inline(always)]
    fn scale_subfield_acc(x: &Self, scalar: F, acc: &mut Self::Acc) {
        let scalar = scalar.to_u64();
        for i in 0..16 {
            acc[i] += x.coeffs[i].to_u64() * scalar;
        }
    }

    #[inline(always)]
    fn reduce_acc(acc: &Self::Acc) -> Self {
        let mut coeffs = [F::ZERO; 16];
        for i in 0..16 {
            coeffs[i] = F::from_canonical_u64(acc[i] % F::MODULUS_U64);
        }
        Self { coeffs }
    }

    #[inline(always)]
    fn fold_step(lo: &Self, hi: &Self, r: &Self) -> Self {
        let q = F::MODULUS_U64;
        let mut diff = [0; 16];
        let mut ru = [0; 16];
        for i in 0..16 {
            diff[i] = hi.coeffs[i].to_u64() + q - lo.coeffs[i].to_u64();
            ru[i] = r.coeffs[i].to_u64();
        }
        let mut raw = [0; 16];
        tau4_mul_lazy(&ru, &diff, F::ALPHA_U64, &mut raw);
        let mut coeffs = [F::ZERO; 16];
        for i in 0..16 {
            coeffs[i] = F::from_canonical_u64((raw[i] + lo.coeffs[i].to_u64()) % q);
        }
        Self { coeffs }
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
fn tau4_mul_lazy(x: &[u64; 16], y: &[u64; 16], alpha: u64, out: &mut [u64; 16]) {
    let b = <&[u64; 8]>::try_from(&x[..8]).unwrap();
    let a = <&[u64; 8]>::try_from(&x[8..]).unwrap();
    let d = <&[u64; 8]>::try_from(&y[..8]).unwrap();
    let c = <&[u64; 8]>::try_from(&y[8..]).unwrap();

    let mut z0 = [0; 8];
    let mut z2 = [0; 8];
    let mut z1 = [0; 8];
    tau3_mul_lazy(b, d, alpha, &mut z0);
    tau3_mul_lazy(a, c, alpha, &mut z2);
    let mut ab = [0; 8];
    let mut cd = [0; 8];
    for i in 0..8 {
        ab[i] = b[i] + a[i];
        cd[i] = d[i] + c[i];
    }
    tau3_mul_lazy(&ab, &cd, alpha, &mut z1);
    for i in 0..8 {
        z1[i] -= z0[i] + z2[i];
    }

    let mut lo = z0;
    tau3_x2_add_lazy(&mut lo, &z2, alpha);
    out[..8].copy_from_slice(&lo);
    out[8..].copy_from_slice(&z1);
}

/// Delayed-reduction τ4 multiply: run the whole Karatsuba tree in exact
/// non-negative `u64` arithmetic and reduce once per output coefficient.
///
/// Overflow/underflow analysis:
/// - Karatsuba operand sums double per descent level: leaf operands
///   < 2^4·q < 2^18, leaf products < 2^36.
/// - Ascending, each level combines <= 3 terms with one multiply by
///   `TOWER_ALPHA <= 11`, so per-level growth is < 12x; every intermediate
///   anywhere in the tree is bounded by 12^4·(2^4·q)^2 < 2^50 << 2^64.
/// - The Karatsuba middle term is computed as (a+b)(c+d) − ac − bd, whose
///   exact value is ad + bc: componentwise a polynomial with non-negative
///   coefficients in non-negative inputs, so unsigned subtraction never
///   underflows.
#[inline(always)]
pub fn tau4_mul_lazy_set<SF: OddPrimeTowerSubfield>(
    x: &[SF; 16],
    y: &[SF; 16],
    out: &mut [SF; 16],
) {
    let alpha = SF::ALPHA_U64;
    let mut xu = [0u64; 16];
    let mut yu = [0u64; 16];
    for i in 0..16 {
        xu[i] = x[i].to_u64();
        yu[i] = y[i].to_u64();
    }

    let mut raw = [0; 16];
    tau4_mul_lazy(&xu, &yu, alpha, &mut raw);

    // single reduction per output coefficient
    let q = SF::MODULUS_U64;
    for i in 0..16 {
        out[i] = SF::from_canonical_u64(raw[i] % q);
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
    use crate::{field::fermat::Fp257, field_unit_tests};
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

    #[test]
    fn lazy_matches_eager_random() {
        let mut rng = StdRng::seed_from_u64(42);
        for _ in 0..10_000 {
            check_lazy_matches_eager::<Fp12289>(&mut rng);
            check_lazy_matches_eager::<Fp257>(&mut rng);
        }
    }

    fn check_lazy_matches_eager<SF: OddPrimeTowerSubfield>(rng: &mut StdRng) {
        let a = OddPrimeTower16::<SF>::random(rng);
        let b = OddPrimeTower16::<SF>::random(rng);
        let mut lazy = [SF::ZERO; 16];
        let mut eager = [SF::ZERO; 16];
        tau4_mul_lazy_set(&a.coeffs, &b.coeffs, &mut lazy);
        tau4_mul_karatsuba_set(&a.coeffs, &b.coeffs, &mut eager);
        assert_eq!(lazy, eager);
    }

    #[test]
    fn lazy_multiplication_handles_edge_cases() {
        let mut rng = StdRng::seed_from_u64(44);
        let zero = FalconOddPrimeTower16::ZERO;
        let one = FalconOddPrimeTower16::ONE;
        let qm1 = FalconOddPrimeTower16::new([Fp12289(12288); 16]);
        let a = FalconOddPrimeTower16::random(&mut rng);

        for &(x, y) in &[
            (zero, a),
            (a, zero),
            (one, a),
            (a, one),
            (qm1, qm1),
            (qm1, a),
            (a, a),
        ] {
            let mut lazy = [Fp12289::ZERO; 16];
            let mut eager = [Fp12289::ZERO; 16];
            tau4_mul_lazy_set(&x.coeffs, &y.coeffs, &mut lazy);
            tau4_mul_karatsuba_set(&x.coeffs, &y.coeffs, &mut eager);
            assert_eq!(lazy, eager);
        }

        assert_eq!(a * a.invert(), one);
    }

    #[test]
    fn accumulator_ops_match() {
        let mut rng = StdRng::seed_from_u64(45);
        super::super::assert_accumulator_ops::<Fp12289, FalconOddPrimeTower16>(&mut rng);

        let qm1 = FalconOddPrimeTower16::new([Fp12289(12288); 16]);
        assert_eq!(FalconOddPrimeTower16::fold_step(&qm1, &qm1, &qm1), qm1);
    }

    #[test]
    fn inverse_multiplies_to_identity_in_both_orders() {
        let mut rng = StdRng::seed_from_u64(0);
        let x = OddPrimeTower16::<Fp257>::random(&mut rng);
        assert!(!x.is_zero());
        let inv = x.invert();
        assert_eq!(x * inv, OddPrimeTower16::ONE);
        assert_eq!(inv * x, OddPrimeTower16::ONE);
    }
}
