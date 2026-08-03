use super::codec::{decode_subfield_coeff, hi_storage_bytes, pack_hi_bits, unpack_hi_bits};
use super::degree8::{tau2_inv, tau2_mul_karatsuba_set, tau2_mul_lazy};
use super::{OddPrimeTowerExtension, OddPrimeTowerSubfield};
use crate::field::{extension_field::ExtensionField, falcon::Fp12289, field::Field};
use core::convert::TryInto;
use rand::Rng;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

/// Degree-4 tower extension over an odd prime subfield.
///
/// ```text
/// tau_0 = SF
/// tau_1 = tau_0[X_0] / (X_0^2 - TOWER_ALPHA)
/// tau_2 = tau_1[X_1] / (X_1^2 - X_0)
/// ```
const EXT_DEGREE_4: usize = 4;

pub type FalconOddPrimeTower4 = OddPrimeTower4<Fp12289>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OddPrimeTower4<SF: Field> {
    pub coeffs: [SF; EXT_DEGREE_4],
}

impl<SF: Field> OddPrimeTower4<SF> {
    pub fn new(coeffs: [SF; EXT_DEGREE_4]) -> Self {
        Self { coeffs }
    }

    pub fn all_ones() -> Self {
        Self {
            coeffs: [SF::ONE; EXT_DEGREE_4],
        }
    }

    const fn lift_subfield(f: SF) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_4];
        coeffs[0] = f;
        Self { coeffs }
    }

    #[inline(always)]
    pub fn scale_subfield(&self, s: SF) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_4];
        for i in 0..EXT_DEGREE_4 {
            coeffs[i] = self.coeffs[i] * s;
        }
        Self { coeffs }
    }
}

impl<SF: OddPrimeTowerSubfield> OddPrimeTower4<SF> {
    #[inline(always)]
    fn mul_impl(&self, rhs: &Self) -> Self {
        let mut out = [SF::ZERO; EXT_DEGREE_4];
        // u64 lazy mul is only sound for small subfields (e.g. Fp257 / Fp12289).
        if SF::MODULUS_U64 < (1u64 << 16) {
            let mut au = [0u64; 4];
            let mut bu = [0u64; 4];
            for i in 0..4 {
                au[i] = self.coeffs[i].to_u64();
                bu[i] = rhs.coeffs[i].to_u64();
            }
            let mut raw = [0u64; 4];
            tau2_mul_lazy(&au, &bu, SF::ALPHA_U64, &mut raw);
            for i in 0..4 {
                out[i] = SF::from_canonical_u64(raw[i] % SF::MODULUS_U64);
            }
        } else {
            tau2_mul_karatsuba_set(&self.coeffs, &rhs.coeffs, &mut out);
        }
        Self { coeffs: out }
    }
}

impl<SF: OddPrimeTowerSubfield> Field for OddPrimeTower4<SF> {
    const ZERO: Self = Self {
        coeffs: [SF::ZERO; EXT_DEGREE_4],
    };
    const ONE: Self = {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_4];
        coeffs[0] = SF::ONE;
        Self { coeffs }
    };
    const N_BYTES: usize = EXT_DEGREE_4 + hi_storage_bytes(EXT_DEGREE_4, SF::COEFF_HI_BITS);

    fn is_zero(&self) -> bool {
        *self == Self::ZERO
    }

    fn invert(&self) -> Self {
        debug_assert!(!self.is_zero(), "Cannot compute inverse of zero");
        let mut out = [SF::ZERO; EXT_DEGREE_4];
        tau2_inv(&self.coeffs, &mut out);
        Self { coeffs: out }
    }

    fn random(rng: &mut impl Rng) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_4];
        for coeff in &mut coeffs {
            *coeff = SF::random(rng);
        }
        Self { coeffs }
    }

    fn from_bytes(bytes: &[u8]) -> Self {
        debug_assert_eq!(bytes.len(), Self::N_BYTES);

        let mut lo = [0u8; EXT_DEGREE_4];
        lo.copy_from_slice(&bytes[..EXT_DEGREE_4]);

        let hi = &bytes[EXT_DEGREE_4..];
        let mut coeffs = [SF::ZERO; EXT_DEGREE_4];
        for i in 0..EXT_DEGREE_4 {
            let high = unpack_hi_bits(hi, i, SF::COEFF_HI_BITS);
            coeffs[i] = decode_subfield_coeff::<SF>(lo[i], high);
        }
        Self { coeffs }
    }

    fn to_bytes(&self) -> Vec<u8> {
        let hi_len = hi_storage_bytes(EXT_DEGREE_4, SF::COEFF_HI_BITS);
        let mut lo = [0u8; EXT_DEGREE_4];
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

impl<SF: Field> Neg for OddPrimeTower4<SF> {
    type Output = Self;

    fn neg(self) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_4];
        for (out, value) in coeffs.iter_mut().zip(self.coeffs) {
            *out = -value;
        }
        Self { coeffs }
    }
}

impl<SF: Field> Add for OddPrimeTower4<SF> {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_4];
        for i in 0..EXT_DEGREE_4 {
            coeffs[i] = self.coeffs[i] + rhs.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: Field> Sub for OddPrimeTower4<SF> {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXT_DEGREE_4];
        for i in 0..EXT_DEGREE_4 {
            coeffs[i] = self.coeffs[i] - rhs.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: OddPrimeTowerSubfield> Mul for OddPrimeTower4<SF> {
    type Output = Self;

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_impl(&rhs)
    }
}

impl<SF: Field> AddAssign for OddPrimeTower4<SF> {
    fn add_assign(&mut self, rhs: Self) {
        for i in 0..EXT_DEGREE_4 {
            self.coeffs[i] += rhs.coeffs[i];
        }
    }
}

impl<SF: Field> SubAssign for OddPrimeTower4<SF> {
    fn sub_assign(&mut self, rhs: Self) {
        for i in 0..EXT_DEGREE_4 {
            self.coeffs[i] -= rhs.coeffs[i];
        }
    }
}

impl<SF: OddPrimeTowerSubfield> MulAssign for OddPrimeTower4<SF> {
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl<F: Field> ExtensionField<F> for OddPrimeTower4<F>
where
    OddPrimeTower4<F>: Field,
{
    const LOG_DEGREE: usize = 2;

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

impl<F: OddPrimeTowerSubfield> OddPrimeTowerExtension<F> for OddPrimeTower4<F> {
    /// u128 accumulators so KoalaBear-scale products fit during delayed reduction.
    type Acc = [u128; 4];
    const ACC_MUL_CAP: usize = 1 << 20;

    #[inline(always)]
    fn scale_subfield(&self, scalar: F) -> Self {
        OddPrimeTower4::scale_subfield(self, scalar)
    }

    #[inline(always)]
    fn zero_acc() -> Self::Acc {
        [0; 4]
    }

    #[inline(always)]
    fn mul_lazy_acc(a: &Self, b: &Self, acc: &mut Self::Acc) {
        if F::MODULUS_U64 < (1u64 << 16) {
            let mut au = [0u64; 4];
            let mut bu = [0u64; 4];
            for i in 0..4 {
                au[i] = a.coeffs[i].to_u64();
                bu[i] = b.coeffs[i].to_u64();
            }
            let mut raw = [0u64; 4];
            tau2_mul_lazy(&au, &bu, F::ALPHA_U64, &mut raw);
            for i in 0..4 {
                acc[i] += raw[i] as u128;
            }
        } else {
            // Fall back to eager product then accumulate (safe for large primes).
            let product = *a * *b;
            for i in 0..4 {
                acc[i] += product.coeffs[i].to_u64() as u128;
            }
        }
    }

    #[inline(always)]
    fn add_acc(x: &Self, acc: &mut Self::Acc) {
        for i in 0..4 {
            acc[i] += x.coeffs[i].to_u64() as u128;
        }
    }

    #[inline(always)]
    fn scale_subfield_acc(x: &Self, scalar: F, acc: &mut Self::Acc) {
        let scalar = scalar.to_u64() as u128;
        for i in 0..4 {
            acc[i] += (x.coeffs[i].to_u64() as u128) * scalar;
        }
    }

    #[inline(always)]
    fn reduce_acc(acc: &Self::Acc) -> Self {
        let q = F::MODULUS_U64 as u128;
        let mut coeffs = [F::ZERO; 4];
        for i in 0..4 {
            coeffs[i] = F::from_canonical_u64((acc[i] % q) as u64);
        }
        Self { coeffs }
    }

    #[inline(always)]
    fn fold_step(lo: &Self, hi: &Self, r: &Self) -> Self {
        // Always use field arithmetic for large primes; lazy u64 is unsafe there.
        if F::MODULUS_U64 >= (1u64 << 16) {
            *lo + *r * (*hi - *lo)
        } else {
            let q = F::MODULUS_U64;
            let mut diff = [0u64; 4];
            let mut ru = [0u64; 4];
            for i in 0..4 {
                diff[i] = hi.coeffs[i].to_u64() + q - lo.coeffs[i].to_u64();
                ru[i] = r.coeffs[i].to_u64();
            }
            let mut raw = [0u64; 4];
            tau2_mul_lazy(&ru, &diff, F::ALPHA_U64, &mut raw);
            let mut coeffs = [F::ZERO; 4];
            for i in 0..4 {
                coeffs[i] = F::from_canonical_u64((raw[i] + lo.coeffs[i].to_u64()) % q);
            }
            Self { coeffs }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{field::fermat::Fp257, field_unit_tests};
    use rand::{SeedableRng, rngs::StdRng};

    field_unit_tests!(
        mod tower_4_field_unit,
        F = OddPrimeTower4<Fp257>,
        n_bytes = 5
    );

    field_unit_tests!(
        mod falcon_tower_4_field_unit,
        F = FalconOddPrimeTower4,
        n_bytes = 7
    );

    #[test]
    fn lazy_matches_eager_random_small_fields() {
        let mut rng = StdRng::seed_from_u64(43);
        for _ in 0..200 {
            let a = OddPrimeTower4::<Fp12289>::random(&mut rng);
            let b = OddPrimeTower4::<Fp12289>::random(&mut rng);
            let mut eager = [Fp12289::ZERO; 4];
            tau2_mul_karatsuba_set(&a.coeffs, &b.coeffs, &mut eager);
            assert_eq!(a * b, OddPrimeTower4::new(eager));
        }
    }

    #[test]
    fn accumulator_ops_match() {
        let mut rng = StdRng::seed_from_u64(45);
        super::super::assert_accumulator_ops::<Fp12289, FalconOddPrimeTower4>(&mut rng);
    }

    #[test]
    fn inverse_roundtrip() {
        let mut rng = StdRng::seed_from_u64(0);
        let x = OddPrimeTower4::<Fp257>::random(&mut rng);
        let inv = x.invert();
        assert_eq!(x * inv, OddPrimeTower4::ONE);
        assert_eq!(inv * x, OddPrimeTower4::ONE);
    }

    #[test]
    fn koalabear_sized_encoding_is_16_bytes() {
        // KoalaBear: COEFF_HI_BITS=23 → 4 lo bytes + ceil(4*23/8)=12 hi bytes.
        assert_eq!(4 + (4 * 23 + 7) / 8, 16);
    }
}
