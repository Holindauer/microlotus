use crate::field::{extension_field::ExtensionField, field::Field};
use rand::Rng;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use core::convert::TryInto;

const EXTENSION_DEGREE: usize = 16;

// GF(257^16)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FermatTower<SF: Field> {
    pub coeffs: [SF; EXTENSION_DEGREE],
}

impl<SF: Field> FermatTower<SF> {
    pub fn new(coeffs: [SF; EXTENSION_DEGREE]) -> Self {
        Self { coeffs }
    }

    pub fn all_ones() -> Self {
        Self { coeffs: [SF::ONE; EXTENSION_DEGREE] }
    }

    const fn lift_subfield(f: SF) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE];
        coeffs[0] = f;
        Self { coeffs }
    }

    #[inline]
    fn mul_tower(&self, rhs: &Self) -> Self {
        let mut out = [SF::ZERO; EXTENSION_DEGREE];
        multiply_16::<SF>(&mut out, &self.coeffs, &rhs.coeffs);
        Self { coeffs: out }
    }

    fn inv_tower(&self) -> Self {
        let mut out = [SF::ZERO; EXTENSION_DEGREE];
        invert_16::<SF>(&mut out, &self.coeffs);
        Self { coeffs: out }
    }
}

impl<SF: Field> Field for FermatTower<SF> {
    const ZERO: Self = Self::lift_subfield(SF::ZERO);
    const ONE: Self = Self::lift_subfield(SF::ONE);
    const N_BYTES: usize = SF::N_BYTES * EXTENSION_DEGREE;

    fn is_zero(&self) -> bool {
        *self == Self::ZERO
    }

    fn invert(&self) -> Self {
        assert!(!self.is_zero(), "Cannot compute inverse of zero");
        if self.coeffs[1..].iter().all(|&c| c.is_zero()) {
            return Self::lift_subfield(self.coeffs[0].invert());
        }
        self.inv_tower()
    }

    fn random(rng: &mut impl Rng) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE];
        for i in 0..EXTENSION_DEGREE {
            coeffs[i] = SF::random(rng);
        }
        Self { coeffs }
    }

    fn from_bytes(bytes: &[u8]) -> Self {
        assert_eq!(bytes.len(), Self::N_BYTES);

        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE];
        let bytes_per_coeff = SF::N_BYTES;
        for i in 0..EXTENSION_DEGREE {
            let start = i * bytes_per_coeff;
            let end = start + bytes_per_coeff;
            coeffs[i] = SF::from_bytes(&bytes[start..end]);
        }
        Self { coeffs }
    }

    fn to_bytes(&self) -> Vec<u8> {
        let mut all_bytes = Vec::with_capacity(Self::N_BYTES);
        for coeff in &self.coeffs {
            all_bytes.extend_from_slice(&coeff.to_bytes());
        }
        all_bytes
    }

    fn sqrt(&self) -> Option<Self> {
        if self.is_zero() { return Some(*self); }

        let mut out = [SF::ZERO; EXTENSION_DEGREE];
        sqrt_16::<SF>(&mut out, &self.coeffs)?;
        
        Some(Self { coeffs: out })
    }
}

impl<SF: Field> ExtensionField<SF> for FermatTower<SF> {
    const LOG_DEGREE: usize = 4;

    fn lift(f: SF) -> Self { 
        Self::lift_subfield(f) 
    }

    fn basis_decompose(f: Self) -> impl Iterator<Item = SF> {
        f.coeffs.into_iter()
    }

    fn recombine_bases(bases: Vec<SF>) -> Self {
        Self { coeffs: bases.try_into().unwrap() }
    }
}

impl<SF: Field> Neg for FermatTower<SF> {
    type Output = Self;
    fn neg(self) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE];
        for i in 0..EXTENSION_DEGREE { coeffs[i] = -self.coeffs[i]; }
        Self { coeffs }
    }
}

impl<SF: Field> Add for FermatTower<SF> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE];
        for i in 0..EXTENSION_DEGREE { coeffs[i] = self.coeffs[i] + rhs.coeffs[i]; }
        Self { coeffs }
    }
}

impl<SF: Field> Sub for FermatTower<SF> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE];
        for i in 0..EXTENSION_DEGREE { coeffs[i] = self.coeffs[i] - rhs.coeffs[i]; }
        Self { coeffs }
    }
}

impl<SF: Field> Mul for FermatTower<SF> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.mul_tower(&rhs)
    }
}

impl<SF: Field> AddAssign for FermatTower<SF> {
    fn add_assign(&mut self, rhs: Self) {
        for i in 0..EXTENSION_DEGREE { self.coeffs[i] += rhs.coeffs[i]; }
    }
}

impl<SF: Field> SubAssign for FermatTower<SF> {
    fn sub_assign(&mut self, rhs: Self) {
        for i in 0..EXTENSION_DEGREE { self.coeffs[i] -= rhs.coeffs[i]; }
    }
}

impl<SF: Field> MulAssign for FermatTower<SF> {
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
        // out_high = z1 + reduce_by_modulus_x2(2 * z2)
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

            // determine which polynomial modulus reduction to use depending on H
            let mut reduced = [SF::ZERO; $H];
            karatsuba_level!(
                @reduce_by_modulus_x2 $H, 
                reduced, 
                two_z2
            );

            // out_high = z1 + reduced
            for i in 0..$H { 
                out_high[i] = z1[i] + reduced[i]; 
            }
        }

        // Karatsuba inversion:
        //
        // t = reduce_by_modulus_x2(x1); 
        // s = x0 + 2 * t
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

            // t = reduce_by_modulus_x2(x1); 
            // s = x0 + 2 * t
            let mut t = [SF::ZERO; $H];
            karatsuba_level!(@reduce_by_modulus_x2 $H, t, x1);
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

    // Depending on the value of H, the calls to karatsuba_level!
    // within this macro will determine which of the following polynomial
    // reduction is used
    (@reduce_by_modulus_x2 $h:tt, $dst:ident, $src:ident) => {
        karatsuba_level!(@reduce_impl $h, $dst, $src);
    };

    // if H = 1, no reduction is necessary
    (@reduce_impl 1, $dst:ident, $src:ident) => {{
        $dst[0] = $src[0];
    }};

    // if H = 2, reduce the degree <= 2 polynomial by the polynomial modulus
    (@reduce_impl 2, $dst:ident, $src:ident) => {{
        $dst[0] = $src[1] + $src[1];
        $dst[1] = $src[0] + $dst[0];
    }};

    // if H = 4, consider the degree <= 4 polynomial, split the coeff vector 
    // in half, reduce the upper portion, and recombine the result as
    // (2 * a1) || (a0 + 2 * reduced(a1))
    (@reduce_impl 4, $dst:ident, $src:ident) => {{

        // a = a0 || a1
        let a0: &[SF; 2] = (&$src[0..2]).try_into().unwrap();
        let a1: &[SF; 2] = (&$src[2..4]).try_into().unwrap();

        // reduce degree <= 2 polynomial a1 by the polynomial modulus
        let mut tmp = [SF::ZERO; 2];
        karatsuba_level!(@reduce_impl 2, tmp, a1);

        // recombine 
        // low = 2 * a1
        // high = a0 + 2 * reduced(a1)
        for i in 0..2 { 
            $dst[i] = $src[2+i] + $src[2+i]; 
            $dst[2+i] = a0[i] + tmp[i] + tmp[i]; 
        }
    }};

    // if H = 8, consider the degree <= 8 polynomial, split the coeff vector 
    // in half, reduce the upper portion, and recombine the result as
    // (2 * a1) || (a0 + 2 * reduced(a1))
    (@reduce_impl 8, $dst:ident, $src:ident) => {{

        // a = a0 || a1
        let a1: &[SF; 4] = (&$src[4..8]).try_into().unwrap();
        let a0: &[SF; 4] = (&$src[0..4]).try_into().unwrap();

        // reduce degree <= 4 polynomial a1 by the polynomial modulus
        let mut tmp = [SF::ZERO; 4];
        karatsuba_level!(@reduce_impl 4, tmp, a1);

        // recombine 
        // low = 2 * a1
        // high = a0 + 2 * reduced(a1)
        for i in 0..4 { 
            $dst[i] = $src[4+i] + $src[4+i]; 
            $dst[4+i] = a0[i] + tmp[i] + tmp[i]; 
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


// base (N=1)
#[inline(always)]
fn sqrt_1<SF: Field>(out: &mut [SF; 1], a: &[SF; 1]) -> Option<()> {
    out[0] = a[0].sqrt()?;
    Some(())
}

// Macro for recursive application of generalized tonelli-shanks using algorithm 10 from
// https://eprint.iacr.org/2012/685.pdf
macro_rules! sqrt_level {
    (
        N = $N:literal, H = $H:literal,
        prev = { sqrt: $sqrt_prev:ident, multiply: $mul_prev:ident, invert: $inv_prev:ident },
        name = { sqrt: $sqrt_curr:ident }
    ) => {
        #[inline(always)]
        #[allow(non_snake_case)]
        fn $sqrt_curr<SF: Field>(out: &mut [SF; $N], a: &[SF; $N]) -> Option<()> {

            // get the two halves of the tower level
            let (a0s, a1s) = a.split_at($H);
            let a0: &[SF; $H] = a0s.try_into().unwrap();
            let a1: &[SF; $H] = a1s.try_into().unwrap();

            // If a1 == 0, sqrt a0 in subfield
            if a1.iter().all(|c| c.is_zero()) {
                let (lo_s, hi_s) = out.split_at_mut($H);

                let lo:  &mut [SF; $H] = lo_s.try_into().unwrap();
                let hi:  &mut [SF; $H] = hi_s.try_into().unwrap();

                $sqrt_prev::<SF>(lo, a0)?;
                for i in 0..$H { 
                    hi[i] = SF::ZERO; 
                }

                return Some(());
            }

            let two = SF::ONE + SF::ONE;
            let two_inv = two.invert();

            // Y = X - T  with  Y^2 = delta = T^2 + 2
            // T from the previous level embedded in one hot at index H/2
            let mut T = [SF::ZERO; $H];
            T[$H/2] = SF::ONE;
            let mut T_sq = [SF::ZERO; $H];
            $mul_prev::<SF>(&mut T_sq, &T, &T);

            let mut delta = T_sq; 
            delta[0] += two;

            // a = A + B*Y with A = a0 + a1*T, B = a1
            let mut a1T = [SF::ZERO; $H];
            $mul_prev::<SF>(&mut a1T, a1, &T);

            let mut A = [SF::ZERO; $H];
            for i in 0..$H { 
                A[i] = a0[i] + a1T[i]; 
            }

            let B: &[SF; $H] = a1;

            // S = sqrt(A^2 - B^2 * delta) in one hot at index H/2
            let mut A2 = [SF::ZERO; $H];
            $mul_prev::<SF>(&mut A2, &A, &A);

            let mut B2 = [SF::ZERO; $H];
            $mul_prev::<SF>(&mut B2, B, B);

            let mut B2Delta = [SF::ZERO; $H];
            $mul_prev::<SF>(&mut B2Delta, &B2, &delta);

            let mut under_S = [SF::ZERO; $H];
            for i in 0..$H { 
                under_S[i] = A2[i] - B2Delta[i]; 
            }

            let mut S = [SF::ZERO; $H];
            $sqrt_prev::<SF>(&mut S, &under_S)?;

            // t = (A + S)/2 on both branches if needed
            let mut A_plus_S = [SF::ZERO; $H];
            let mut t = [SF::ZERO; $H];
            for i in 0..$H { 
                A_plus_S[i] = A[i] + S[i]; 
                t[i] = A_plus_S[i] * two_inv; 
            }

            let mut u = [SF::ZERO; $H];
            if $sqrt_prev::<SF>(&mut u, &t).is_none() || u.iter().all(|c| c.is_zero()) {

                let mut A_minus_S = [SF::ZERO; $H];
                for i in 0..$H { 
                    A_minus_S[i] = A[i] - S[i]; 
                    t[i] = A_minus_S[i] * two_inv; 
                }

                // will succeed if a is a square
                $sqrt_prev::<SF>(&mut u, &t)?; 
                if u.iter().all(|c| c.is_zero()) { return None; }
            }

            // v = B / (2u)
            let mut u_inv = [SF::ZERO; $H];
            $inv_prev::<SF>(&mut u_inv, &u);

            let mut v = [SF::ZERO; $H];
            $mul_prev::<SF>(&mut v, B, &u_inv);
            for i in 0..$H { 
                v[i] = v[i] * two_inv;
            }

            // sqrt(a) = (u - v*T) + v X
            let mut vT = [SF::ZERO; $H];
            $mul_prev::<SF>(&mut vT, &v, &T);

            let (lo_s, hi_s) = out.split_at_mut($H);
            let lo:  &mut [SF; $H] = lo_s.try_into().unwrap();
            let hi:  &mut [SF; $H] = hi_s.try_into().unwrap();

            for i in 0..$H { 
                lo[i] = u[i] - vT[i]; 
                hi[i] = v[i]; 
            }
            Some(())
        }
    }
}

// Instantiate sqrt for N=2,4,8,16
sqrt_level!(
    N = 2,  H = 1,
    prev  = { sqrt: sqrt_1,  multiply: multiply_1,  invert: invert_1 },
    name  = { sqrt: sqrt_2 }
);
sqrt_level!(
    N = 4,  H = 2,
    prev  = { sqrt: sqrt_2,  multiply: multiply_2,  invert: invert_2 },
    name  = { sqrt: sqrt_4 }
);
sqrt_level!(
    N = 8,  H = 4,
    prev  = { sqrt: sqrt_4,  multiply: multiply_4,  invert: invert_4 },
    name  = { sqrt: sqrt_8 }
);
sqrt_level!(
    N = 16, H = 8,
    prev  = { sqrt: sqrt_8,  multiply: multiply_8,  invert: invert_8 },
    name  = { sqrt: sqrt_16 }
);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{field_unit_tests, field::FermatPrimeField};
    use rand::{rngs::StdRng, SeedableRng};

    field_unit_tests!(
        mod fermat_tower_unit,
        F = crate::field::FermatTower<FermatPrimeField>,
        raw = |x: &crate::field::FermatTower<FermatPrimeField>| x.coeffs[0].as_u16() as u64,
        n_bytes = 32
    );

    fn validate_sqrt(x: FermatTower<FermatPrimeField>){
        let sqrt = x.sqrt();
        assert!(sqrt.is_some());
        let sqrt = sqrt.unwrap();
        assert_eq!(sqrt * sqrt, x);
    }

    #[test]
    fn test_sqrt_zero() {
        validate_sqrt(FermatTower::<FermatPrimeField>::ZERO);
    }

    #[test]
    fn test_sqrt_one() {
        validate_sqrt(FermatTower::<FermatPrimeField>::ONE);
    }

    #[test]
    fn test_sqrt_property() {
        let mut rng = StdRng::seed_from_u64(0);
        let x = FermatTower::<FermatPrimeField>::random(&mut rng);
        let x_squared = x * x;
        validate_sqrt(x_squared);
    }
}
