use super::extension_field::ExtensionField;
use super::field::Field;
use rand::Rng;
use std::{
    fmt::Debug,
    ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};

const EXTENSION_DEGREE: usize = 16;

// Degree 16 univariate extension field over GF(257), w/ irreducible modulus x^16 - 3
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct UnivariateExtension<SF: Field> {
    pub coeffs: [SF; EXTENSION_DEGREE],
}

impl<SF: Field> UnivariateExtension<SF> {
    pub fn new(coeffs: [SF; EXTENSION_DEGREE]) -> Self {
        Self { coeffs }
    }

    /// implemented here so we can use it in the Field and ExtensionField trait impls
    const fn lift_subfield(f: SF) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE];
        coeffs[0] = f;
        Self { coeffs }
    }

    /// Naive polynomial multiplication modulo x^16 - 3. With modulus x^16 = 3, the
    /// reduction is performed by substituting x^16 with 3 for the higher degree terms
    /// following the full product computation.
    fn mul_univariate(&self, rhs: &Self) -> Self {
        // full poly product up to deg 30
        let mut product = [SF::ZERO; 2 * EXTENSION_DEGREE - 1];
        for i in 0..EXTENSION_DEGREE {
            for j in 0..EXTENSION_DEGREE {
                product[i + j] += self.coeffs[i] * rhs.coeffs[j];
            }
        }

        // Reduce modulo x^16 - 3
        let mut result = [SF::ZERO; EXTENSION_DEGREE];
        for i in 0..EXTENSION_DEGREE {
            result[i] = product[i];
        }

        // Use substituion w/
        // x^i - 3 = 0
        // x^i = 3
        // x^(i-16) = 3 * x^(i-16), i >= 16
        let three = SF::ONE + SF::ONE + SF::ONE;
        for i in EXTENSION_DEGREE..product.len() {
            let reduced_degree = i - EXTENSION_DEGREE;
            if reduced_degree < EXTENSION_DEGREE {
                // substitute (i+16)'th term into the (i+16)'th term of the result
                // based the identity x^i = 3 * x^(i-16)
                result[reduced_degree] += three * product[i];
            }
        }

        Self { coeffs: result }
    }

    /// polynomial inversion using extended Euclidean algorithm
    ///         
    /// For univariate inversion, the extended euclidean algorithm is used to find the inverse of
    /// the irreduicble modulus x^16 - 3, gcd(self, x^16 - 3) = 1. Then we find polynomials a, b
    /// that satisfy a * self + b * (x^16 - 3) = 1. Where a is the inverse of self.
    fn inv_univariate(&self) -> Self {
        // The modulus polynomial x^16 - 3 has coefficients: [-3, 0, 0, ..., 0, 1]
        let mut modulus = [SF::ZERO; EXTENSION_DEGREE + 1];
        let three = SF::ONE + SF::ONE + SF::ONE;
        modulus[0] = -three;
        modulus[EXTENSION_DEGREE] = SF::ONE;

        let (gcd, inverse) = self.extended_gcd(&self.coeffs, &modulus);

        // The gcd should be 1 (a constant polynomial)
        assert!(gcd.len() == 1 && !gcd[0].is_zero(), "not invertible");

        // Normalize inverse by dividing by the gcd coefficient
        let inv_gcd = gcd[0].invert();
        let mut result = [SF::ZERO; EXTENSION_DEGREE];
        for i in 0..inverse.len().min(EXTENSION_DEGREE) {
            result[i] = inverse[i] * inv_gcd;
        }

        Self { coeffs: result }
    }

    /// Extended Euclidean algorithm for polynomials
    fn extended_gcd(&self, a: &[SF], b: &[SF]) -> (Vec<SF>, Vec<SF>) {
        let mut r_prev = a.to_vec();
        let mut r_curr = b.to_vec();
        let mut s_prev = vec![SF::ONE];
        let mut s_curr = vec![SF::ZERO];
        let mut t_prev = vec![SF::ZERO];
        let mut t_curr = vec![SF::ONE];

        while !self.is_zero_poly(&r_curr) {
            let (q, r_next) = self.poly_div(&r_prev, &r_curr);

            // Update s and t
            let s_next = self.poly_sub(&s_prev, &self.poly_mul(&q, &s_curr));
            let t_next = self.poly_sub(&t_prev, &self.poly_mul(&q, &t_curr));

            // Shift
            r_prev = r_curr;
            r_curr = r_next;
            s_prev = s_curr;
            s_curr = s_next;
            t_prev = t_curr;
            t_curr = t_next;
        }

        (r_prev, s_prev)
    }

    fn is_zero_poly(&self, poly: &[SF]) -> bool {
        poly.iter().all(|&c| c.is_zero())
    }

    /// Polynomial long division: returns (quotient, remainder)
    fn poly_div(&self, dividend: &[SF], divisor: &[SF]) -> (Vec<SF>, Vec<SF>) {
        let mut remainder = dividend.to_vec();
        let mut quotient = Vec::new();

        while remainder.len() >= divisor.len() && !self.is_zero_poly(&remainder) {
            let lead_coeff = remainder[remainder.len() - 1];
            let divisor_lead = divisor[divisor.len() - 1];
            let coeff = lead_coeff * divisor_lead.invert();

            quotient.push(coeff);

            // Subtract coeff * divisor * x^(deg_remainder - deg_divisor) from remainder
            let shift = remainder.len() - divisor.len();
            for i in 0..divisor.len() {
                if i + shift < remainder.len() {
                    remainder[i + shift] -= coeff * divisor[i];
                }
            }

            // Remove leading zeros
            while let Some(&last) = remainder.last() {
                if last.is_zero() {
                    remainder.pop();
                } else {
                    break;
                }
            }
        }

        quotient.reverse();
        (quotient, remainder)
    }

    /// Polynomial multiplication
    fn poly_mul(&self, a: &[SF], b: &[SF]) -> Vec<SF> {
        let mut result = vec![SF::ZERO; a.len() + b.len() - 1];
        for i in 0..a.len() {
            for j in 0..b.len() {
                result[i + j] += a[i] * b[j];
            }
        }
        result
    }

    /// Polynomial subtraction
    fn poly_sub(&self, a: &[SF], b: &[SF]) -> Vec<SF> {
        let max_len = a.len().max(b.len());
        let mut result = vec![SF::ZERO; max_len];

        for i in 0..a.len() {
            result[i] += a[i];
        }
        for i in 0..b.len() {
            result[i] -= b[i];
        }

        // Remove leading zeros
        while let Some(&last) = result.last() {
            if last.is_zero() && result.len() > 1 {
                result.pop();
            } else {
                break;
            }
        }

        result
    }
}

impl<SF: Field> Field for UnivariateExtension<SF> {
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
        self.inv_univariate()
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
}

impl<SF: Field> ExtensionField<SF> for UnivariateExtension<SF> {
    const LOG_DEGREE: usize = 4; // GF(257^16)

    fn lift(f: SF) -> Self {
        Self::lift_subfield(f)
    }

    fn basis_decompose(f: Self) -> impl Iterator<Item = SF> {
        f.coeffs.into_iter()
    }

    fn recombine_bases(bases: Vec<SF>) -> Self {
        Self {
            coeffs: bases.try_into().unwrap(),
        }
    }

    fn first_basis_element(&self) -> SF {
        self.coeffs[0]
    }

    // Build univariate extension field elm w/ negative powers
    // b_0 + b_1 * x^-1 + b_2 * x^-2 + ... + b_15 * x^-15
    //
    // in our univariate extension field, all operations are modulo x^16 - 3
    // which gives the identity x^16 = 3. Though, for different constant terms
    // in the binomial modulus, this can be adjusted so long as x^16 - c remains
    // irreducible.
    //
    // So for the negative powers,
    //
    // x^16 = 3
    // (x^16)^-1 = 3^-1
    // x^-16 = 3^-1
    //
    // x^-1 = x^(15 - 16) = x^15 * x^-16 = x^15 * 3^-1
    // x^2 = x^(14 - 16) = x^14 * x^-16 = x^14 * 3^-1
    // ...
    // x^15 = x^(1 - 16) = x^1 * x^-16 = x^1 * 3^-1
    //
    // Or more generally,
    // x^i = x^(-i mod 16) * 3^-1
    #[inline(always)]
    fn invert_univariate_extension_powers(
        x: Self,
        inverse_binomial_modulus_constant_term: SF,
    ) -> Self {
        let mut coeffs = x.coeffs.clone(); // TODO less memory. Maybe an &mut Self?
        coeffs[0] = x.coeffs[0]; // Y^0 term unaffected
        for i in 1..coeffs.len() {
            coeffs[16 - i] = inverse_binomial_modulus_constant_term * x.coeffs[i];
        }
        Self::new(coeffs)
    }
}

impl<SF: Field> Neg for UnivariateExtension<SF> {
    type Output = Self;
    fn neg(self) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE];
        for i in 0..EXTENSION_DEGREE {
            coeffs[i] = -self.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: Field> Add for UnivariateExtension<SF> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE];
        for i in 0..EXTENSION_DEGREE {
            coeffs[i] = self.coeffs[i] + rhs.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: Field> Sub for UnivariateExtension<SF> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        let mut coeffs = [SF::ZERO; EXTENSION_DEGREE];
        for i in 0..EXTENSION_DEGREE {
            coeffs[i] = self.coeffs[i] - rhs.coeffs[i];
        }
        Self { coeffs }
    }
}

impl<SF: Field> Mul for UnivariateExtension<SF> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.mul_univariate(&rhs)
    }
}

impl<SF: Field> AddAssign for UnivariateExtension<SF> {
    fn add_assign(&mut self, rhs: Self) {
        for i in 0..EXTENSION_DEGREE {
            self.coeffs[i] += rhs.coeffs[i];
        }
    }
}

impl<SF: Field> SubAssign for UnivariateExtension<SF> {
    fn sub_assign(&mut self, rhs: Self) {
        for i in 0..EXTENSION_DEGREE {
            self.coeffs[i] -= rhs.coeffs[i];
        }
    }
}

impl<SF: Field> MulAssign for UnivariateExtension<SF> {
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field_unit_tests;

    field_unit_tests!(
        mod univariate_extension_unit,
        F = crate::field::UnivariateExtension<crate::field::Fp257>,
        n_bytes = 32
    );
}
