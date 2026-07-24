use crate::field::{falcon::Fp12289, fermat::Fp257, field::Field};

/// Subfield parameters and behavior within odd-prime tower extensions.
/// This is not the tower itself, just a way to specify certain optimized
/// ways of operating mixed full-tower x subfield operations. In particular,
/// techniques such as deffered carries within a unsigned int representation.
pub trait OddPrimeTowerSubfield: Field {
    const TOWER_ALPHA: Self;
    const COEFF_HI_BITS: usize;
    const MODULUS_U64: u64;
    const ALPHA_U64: u64;

    fn to_u64(self) -> u64;
    fn from_canonical_u64(x: u64) -> Self;
}

impl OddPrimeTowerSubfield for Fp257 {
    const TOWER_ALPHA: Self = Fp257(3);
    const COEFF_HI_BITS: usize = 1;
    const MODULUS_U64: u64 = 257;
    const ALPHA_U64: u64 = 3;

    #[inline(always)]
    fn to_u64(self) -> u64 {
        self.0 as u64
    }

    #[inline(always)]
    fn from_canonical_u64(x: u64) -> Self {
        debug_assert!(x < Self::MODULUS_U64);
        Fp257(x as u16)
    }
}

impl OddPrimeTowerSubfield for Fp12289 {
    const TOWER_ALPHA: Self = Fp12289(11);
    const COEFF_HI_BITS: usize = 6;
    const MODULUS_U64: u64 = 12289;
    const ALPHA_U64: u64 = 11;

    #[inline(always)]
    fn to_u64(self) -> u64 {
        self.0 as u64
    }

    #[inline(always)]
    fn from_canonical_u64(x: u64) -> Self {
        debug_assert!(x < Self::MODULUS_U64);
        Fp12289(x as u16)
    }
}
