use super::OddPrimeTowerSubfield;

pub(super) const fn hi_storage_bytes(n_coeffs: usize, hi_bits: usize) -> usize {
    (n_coeffs * hi_bits + 7) / 8
}

#[inline(always)]
pub(super) fn unpack_hi_bits(hi: &[u8], idx: usize, hi_bits: usize) -> u64 {
    let bit_base = idx * hi_bits;
    let mut high = 0u64;
    for bit in 0..hi_bits {
        let pos = bit_base + bit;
        high |= (((hi[pos / 8] >> (pos % 8)) & 1) as u64) << bit;
    }
    high
}

#[inline(always)]
pub(super) fn pack_hi_bits(hi: &mut [u8], idx: usize, hi_bits: usize, high: u64) {
    let bit_base = idx * hi_bits;
    for bit in 0..hi_bits {
        if (high >> bit) & 1 == 1 {
            let pos = bit_base + bit;
            hi[pos / 8] |= 1 << (pos % 8);
        }
    }
}

/// Decode one packed subfield coefficient from tower serialization bytes.
///
/// Canonical encodings from `to_bytes` satisfy `value < SF::MODULUS_U64`.
/// Arbitrary byte patterns (e.g. Fiat–Shamir / ChaCha fills) may exceed the
/// modulus; those are reduced, matching legacy `SF::from_bytes` behavior on
/// the low `(8 + COEFF_HI_BITS)` bits.
#[inline(always)]
pub(super) fn decode_subfield_coeff<SF: OddPrimeTowerSubfield>(lo: u8, high: u64) -> SF {
    let value = lo as u64 | (high << 8);
    let width = 8 + SF::COEFF_HI_BITS;
    let value = if width >= 64 {
        value
    } else {
        value & ((1u64 << width) - 1)
    };
    if value < SF::MODULUS_U64 {
        SF::from_canonical_u64(value)
    } else {
        SF::from_canonical_u64(value % SF::MODULUS_U64)
    }
}
