pub(super) const fn hi_storage_bytes(n_coeffs: usize, hi_bits: usize) -> usize {
    (n_coeffs * hi_bits + 7) / 8
}

#[inline(always)]
pub(super) fn unpack_hi_bits(hi: &[u8], idx: usize, hi_bits: usize) -> u16 {
    let bit_base = idx * hi_bits;
    let mut high = 0u16;
    for bit in 0..hi_bits {
        let pos = bit_base + bit;
        high |= (((hi[pos / 8] >> (pos % 8)) & 1) as u16) << bit;
    }
    high
}

#[inline(always)]
pub(super) fn pack_hi_bits(hi: &mut [u8], idx: usize, hi_bits: usize, high: u16) {
    let bit_base = idx * hi_bits;
    for bit in 0..hi_bits {
        if (high >> bit) & 1 == 1 {
            let pos = bit_base + bit;
            hi[pos / 8] |= 1 << (pos % 8);
        }
    }
}
