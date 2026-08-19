use crate::{
    core::utils::Error, falcon::config::FalconProofParameterConfig,
    field::tower::odd_prime::OddPrimeTowerSubfield,
};

/// Center a canonical field element to a signed integer in `(-q/2, q/2]`.
pub fn center_coeff_i64<F: OddPrimeTowerSubfield>(value: F) -> i64 {
    let q = F::MODULUS_U64 as i64;
    let half = q / 2;
    let mut v = value.to_u64() as i64;
    if v > half {
        v -= q;
    }
    v
}

/// Unsigned magnitude of a centered coefficient.
pub fn centered_unsigned_magnitude<F: OddPrimeTowerSubfield>(value: F) -> u64 {
    center_coeff_i64(value).unsigned_abs()
}

/// Row label `ι(j)`: full-field residue domain with `ι(j) = j`.
pub fn lookup_row_label<F: OddPrimeTowerSubfield>(modulus: usize, row: usize) -> Result<F, Error> {
    if row >= modulus {
        return Err(format!("lookup row {row} out of range for modulus {modulus}").into());
    }
    Ok(F::from_canonical_u64(row as u64))
}

/// Map a witness coefficient to its lookup-table row (`row == residue`).
pub fn residue_to_lookup_row<F: OddPrimeTowerSubfield>(
    modulus: usize,
    value: F,
) -> Result<usize, Error> {
    let row = value.to_u64() as usize;
    if row >= modulus {
        Err(format!("residue {row} exceeds modulus {modulus}").into())
    } else {
        Ok(row)
    }
}

fn limb_decompose(x: u128, radix: usize, k_decomp: usize) -> Vec<u128> {
    let radix = radix as u128;
    let mut limbs = vec![0u128; k_decomp];
    let mut value = x;
    for limb in &mut limbs {
        *limb = value % radix;
        value /= radix;
    }
    debug_assert_eq!(value, 0, "limb_decompose: value exceeds k_decomp capacity");
    limbs
}

/// Squared unsigned magnitude for one lookup row label.
pub fn squared_magnitude_for_row<F: OddPrimeTowerSubfield>(
    config: &impl FalconProofParameterConfig<F>,
    row: usize,
) -> Result<u128, Error> {
    let label = config.lookup_row_label(row)?;
    let mag = centered_unsigned_magnitude(label);
    Ok((mag as u128) * (mag as u128))
}

/// Compute one squared-norm lookup-table row without allocating the full table.
pub fn squared_norm_table_row<F: OddPrimeTowerSubfield>(
    config: &impl FalconProofParameterConfig<F>,
    row: usize,
) -> Result<Vec<F>, Error> {
    let squared = squared_magnitude_for_row(config, row)?;
    let limbs = limb_decompose(squared, config.radix(), config.num_limbs());
    Ok(limbs
        .into_iter()
        .map(|limb| F::from_canonical_u64(limb as u64))
        .collect())
}

/// Convert a witness coefficient into a radix-B squared-norm limb decomposition.
pub fn squared_norm_decomp<F: OddPrimeTowerSubfield>(
    coeff: F,
    config: &impl FalconProofParameterConfig<F>,
) -> Result<Vec<F>, Error> {
    let row = config.residue_to_lookup_row(coeff)?;
    squared_norm_table_row(config, row)
}

/// Field-generic representation of Falcon's public squared-norm tables.
///
/// Returns `k_decomp` row-major tables, each of length `lookup_table_rows`.
pub fn build_decomp_squared_norm_lookup_tables<F: OddPrimeTowerSubfield>(
    config: &impl FalconProofParameterConfig<F>,
) -> Result<Vec<Vec<F>>, Error> {
    let rows = config.lookup_table_rows();
    let row_bytes = rows
        .checked_mul(core::mem::size_of::<F>())
        .ok_or("lookup table row allocation overflow")?;
    let table_bytes = row_bytes
        .checked_mul(config.num_limbs())
        .ok_or("lookup table allocation overflow")?;

    let mut tables = vec![Vec::new(); config.num_limbs()];
    for table in &mut tables {
        table
            .try_reserve_exact(rows)
            .map_err(|_| format!("failed to allocate {table_bytes} bytes for lookup table limb"))?;
    }

    for row in 0..rows {
        let limbs = squared_norm_table_row(config, row)?;
        for (table, limb) in tables.iter_mut().zip(limbs) {
            table.push(limb);
        }
    }

    Ok(tables)
}

/// Build squared-norm limb-read arrays for `s0 || s1` without multiplicities.
pub fn build_limb_reads<F: OddPrimeTowerSubfield>(
    s0: &[F],
    s1: &[F],
    config: &impl FalconProofParameterConfig<F>,
    lookup_tables: &[Vec<F>],
) -> Result<Vec<Vec<F>>, Error> {
    let n = config.ring_degree();
    let lookup_table_rows = config.lookup_table_rows();
    let n_sig = s0.len() / n;
    if s1.len() / n != n_sig {
        return Err("build_limb_reads: s0/s1 signature count mismatch".into());
    }
    if lookup_tables.is_empty() {
        return Err("build_limb_reads: empty lookup tables".into());
    }
    let witness_len = 2 * s0.len();
    let k_decomp = lookup_tables.len();
    let mut reads = vec![Vec::with_capacity(witness_len); k_decomp];

    for sigma in 0..n_sig {
        let lo = sigma * n;
        let hi = lo + n;
        for &c in &s0[lo..hi] {
            let row = config.residue_to_lookup_row(c)?;
            if row >= lookup_table_rows {
                return Err(format!(
                    "build_limb_reads: row {row} >= lookup_table_rows ({lookup_table_rows})"
                )
                .into());
            }
            for (table, read) in lookup_tables.iter().zip(reads.iter_mut()) {
                read.push(table[row]);
            }
        }
        for &c in &s1[lo..hi] {
            let row = config.residue_to_lookup_row(c)?;
            if row >= lookup_table_rows {
                return Err(format!(
                    "build_limb_reads: row {row} >= lookup_table_rows ({lookup_table_rows})"
                )
                .into());
            }
            for (table, read) in lookup_tables.iter().zip(reads.iter_mut()) {
                read.push(table[row]);
            }
        }
    }
    Ok(reads)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::falcon::{
        config::{FalconProofConfig, FalconProofParameterConfig},
        constants::{BETA_SQUARED, BETA_SQUARED_DIGITS, FALCON_Q, NUM_LIMBS, RADIX},
    };
    use crate::field::falcon::Fp12289;

    #[test]
    fn test_config_radix_is_nine() {
        assert_eq!(RADIX, 9);
        assert_eq!(NUM_LIMBS, 8);
        let config = FalconProofConfig::<Fp12289>::init_config(512, 32);
        assert_eq!(config.radix, RADIX);
        assert_eq!(config.num_limbs, NUM_LIMBS);
    }

    #[test]
    fn test_beta_squared_little_endian_base9_digits() {
        assert_eq!(RADIX, 9);
        assert_eq!(NUM_LIMBS, 8);
        let mut value = BETA_SQUARED as u128;
        let mut digits = [0u64; NUM_LIMBS];
        for digit in &mut digits {
            *digit = (value % RADIX as u128) as u64;
            value /= RADIX as u128;
        }
        assert_eq!(value, 0);
        assert_eq!(digits, BETA_SQUARED_DIGITS);
        assert_eq!(digits, [2, 7, 7, 3, 3, 0, 1, 7]);
    }

    #[test]
    fn test_square_digits_reconstruct_centered_square() {
        assert_eq!(RADIX, 9);
        assert_eq!(NUM_LIMBS, 8);
        assert!(6144u128 * 6144 < (RADIX as u128).pow(NUM_LIMBS as u32));

        let config = FalconProofConfig::<Fp12289>::init_config(512, 32);
        assert_eq!(config.radix, RADIX);
        assert_eq!(config.num_limbs, NUM_LIMBS);

        for raw in 0..FALCON_Q {
            let coeff = Fp12289(raw);
            let digits = squared_norm_decomp(coeff, &config).unwrap();
            assert_eq!(digits.len(), NUM_LIMBS);
            let mut reconstructed = 0u128;
            let mut pow = 1u128;
            for digit in &digits {
                reconstructed += digit.to_u64() as u128 * pow;
                pow *= RADIX as u128;
            }
            let centered = center_coeff_i64(coeff);
            let centered_sq = (centered as i128).pow(2) as u128;
            assert_eq!(reconstructed, centered_sq);
        }
    }

    #[test]
    fn test_squared_norm_table_read_inverse() {
        let config = FalconProofConfig::<Fp12289>::init_config(512, 32);
        assert_eq!(RADIX, 9);
        assert_eq!(NUM_LIMBS, 8);
        assert_eq!(config.radix, RADIX);
        assert_eq!(config.num_limbs, NUM_LIMBS);
        let tables = build_decomp_squared_norm_lookup_tables(&config).unwrap();
        assert_eq!(tables.len(), NUM_LIMBS);

        for i in 0..FALCON_Q {
            let coeff = Fp12289(i as u16);
            let row = i as usize;
            let limb_vals: Vec<u16> = tables.iter().map(|t| t[row].0).collect();

            let recovered_coeff =
                recover_coeff_from_squared_norm_table_limbs(&limb_vals, i as u16, config.num_limbs);
            assert_eq!(recovered_coeff, coeff);

            let limbs = squared_norm_decomp(coeff, &config).unwrap();
            let expected: Vec<_> = tables.iter().map(|t| t[row]).collect();
            assert_eq!(limbs, expected);
        }
    }

    fn recover_coeff_from_squared_norm_table_limbs(
        limbs: &[u16],
        raw_coeff: u16,
        k_decomp: usize,
    ) -> Fp12289 {
        let radix = RADIX as u128;
        let mut squared = 0u128;
        let mut radix_power = 1u128;
        for i in 0..k_decomp {
            squared += limbs[i] as u128 * radix_power;
            radix_power *= radix;
        }
        let unsigned_magnitude = (squared as f64).sqrt() as u128;
        if raw_coeff <= FALCON_Q / 2 {
            Fp12289(unsigned_magnitude as u16)
        } else {
            Fp12289(FALCON_Q - unsigned_magnitude as u16)
        }
    }
}
