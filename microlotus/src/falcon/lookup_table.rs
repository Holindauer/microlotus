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

/// Number of materialised lookup rows for centered coeffs in `(-β, β)`.
///
/// Rows index centered values `-(β-1), …, β-1` via
/// `row = center + (β - 1)`, so the table length is `2*(β - 1) + 1`.
pub fn centered_window_table_rows(max_coeff_abs: u64) -> usize {
    (2 * max_coeff_abs + 1) as usize
}

/// Centered integer stored at lookup row `row` (`row - max_coeff_abs`).
pub fn centered_value_for_row(max_coeff_abs: u64, row: usize) -> Result<i64, Error> {
    let rows = centered_window_table_rows(max_coeff_abs);
    if row >= rows {
        return Err(format!(
            "lookup row {row} out of range for centered window of size {rows}"
        )
        .into());
    }
    Ok(row as i64 - max_coeff_abs as i64)
}

/// Row label `ι(j)`: the field element equal to the centered value at row `j`.
///
/// LogUp matches raw witness coefficients against these labels. The MLE domain
/// may be larger (`2^lookup_table_log`); padded tail rows are virtual zeros.
pub fn lookup_row_label<F: OddPrimeTowerSubfield>(
    max_coeff_abs: u64,
    row: usize,
) -> Result<F, Error> {
    let centered = centered_value_for_row(max_coeff_abs, row)?;
    if centered >= 0 {
        Ok(F::from_canonical_u64(centered as u64))
    } else {
        Ok(-F::from_canonical_u64((-centered) as u64))
    }
}

/// Map a witness coefficient to its centered-window lookup row.
///
/// `row = center(c) + max_coeff_abs`, requiring `|center(c)| ≤ max_coeff_abs`.
pub fn coefficient_to_lookup_row<F: OddPrimeTowerSubfield>(
    max_coeff_abs: u64,
    value: F,
) -> Result<usize, Error> {
    let centered = center_coeff_i64(value);
    let bound = max_coeff_abs as i64;
    if centered < -bound || centered > bound {
        return Err(format!(
            "centered coefficient {centered} outside lookup window ±{max_coeff_abs}"
        )
        .into());
    }
    Ok((centered + bound) as usize)
}

/// Backward-compatible name for [`coefficient_to_lookup_row`].
pub fn residue_to_lookup_row<F: OddPrimeTowerSubfield>(
    max_coeff_abs: u64,
    value: F,
) -> Result<usize, Error> {
    coefficient_to_lookup_row(max_coeff_abs, value)
}

fn checked_radix_power(radix: usize, limb_index: usize) -> Result<u128, Error> {
    if radix < 2 {
        return Err(format!("radix must be >= 2, got {radix}").into());
    }
    let radix = radix as u128;
    let mut power = 1u128;
    for _ in 0..limb_index {
        power = power
            .checked_mul(radix)
            .ok_or_else(|| format!("radix^{limb_index} overflow"))?;
    }
    Ok(power)
}

fn validate_limb_index(limb_index: usize, num_limbs: usize) -> Result<(), Error> {
    if limb_index >= num_limbs {
        Err(format!("limb_index {limb_index} >= num_limbs {num_limbs}").into())
    } else {
        Ok(())
    }
}

fn validate_signature_slices<F: OddPrimeTowerSubfield>(
    s0: &[F],
    s1: &[F],
    n: usize,
) -> Result<usize, Error> {
    if n == 0 {
        return Err("ring_degree must be non-zero".into());
    }
    if s0.len() != s1.len() {
        return Err(format!(
            "s0/s1 length mismatch: {} vs {}",
            s0.len(),
            s1.len()
        )
        .into());
    }
    if s0.len() % n != 0 {
        return Err(format!(
            "s0 length {} is not divisible by ring_degree {n}",
            s0.len()
        )
        .into());
    }
    if s1.len() % n != 0 {
        return Err(format!(
            "s1 length {} is not divisible by ring_degree {n}",
            s1.len()
        )
        .into());
    }
    Ok(s0.len() / n)
}

/// Squared centered value for lookup row `row`: `(row - max_coeff_abs)²`.
pub fn squared_magnitude_for_row(max_coeff_abs: u64, row: usize) -> Result<u128, Error> {
    let centered = centered_value_for_row(max_coeff_abs, row)?;
    let mag = centered.unsigned_abs() as u128;
    Ok(mag * mag)
}

/// Digits of the row's centered square in radix-B (little-endian).
pub fn squared_norm_table_row<F: OddPrimeTowerSubfield>(
    config: &impl FalconProofParameterConfig<F>,
    row: usize,
) -> Result<Vec<F>, Error> {
    let rows = config.lookup_table_rows();
    if row >= rows {
        return Err(format!("lookup row {row} out of range for lookup_table_rows {rows}").into());
    }
    let radix = config.radix();
    if radix < 2 {
        return Err(format!("radix must be >= 2, got {radix}").into());
    }
    let k = config.num_limbs();
    let mut squared = squared_magnitude_for_row(config.max_coeff_abs(), row)?;
    let radix = radix as u128;
    let mut limbs = Vec::with_capacity(k);
    for _ in 0..k {
        limbs.push(F::from_canonical_u64((squared % radix) as u64));
        squared /= radix;
    }
    if squared != 0 {
        return Err(format!(
            "row {row}: squared magnitude exceeds {k}-limb radix-{radix} capacity"
        )
        .into());
    }
    Ok(limbs)
}

/// Convert a witness coefficient into a radix-B squared-norm limb decomposition.
pub fn squared_norm_decomp<F: OddPrimeTowerSubfield>(
    coeff: F,
    config: &impl FalconProofParameterConfig<F>,
) -> Result<Vec<F>, Error> {
    let row = config.coefficient_to_lookup_row(coeff)?;
    squared_norm_table_row(config, row)
}

/// Build a single squared-norm lookup-table limb of length `lookup_table_rows`.
pub fn build_squared_norm_lookup_limb<F: OddPrimeTowerSubfield>(
    config: &impl FalconProofParameterConfig<F>,
    limb_index: usize,
) -> Result<Vec<F>, Error> {
    validate_limb_index(limb_index, config.num_limbs())?;
    let rows = config.lookup_table_rows();
    let max_abs = config.max_coeff_abs();
    let radix = config.radix();
    let radix_power = checked_radix_power(radix, limb_index)?;
    let radix = radix as u128;

    let mut table = Vec::new();
    table
        .try_reserve_exact(rows)
        .map_err(|_| format!("failed to allocate {rows} field elements for lookup limb {limb_index}"))?;

    for row in 0..rows {
        let squared = squared_magnitude_for_row(max_abs, row)?;
        let digit = (squared / radix_power) % radix;
        table.push(F::from_canonical_u64(digit as u64));
    }
    Ok(table)
}

/// Memory-heavy convenience wrapper: materializes every lookup limb at once.
pub fn build_decomp_squared_norm_lookup_tables<F: OddPrimeTowerSubfield>(
    config: &impl FalconProofParameterConfig<F>,
) -> Result<Vec<Vec<F>>, Error> {
    let k = config.num_limbs();
    let mut tables = Vec::with_capacity(k);
    for limb_index in 0..k {
        tables.push(build_squared_norm_lookup_limb(config, limb_index)?);
    }
    Ok(tables)
}

/// Build one squared-norm limb-read column for `s0 || s1` (per-signature, s0 then s1).
pub fn build_limb_read<F: OddPrimeTowerSubfield>(
    s0: &[F],
    s1: &[F],
    config: &impl FalconProofParameterConfig<F>,
    limb_index: usize,
) -> Result<Vec<F>, Error> {
    let n = config.ring_degree();
    validate_signature_slices(s0, s1, n)?;
    validate_limb_index(limb_index, config.num_limbs())?;

    let max_abs = config.max_coeff_abs();
    let lookup_table_rows = config.lookup_table_rows();
    let radix = config.radix();
    let radix_power = checked_radix_power(radix, limb_index)?;
    let radix = radix as u128;

    let witness_len = s0
        .len()
        .checked_mul(2)
        .ok_or("build_limb_read: 2 * s0.len() overflow")?;
    let mut reads = Vec::new();
    reads
        .try_reserve_exact(witness_len)
        .map_err(|_| format!("failed to allocate {witness_len} field elements for limb read"))?;

    for (s0_sig, s1_sig) in s0.chunks_exact(n).zip(s1.chunks_exact(n)) {
        for &coeff in s0_sig.iter().chain(s1_sig.iter()) {
            let row = config.coefficient_to_lookup_row(coeff)?;
            if row >= lookup_table_rows {
                return Err(format!(
                    "build_limb_read: row {row} >= lookup_table_rows ({lookup_table_rows})"
                )
                .into());
            }
            let squared = squared_magnitude_for_row(max_abs, row)?;
            let digit = (squared / radix_power) % radix;
            reads.push(F::from_canonical_u64(digit as u64));
        }
    }
    debug_assert_eq!(reads.len(), witness_len);
    Ok(reads)
}

/// Memory-heavy convenience wrapper: materializes every limb-read column at once.
pub fn build_limb_reads<F: OddPrimeTowerSubfield>(
    s0: &[F],
    s1: &[F],
    config: &impl FalconProofParameterConfig<F>,
    _lookup_tables: &[Vec<F>],
) -> Result<Vec<Vec<F>>, Error> {
    let k = config.num_limbs();
    let mut reads = Vec::with_capacity(k);
    for limb_index in 0..k {
        reads.push(build_limb_read(s0, s1, config, limb_index)?);
    }
    Ok(reads)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::falcon::{
        config::{FalconProofConfig, FalconProofParameterConfig},
        constants::{BETA, RADIX},
    };
    use crate::field::falcon::Fp12289;
    use std::time::Instant;

    fn limb_of_centered_square(
        max_abs: u64,
        row: usize,
        limb_index: usize,
        radix: usize,
    ) -> u64 {
        let centered = row as i64 - max_abs as i64;
        let squared = (centered.unsigned_abs() as u128) * (centered.unsigned_abs() as u128);
        let radix = radix as u128;
        let mut power = 1u128;
        for _ in 0..limb_index {
            power *= radix;
        }
        ((squared / power) % radix) as u64
    }

    #[test]
    fn table_limbs_match_centered_square_digits() {
        let config = FalconProofConfig::<Fp12289>::init_config(512, 4);
        assert_eq!(
            config.lookup_table_rows,
            centered_window_table_rows(config.max_coeff_abs)
        );
        let tables = build_decomp_squared_norm_lookup_tables(&config).unwrap();
        assert_eq!(tables.len(), config.num_limbs);

        for row in 0..config.lookup_table_rows {
            for (k, table) in tables.iter().enumerate() {
                assert_eq!(
                    table[row].to_u64(),
                    limb_of_centered_square(config.max_coeff_abs, row, k, config.radix),
                    "mismatch at row={row} limb={k}"
                );
            }
        }
    }

    #[test]
    fn labels_match_raw_field_coefficients() {
        let config = FalconProofConfig::<Fp12289>::init_config(512, 4);
        let max_abs = config.max_coeff_abs;
        for centered in -(max_abs as i64)..=(max_abs as i64) {
            let coeff = if centered >= 0 {
                Fp12289::from_canonical_u64(centered as u64)
            } else {
                -Fp12289::from_canonical_u64((-centered) as u64)
            };
            let row = coefficient_to_lookup_row(max_abs, coeff).unwrap();
            let label = lookup_row_label::<Fp12289>(max_abs, row).unwrap();
            assert_eq!(label, coeff);
            assert_eq!(row, (centered + max_abs as i64) as usize);
        }
    }

    #[test]
    fn positive_and_negative_share_squared_limbs_not_rows() {
        let config = FalconProofConfig::<Fp12289>::init_config(512, 4);
        let m = (BETA as u64) - 1;
        let pos = Fp12289::from_canonical_u64(m);
        let neg = -pos;
        let row_pos = coefficient_to_lookup_row(config.max_coeff_abs, pos).unwrap();
        let row_neg = coefficient_to_lookup_row(config.max_coeff_abs, neg).unwrap();
        assert_ne!(row_pos, row_neg);
        assert_eq!(
            squared_norm_decomp(pos, &config).unwrap(),
            squared_norm_decomp(neg, &config).unwrap()
        );
    }

    #[test]
    fn one_limb_table_matches_all_limbs_builder() {
        let config = FalconProofConfig::<Fp12289>::init_config(512, 4);
        let all = build_decomp_squared_norm_lookup_tables(&config).unwrap();
        for k in 0..config.num_limbs {
            let one = build_squared_norm_lookup_limb(&config, k).unwrap();
            assert_eq!(one, all[k]);
        }
    }

    #[test]
    fn out_of_range_centered_coeff_rejected() {
        let config = FalconProofConfig::<Fp12289>::init_config(512, 4);
        let bad = Fp12289::from_canonical_u64(config.max_coeff_abs + 1);
        assert!(coefficient_to_lookup_row(config.max_coeff_abs, bad).is_err());
        assert!(squared_norm_decomp(bad, &config).is_err());
    }

    #[test]
    fn one_limb_read_matches_all_limbs_builder() {
        let config = FalconProofConfig::<Fp12289>::init_config(512, 2);
        let n = config.ring_degree;
        let mut s0 = Vec::with_capacity(2 * n);
        let mut s1 = Vec::with_capacity(2 * n);
        for sigma in 0..2u64 {
            for i in 0..n {
                let a = ((sigma * 100 + i as u64) % (BETA as u64)).max(1);
                let b = ((sigma * 50 + i as u64 * 3) % (BETA as u64)).max(1);
                s0.push(Fp12289::from_canonical_u64(a));
                s1.push(-Fp12289::from_canonical_u64(b));
            }
        }
        let tables = build_decomp_squared_norm_lookup_tables(&config).unwrap();
        let all = build_limb_reads(&s0, &s1, &config, &tables).unwrap();
        for k in 0..config.num_limbs {
            let one = build_limb_read(&s0, &s1, &config, k).unwrap();
            assert_eq!(one, all[k]);
        }
    }

    #[test]
    fn limb_read_preserves_s0_then_s1_ordering() {
        let mut config = FalconProofConfig::<Fp12289>::init_config(8, 2);
        config.ring_degree = 8;
        config.num_signatures = 2;
        let s0 = vec![
            Fp12289(1),
            Fp12289(2),
            Fp12289(3),
            Fp12289(4),
            Fp12289(5),
            Fp12289(6),
            Fp12289(7),
            Fp12289(8),
            Fp12289(9),
            Fp12289(10),
            Fp12289(11),
            Fp12289(12),
            Fp12289(13),
            Fp12289(14),
            Fp12289(15),
            Fp12289(16),
        ];
        let s1 = vec![
            Fp12289(17),
            Fp12289(18),
            Fp12289(19),
            Fp12289(20),
            Fp12289(21),
            Fp12289(22),
            Fp12289(23),
            Fp12289(24),
            Fp12289(25),
            Fp12289(26),
            Fp12289(27),
            Fp12289(28),
            Fp12289(29),
            Fp12289(30),
            Fp12289(31),
            Fp12289(32),
        ];
        let reads = build_limb_read(&s0, &s1, &config, 0).unwrap();
        assert_eq!(reads.len(), 32);
        for (i, &coeff) in s0[..8].iter().chain(s1[..8].iter()).enumerate() {
            let row = coefficient_to_lookup_row(config.max_coeff_abs, coeff).unwrap();
            assert_eq!(
                reads[i].to_u64(),
                limb_of_centered_square(config.max_coeff_abs, row, 0, RADIX)
            );
        }
        for (i, &coeff) in s0[8..].iter().chain(s1[8..].iter()).enumerate() {
            let row = coefficient_to_lookup_row(config.max_coeff_abs, coeff).unwrap();
            assert_eq!(
                reads[8 + i].to_u64(),
                limb_of_centered_square(config.max_coeff_abs, row, 0, RADIX)
            );
        }
    }

    #[test]
    fn invalid_lengths_and_limb_index() {
        let config = FalconProofConfig::<Fp12289>::init_config(512, 2);
        let n = config.ring_degree;
        let s0 = vec![Fp12289(1); n];
        let s1 = vec![Fp12289(1); n + 1];
        assert!(build_limb_read(&s0, &s1, &config, 0).is_err());

        let s1 = vec![Fp12289(1); n];
        let s0_bad = vec![Fp12289(1); n + 3];
        assert!(build_limb_read(&s0_bad, &s1, &config, 0).is_err());

        let s0 = vec![Fp12289(1); n];
        assert!(build_limb_read(&s0, &s1, &config, config.num_limbs).is_err());
        assert!(build_squared_norm_lookup_limb(&config, config.num_limbs).is_err());
    }

    #[test]
    fn limb_construction_peak_live_elements_diagnostic() {
        let config = FalconProofConfig::<Fp12289>::init_config(512, 4);
        let rows = config.lookup_table_rows;
        let k = config.num_limbs;
        let n = config.ring_degree;
        let n_sig = config.num_signatures;
        let witness_len = 2 * n * n_sig;

        let start = Instant::now();
        let table_limb = build_squared_norm_lookup_limb(&config, 0).unwrap();
        let table_ms = start.elapsed();
        assert_eq!(table_limb.len(), rows);
        let peak_table = table_limb.len();
        drop(table_limb);

        let s0 = vec![Fp12289(1); n * n_sig];
        let s1 = vec![Fp12289(2); n * n_sig];
        let start = Instant::now();
        let read_limb = build_limb_read(&s0, &s1, &config, 0).unwrap();
        let read_ms = start.elapsed();
        assert_eq!(read_limb.len(), witness_len);
        let peak_read = read_limb.len();

        eprintln!(
            "lookup limb: rows={rows} time={table_ms:?} peak_elems={peak_table} (vs all-limbs {})",
            rows * k
        );
        eprintln!(
            "read limb: len={witness_len} time={read_ms:?} peak_elems={peak_read} (vs all-limbs {})",
            witness_len * k
        );
        assert_eq!(peak_table, rows);
        assert_eq!(peak_read, witness_len);
    }
}
