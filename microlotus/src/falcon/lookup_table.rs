//! Public squared-normalized radix-B limb decomposition lookup tables.

use crate::{
    falcon::constants::{FALCON_Q, LOG_B},
    field::tower::odd_prime::OddPrimeTowerSubfield,
};

/// Center coefficients over the range `[0, q/2)`, taking their absolute value.
pub fn falcon_signature_coeff_unsigned_magnitude(coeff_int_value: u16) -> u16 {
    match coeff_int_value <= FALCON_Q / 2 {
        true => coeff_int_value,
        false => FALCON_Q - coeff_int_value,
    }
}

/// Decompose into 3 u16 limbs from a maximum 26-bit unsigned integer.
pub fn limb_decompose(x: u32) -> [u16; 3] {
    [
        (x % (1 << LOG_B)) as u16,
        ((x / (1 << LOG_B)) % (1 << LOG_B)) as u16,
        ((x / (1 << LOG_B)) / (1 << LOG_B)) as u16,
    ]
}

/// Convert a Falcon residue into a 3-limb decomposition representing the
/// squared normalized unsigned magnitude.
pub fn squared_norm_decomp<F: OddPrimeTowerSubfield>(coeff: F) -> [F; 3] {
    let raw = coeff.to_u64();
    assert!(raw < FALCON_Q as u64);
    let limbs =
        limb_decompose((falcon_signature_coeff_unsigned_magnitude(raw as u16) as u32).pow(2));
    [
        F::from_canonical_u64(limbs[0] as u64),
        F::from_canonical_u64(limbs[1] as u64),
        F::from_canonical_u64(limbs[2] as u64),
    ]
}

/// Field-generic representation of Falcon's public squared-norm tables.
#[allow(non_snake_case)]
pub fn build_decomp_squared_norm_lookup_tables<F: OddPrimeTowerSubfield>()
-> (Vec<F>, Vec<F>, Vec<F>) {
    let mut T1 = Vec::with_capacity(FALCON_Q as usize);
    let mut T2 = Vec::with_capacity(FALCON_Q as usize);
    let mut T3 = Vec::with_capacity(FALCON_Q as usize);

    for i in 0..FALCON_Q {
        let limbs = squared_norm_decomp(F::from_canonical_u64(i as u64));
        T1.push(limbs[0]);
        T2.push(limbs[1]);
        T3.push(limbs[2]);
    }

    (T1, T2, T3)
}

#[cfg(test)]
#[allow(non_snake_case)]
mod tests {
    use super::*;
    use crate::field::falcon::Fp12289;

    #[test]
    fn test_squared_norm_table_read_inverse() {
        let (T1, T2, T3) = build_decomp_squared_norm_lookup_tables::<Fp12289>();

        for i in 0..FALCON_Q {
            let coeff = Fp12289(i as u16);

            let recovered_coeff = recover_coeff_from_squared_norm_table_limbs(
                T1[i as usize].0,
                T2[i as usize].0,
                T3[i as usize].0,
                i as u16,
            );
            assert_eq!(recovered_coeff, coeff);

            let [l0, l1, l2] = squared_norm_decomp(coeff);
            assert_eq!(
                [T1[i as usize], T2[i as usize], T3[i as usize]],
                [l0, l1, l2]
            );
        }
    }

    fn recover_coeff_from_squared_norm_table_limbs(
        l0: u16,
        l1: u16,
        l2: u16,
        raw_coeff: u16,
    ) -> Fp12289 {
        const LIMB_UNIT: u32 = 1 << LOG_B;
        let squared = l0 as u32 + LIMB_UNIT * l1 as u32 + LIMB_UNIT * LIMB_UNIT * l2 as u32;
        let unsigned_magnitude = (squared as f64).sqrt() as u32;
        if raw_coeff <= FALCON_Q / 2 {
            Fp12289(unsigned_magnitude as u16)
        } else {
            Fp12289(FALCON_Q - unsigned_magnitude as u16)
        }
    }
}
