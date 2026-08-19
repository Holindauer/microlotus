use crate::field::falcon::Fp12289;

pub const FALCON_Q: u16 = 12289;
pub const CEIL_LOG_Q: usize = 14;
pub const RADIX: usize = 9;
pub const NUM_LIMBS: usize = 8;
pub const BETA_SQUARED: usize = 34_034_726;
pub const BETA_SQUARED_DIGITS: [u64; NUM_LIMBS] = [2, 7, 7, 3, 3, 0, 1, 7];

pub const FALCON_RING_DEGREE: usize = 512;
pub const MAX_NUM_SIGNATURES: usize = 2048;

pub const FALCON_OMEGA_2N_U16: u16 = 10302;
pub const FALCON_OMEGA_N_U16: u16 = 3400;
pub const FALCON_OMEGA_2N: Fp12289 = Fp12289(FALCON_OMEGA_2N_U16);
pub const FALCON_OMEGA_N: Fp12289 = Fp12289(FALCON_OMEGA_N_U16);
pub const FALCON_N_FIELD: Fp12289 = Fp12289(FALCON_RING_DEGREE as u16);

pub const LOGUP_LOG_TABLE_LEN: usize = CEIL_LOG_Q;
pub const LOGUP_TABLE_LEN: usize = 1 << LOGUP_LOG_TABLE_LEN;
pub const LOGUP_ROUND_MSG_LEN: usize = 4;

pub const DEFAULT_FALCON_INV_LOG_RATE: usize = 1;
pub const DEFAULT_FALCON_NUM_FRI_QUERIES: usize = 50;
pub const DEFAULT_FALCON_ORACLE_SKIP_ARITY: usize = 2;

#[cfg(test)]
mod tests {
    use super::*;

    fn pack_base9_le(digits: [u64; NUM_LIMBS]) -> u64 {
        let mut acc = 0u64;
        let mut pow = 1u64;
        for digit in digits {
            acc += digit * pow;
            pow *= RADIX as u64;
        }
        acc
    }

    #[test]
    fn test_beta_squared_digits_recombine() {
        assert_eq!(pack_base9_le(BETA_SQUARED_DIGITS), BETA_SQUARED as u64);
    }
}
