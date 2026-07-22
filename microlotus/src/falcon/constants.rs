//! Falcon protocol / circuit parameters for the current research path.
//!
//! These constants document the fixed Falcon-512 / LogUp / GKR configuration
//! used by this implementation. Unsupported configurations should assert.

use crate::field::falcon::Fp12289;

pub const FALCON_Q: u16 = 12289;
pub const CEIL_LOG_Q: usize = 14;
pub const LOG_B: u32 = 9;
pub const RADIX: usize = 1 << LOG_B;
pub const BETA_SQUARED: usize = 34034726;

pub const FALCON_RING_DEGREE: usize = 512;
pub const MAX_NUM_SIGNATURES: usize = 2048;

pub const NUM_LOOKUP_LIMBS: usize = 3;
pub const NUM_ACC_LIMBS: usize = 4;
pub const LOG_NUM_ACC_LIMBS: usize = 2;

pub const FALCON_OMEGA_2N_U16: u16 = 10302;
pub const FALCON_OMEGA_N_U16: u16 = 3400;
pub const FALCON_OMEGA_2N: Fp12289 = Fp12289(FALCON_OMEGA_2N_U16);
pub const FALCON_OMEGA_N: Fp12289 = Fp12289(FALCON_OMEGA_N_U16);
pub const FALCON_N_FIELD: Fp12289 = Fp12289(FALCON_RING_DEGREE as u16);

pub const LOGUP_LOG_TABLE_LEN: usize = CEIL_LOG_Q;
pub const LOGUP_TABLE_LEN: usize = 1 << LOGUP_LOG_TABLE_LEN;
pub const LOGUP_ROUND_MSG_LEN: usize = 4;

pub const LOG_J: usize = LOG_NUM_ACC_LIMBS;
pub const GKR_ROUND_MSG_LEN: usize = 3;
