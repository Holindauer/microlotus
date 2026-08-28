use crate::field::{falcon::Fp12289, tower::odd_prime::OddPrimeTowerSubfield};

pub const FALCON_Q: u16 = 12289;
pub const LOOKUP_TABLE_ROWS: usize = FALCON_Q as usize;
pub const LOOKUP_TABLE_LOG: usize = 14;

pub const B: usize = 9; // base B
pub const L: usize = 8;
pub const LOG_L: usize = 3; // log₂ L

pub const M: usize = 10;
pub const CARRY_BOUND: u64 = 1 << M;
pub const RANGE_TABLE_LOG: usize = M;

// norm threshold
pub const S: u128 = 34_034_726;
pub const BETA: [u64; L] = [2, 7, 7, 3, 3, 0, 1, 7]; // base B decomp of S

pub const FALCON_RING_DEGREE: usize = 512;
pub const LOG_N: usize = 9;
pub const TEST_VECTOR_ROWS: usize = 2048;

pub const FALCON_OMEGA_2N_U16: u16 = 10302;
pub const FALCON_OMEGA_N_U16: u16 = 3400;
pub const FALCON_OMEGA_2N: Fp12289 = Fp12289(FALCON_OMEGA_2N_U16);
pub const FALCON_OMEGA_N: Fp12289 = Fp12289(FALCON_OMEGA_N_U16);

/// PCS tuning shared by Microlotus and Basefold openings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PcsParameters {
    pub inv_log_rate: usize,
    pub num_fri_queries: usize,
    pub oracle_skip_arity: usize,
}

impl PcsParameters {
    pub const DEFAULT: Self = Self {
        inv_log_rate: 1,
        num_fri_queries: 100,
        oracle_skip_arity: 2,
    };
}

/// Instance-varying Falcon-512 parameters. Ring constants live above.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FalconParameters {
    pub num_signatures: usize,
    pub pcs: PcsParameters,
}

impl FalconParameters {
    pub fn new(num_signatures: usize) -> Self {
        assert!(num_signatures.is_power_of_two() && num_signatures > 0);
        Self {
            num_signatures,
            pcs: PcsParameters::DEFAULT,
        }
    }

    pub fn mu(&self) -> usize {
        self.num_signatures.ilog2() as usize
    }

    pub fn s2_log_n(&self) -> usize {
        self.mu() + LOG_N
    }

    pub fn carry_log_n(&self) -> usize {
        self.mu() + LOG_L
    }

    pub fn f_log_n(&self) -> usize {
        self.mu() + 2
    }

    pub fn witness_len(&self) -> usize {
        self.num_signatures * FALCON_RING_DEGREE
    }

    pub fn omega_2n<F: OddPrimeTowerSubfield>() -> F {
        F::from_canonical_u64(FALCON_OMEGA_2N_U16 as u64)
    }

    pub fn omega_n<F: OddPrimeTowerSubfield>() -> F {
        F::from_canonical_u64(FALCON_OMEGA_N_U16 as u64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_new_is_falcon_512() {
        let config = FalconParameters::new(8);
        assert_eq!(config.num_signatures, 8);
        assert_eq!(config.pcs, PcsParameters::DEFAULT);
        assert_eq!(FALCON_RING_DEGREE, 512);
    }

    #[test]
    fn test_beta_squared_digits_recombine() {
        let mut acc = 0u128;
        let mut pow = 1u128;
        for &d in &BETA {
            acc += d as u128 * pow;
            pow *= B as u128;
        }
        assert_eq!(acc, S);
        assert_eq!(1usize << LOG_L, L);
        assert_eq!(CARRY_BOUND, 1024);
        assert_eq!(FALCON_RING_DEGREE, 1 << LOG_N);
        assert_eq!(LOOKUP_TABLE_ROWS, FALCON_Q as usize);
        assert_eq!(LOOKUP_TABLE_LOG, 14);
        assert_eq!(RANGE_TABLE_LOG, CARRY_BOUND.ilog2() as usize);
    }

    #[test]
    fn test_derived_dimensions() {
        let config = FalconParameters::new(8);
        assert_eq!(config.mu(), 3);
        assert_eq!(config.s2_log_n(), 3 + LOG_N);
        assert_eq!(config.carry_log_n(), 3 + LOG_L);
        assert_eq!(config.f_log_n(), 5);
        assert_eq!(config.witness_len(), 8 * FALCON_RING_DEGREE);
        assert_eq!(1usize << config.s2_log_n(), config.witness_len());
        assert_eq!(1usize << config.carry_log_n(), L * 8);
        assert_eq!(1usize << config.f_log_n(), 4 * 8);
    }
}
