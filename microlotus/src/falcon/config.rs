use crate::{
    core::utils::Error,
    falcon::{
        constants::{
            BETA_SQUARED, CEIL_LOG_Q, DEFAULT_FALCON_INV_LOG_RATE, DEFAULT_FALCON_NUM_FRI_QUERIES,
            DEFAULT_FALCON_ORACLE_SKIP_ARITY, FALCON_OMEGA_2N_U16, FALCON_OMEGA_N_U16, FALCON_Q,
            NUM_LIMBS, RADIX,
        },
        lookup_table::{lookup_row_label, residue_to_lookup_row},
    },
    field::{field::Field, tower::odd_prime::OddPrimeTowerSubfield},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FalconProofConfig<F> {
    pub name: &'static str,
    pub modulus: usize,
    pub ring_degree: usize,
    pub num_signatures: usize,
    pub radix: usize,
    pub beta_squared: u128,
    pub max_coeff_abs: u64,
    pub num_limbs: usize,
    pub omega_2n: F,
    pub omega_n: F,
    pub lookup_table_rows: usize,
    pub lookup_table_log: usize,
    pub inv_log_rate: usize,
    pub num_fri_queries: usize,
    pub oracle_skip_arity: usize,
}

impl<F: Field + OddPrimeTowerSubfield> FalconProofConfig<F> {
    pub fn logup_table_len(&self) -> usize {
        1usize << self.lookup_table_log
    }

    pub fn lookup_row_label(&self, row: usize) -> Result<F, Error> {
        lookup_row_label(self.modulus, row)
    }

    pub fn residue_to_lookup_row(&self, value: F) -> Result<usize, Error> {
        residue_to_lookup_row(self.modulus, value)
    }
}

pub fn init_config<F: OddPrimeTowerSubfield>(
    ring_degree: usize,
    num_signatures: usize,
) -> FalconProofConfig<F> {
    FalconProofConfig {
        name: "Falcon-512",
        modulus: FALCON_Q as usize,
        ring_degree,
        num_signatures,
        radix: RADIX,
        beta_squared: BETA_SQUARED as u128,
        max_coeff_abs: ((FALCON_Q - 1) / 2) as u64,
        num_limbs: NUM_LIMBS as usize,
        omega_2n: F::from_canonical_u64(FALCON_OMEGA_2N_U16 as u64),
        omega_n: F::from_canonical_u64(FALCON_OMEGA_N_U16 as u64),
        lookup_table_rows: FALCON_Q as usize,
        lookup_table_log: CEIL_LOG_Q,
        inv_log_rate: DEFAULT_FALCON_INV_LOG_RATE,
        num_fri_queries: DEFAULT_FALCON_NUM_FRI_QUERIES,
        oracle_skip_arity: DEFAULT_FALCON_ORACLE_SKIP_ARITY,
    }
}
