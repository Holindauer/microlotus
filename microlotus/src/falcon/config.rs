use crate::{
    core::utils::Error,
    falcon::{
        constants::{
            BETA, BETA_SQUARED, CEIL_LOG_LOOKUP, DEFAULT_FALCON_INV_LOG_RATE,
            DEFAULT_FALCON_NUM_FRI_QUERIES, DEFAULT_FALCON_ORACLE_SKIP_ARITY, FALCON_OMEGA_2N_U16,
            FALCON_OMEGA_N_U16, FALCON_Q, NUM_LIMBS, RADIX,
        },
        lookup_table::{
            centered_window_table_rows, coefficient_to_lookup_row, lookup_row_label,
        },
    },
    field::{field::Field, tower::odd_prime::OddPrimeTowerSubfield},
};

pub trait FalconProofParameterConfig<F: Field + OddPrimeTowerSubfield>: Sized {
    fn init_config(ring_degree: usize, num_signatures: usize) -> Self;

    fn name(&self) -> &'static str;
    fn modulus(&self) -> usize;
    fn ring_degree(&self) -> usize;
    fn num_signatures(&self) -> usize;
    fn radix(&self) -> usize;
    fn beta_squared(&self) -> u128;
    fn max_coeff_abs(&self) -> u64;
    fn num_limbs(&self) -> usize;
    fn omega_2n(&self) -> F;
    fn omega_n(&self) -> F;
    fn lookup_table_rows(&self) -> usize;
    fn lookup_table_log(&self) -> usize;
    fn inv_log_rate(&self) -> usize;
    fn num_fri_queries(&self) -> usize;
    fn oracle_skip_arity(&self) -> usize;

    fn logup_table_len(&self) -> usize {
        1usize << self.lookup_table_log()
    }

    fn lookup_row_label(&self, row: usize) -> Result<F, Error>;
    fn coefficient_to_lookup_row(&self, value: F) -> Result<usize, Error>;

    fn residue_to_lookup_row(&self, value: F) -> Result<usize, Error> {
        self.coefficient_to_lookup_row(value)
    }
}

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

impl<F: Field + OddPrimeTowerSubfield> FalconProofParameterConfig<F> for FalconProofConfig<F> {
    fn init_config(ring_degree: usize, num_signatures: usize) -> Self {
        let max_coeff_abs = (BETA - 1) as u64;
        FalconProofConfig {
            name: "Falcon-512",
            modulus: FALCON_Q as usize,
            ring_degree,
            num_signatures,
            radix: RADIX,
            beta_squared: BETA_SQUARED as u128,
            max_coeff_abs,
            num_limbs: NUM_LIMBS as usize,
            omega_2n: F::from_canonical_u64(FALCON_OMEGA_2N_U16 as u64),
            omega_n: F::from_canonical_u64(FALCON_OMEGA_N_U16 as u64),
            lookup_table_rows: centered_window_table_rows(max_coeff_abs),
            lookup_table_log: CEIL_LOG_LOOKUP,
            inv_log_rate: DEFAULT_FALCON_INV_LOG_RATE,
            num_fri_queries: DEFAULT_FALCON_NUM_FRI_QUERIES,
            oracle_skip_arity: DEFAULT_FALCON_ORACLE_SKIP_ARITY,
        }
    }

    fn name(&self) -> &'static str {
        self.name
    }

    fn modulus(&self) -> usize {
        self.modulus
    }

    fn ring_degree(&self) -> usize {
        self.ring_degree
    }

    fn num_signatures(&self) -> usize {
        self.num_signatures
    }

    fn radix(&self) -> usize {
        self.radix
    }

    fn beta_squared(&self) -> u128 {
        self.beta_squared
    }

    fn max_coeff_abs(&self) -> u64 {
        self.max_coeff_abs
    }

    fn num_limbs(&self) -> usize {
        self.num_limbs
    }

    fn omega_2n(&self) -> F {
        self.omega_2n
    }

    fn omega_n(&self) -> F {
        self.omega_n
    }

    fn lookup_table_rows(&self) -> usize {
        self.lookup_table_rows
    }

    fn lookup_table_log(&self) -> usize {
        self.lookup_table_log
    }

    fn inv_log_rate(&self) -> usize {
        self.inv_log_rate
    }

    fn num_fri_queries(&self) -> usize {
        self.num_fri_queries
    }

    fn oracle_skip_arity(&self) -> usize {
        self.oracle_skip_arity
    }

    fn lookup_row_label(&self, row: usize) -> Result<F, Error> {
        lookup_row_label(self.max_coeff_abs, row)
    }

    fn coefficient_to_lookup_row(&self, value: F) -> Result<usize, Error> {
        coefficient_to_lookup_row(self.max_coeff_abs, value)
    }
}
