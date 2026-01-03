/// 4.1KiB - Fermat prime p=2^16+1, (log_p=17, m=6, b=7, w=44, n=512). 
pub const LM08_P: u32 = 65537;
pub const LM08_LOG_P: usize = 17;
pub const LM08_N: usize = 512;
pub const LM08_N_INV: u32 = 65409;
pub const LM08_M: usize = 6;
pub const LM08_B: usize = 7;
pub const LM08_W: usize = 44;

/// max absolute values for secret key matrix columns
pub const LM08_K1_MAX: usize = LM08_B;
pub const LM08_K2_MAX: usize = LM08_B * LM08_W;

/// max absolute value for signature coefficients
pub const LM08_VALID_NORM_SIGNATURE: usize = 2 * LM08_W * LM08_B;

pub const OMEGA_2N: u32 = 19139;
pub const OMEGA_2N_SQUARED: u32 = 15028;


// ! polynomial vecs size n 


#[cfg(test)]
mod tests {
    use super::*;

}