use crate::field::{fermat::FermatPrimeField, field::Field};

type F = FermatPrimeField;

pub const N: usize = 64;
pub const M: usize = 16;
pub const OMEGA_2N: F = FermatPrimeField(42 as u16); // primitive 2nth root of unity in Z_257
pub const OMEGA_N: F = FermatPrimeField(222 as u16); // primitive nth root of unity in Z_257

#[inline]
pub fn bit_reverse(mut x: usize, bits: u32) -> usize {
    let mut r = 0usize;
    for _ in 0..bits {
        r = (r << 1) | (x & 1);
        x >>= 1;
    }
    r
}

pub fn ntt(vector: &mut [F], omega: F) {
    let n = vector.len();
    assert!(n.is_power_of_two());

    // bit rev perm
    let bits = (n as u64).ilog2() as u32; 
    for i in 0..n {
        let j = bit_reverse(i, bits);
        if i < j {
            vector.swap(i, j);
        }
    }

    // precompute powers of omega
    let mut omega_pows = vec![F::ONE; n];
    for t in 1..n {
        omega_pows[t] = omega_pows[t - 1] * omega;
    }

    // ntt
    let mut size = 2;
    while size <= n {   
        let half = size / 2;
        let step = n / size;
        let mut k = 0;
        while k < n {
            for j in 0..half {
                let u = vector[k + j];
                let v = vector[k + j + half] * omega_pows[j * step];
                vector[k + j] = u + v; 
                vector[k + j + half]  = u - v;
            }
            k += size;
        }

        size <<= 1;
    }
}

pub fn intt(vector: &mut [F], omega: F) {
    assert!(vector.len().is_power_of_two());

    // ntt w/ inverse omega
    ntt(vector, omega.invert());

    // scale
    let n_inv = FermatPrimeField(vector.len() as u16).invert();
    for x in vector.iter_mut() { *x = *x * n_inv; }
}

// SWIFFT compression function
pub fn swifft(input: &[F], fixed_multipliers: &[F]) -> Vec<F> {

    let mut input = input.to_vec();
    let mut output = vec![F::ZERO; N];

    // twiddle mul on each M length row
    let mut twiddle = F::ONE;  // omega^0
    for i in 0..N {
        for j in 0..M {
            let idx = i * M + j;
            input[idx] = input[idx] * twiddle;
        }
        twiddle = twiddle * OMEGA_2N; 
    }

    // ntt on each col
    for j in 0..M {
        let mut col = vec![F::ZERO; N];
        for i in 0..N {
            col[i] = input[i * M + j];
        }
        ntt(&mut col, OMEGA_N); // nth root of unity of n-point ntt
        for i in 0..N {
            input[i * M + j] = col[i];
        }
    }

    // fixed multipliers
    for i in 0..N {
        let mut acc = F::ZERO;
        for j in 0..M {
            let idx = i * M + j;
            acc += input[idx] * fixed_multipliers[idx];
        }
        output[i] = acc;
    }

    output
}


#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};

    #[test]
    fn test_swifft() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // these values will depend on the instantiation
        let fixed_multipliers = (0..(M*N)).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // input msg is some NxM binary matrix, this matrix is arbitrary
        let input: Vec<F> = (0..(N * M)).map(|i| 
            if i % 2 == 0 { F::ONE } else { F::ZERO } ).collect();

        let _output = swifft(&input, &fixed_multipliers);
    }

    #[test]
    fn test_primitive_root_of_unity() {
        for i in 1..(2 * N - 1) { assert!(OMEGA_2N.power(i as u32) != F::ONE); }
        assert!(OMEGA_2N.power(2 * N as u32) == F::ONE);
    }

    #[test]
    fn test_ntt_intt_roundtrip() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mut input = (0..(N)).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let original_input = input.clone();

        ntt(&mut input, OMEGA_N);
        intt(&mut input, OMEGA_N);

        assert_eq!(input, original_input);
    }
}