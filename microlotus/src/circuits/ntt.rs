use crate::{compiler::dag::{CircuitDAG, Wire}, field::{field::Field, extension_field::ExtensionField}};

#[inline]
pub fn bit_reverse(mut x: usize, bits: u32) -> usize {
    let mut r = 0usize;
    for _ in 0..bits {
        r = (r << 1) | (x & 1);
        x >>= 1;
    }
    r
}

/// Reusable NTT gadget generic to field
pub fn ntt_gadget<F: Field, K: ExtensionField<F>>(
    c: &mut CircuitDAG<F, K>, 
    vector: &mut Vec<Wire>, 
    omega: Wire,
    n: usize,
    one: Wire
) {
    assert!(n.is_power_of_two());

    // bit rev perm, note this does not add gates
    let bits = (n as u64).ilog2() as u32; 
    for i in 0..n {
        let j = bit_reverse(i, bits);
        if i < j { vector.swap(i, j); }
    }

    // precompute powers of omega
    let mut omega_pows = vec![one];
    for t in 1..n {
        omega_pows.push(c.mul(omega_pows[t - 1], omega));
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
                let v = c.mul(vector[k + j + half], omega_pows[j * step]);
                vector[k + j] = c.add(u, v);
                vector[k + j + half] = c.sub(u, v);
            }
            k += size;
        }

        size <<= 1;
    }
}

pub fn ntt_reference<F: Field>(vector: &mut [F], omega: F) {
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

pub fn intt_reference<F: Field>(vector: &mut [F], omega: F, n: F) {
    assert!(vector.len().is_power_of_two());

    // ntt w/ inverse omega
    ntt_reference(vector, omega.invert());

    // scale
    let n_inv = n.invert();
    for x in vector.iter_mut() { *x = *x * n_inv; }
}



#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        circuits::swifft::reference::{N, OMEGA_N}, field::fermat::Fp257
    };

    type F = Fp257;

    #[test]
    fn test_ntt_intt_roundtrip() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mut input = (0..(N)).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let original_input = input.clone();

        ntt_reference(&mut input, OMEGA_N);
        intt_reference(&mut input, OMEGA_N, Fp257(N as u16));

        assert_eq!(input, original_input);
    }
}