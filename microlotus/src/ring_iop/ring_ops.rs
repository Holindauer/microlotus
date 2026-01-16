use crate::{
    field::{fermat::Fp257, field::Field},
    circuits::ring_ops::ntt::{ntt, intt, OMEGA_2N, OMEGA_N, N, F},
};


/// Builds an nxn f-circuit matrix for n-d vector a w/ f
pub fn f_circulant_matrix<F: Field>(a: &[F], f: F) -> Vec<Vec<F>> {
    let n = a.len();
    let mut matrix = vec![vec![F::ZERO; n]; n];

    for row in 0..n {
        for col in 0..n {
            // f-circulant matrix row indexing of (row, col) element of a
            let a_idx = match row >= col {
                true => row - col,
                false => n + row - col
            };

            // determine if we are in the f triangle, if so select 
            // -1 for the skew matrix property
            match row >= col {
                true => matrix[row][col] = a[a_idx],
                false => matrix[row][col] = f * a[a_idx],
            };
        }
    }

    matrix
}

/// Computes a ring multiplication via f-circulant matrix-vector product technique
pub fn circulant_matrix_ring_mul(a: &[F], b: &[F]) -> Vec<F> {
    debug_assert_eq!(a.len(), b.len());

    let n = a.len();
    let mut out = vec![F::ZERO; n];

    for row in 0..N {
        let mut acc = F::ZERO;

        for col in 0..N {
            // f-circulant matrix row indexing of (row, col) element of a
            let a_idx = match row >= col {
                true => row - col,
                false => N + row - col
            };

            // determine if we are in the f triangle, if so select 
            // -1 for the skew matrix property
            let sign = if row >= col { F::ONE } else { -F::ONE };

            // acc into the output vector
            acc += sign * a[a_idx] * b[col];
        }

        out[row] = acc;
    }

    out
}

/// Computes a ring multiplication via negacyclic convolution by ntt technique
pub fn ring_mul_negacyclic_ntt(mut a: Vec<F>, mut b: Vec<F>) -> Vec<F> {

    // build twist vec for negacyclic convolution
    let mut twist_vector = vec![F::ONE];
    let mut acc = OMEGA_2N;
    for _ in 0..(N - 1) {
        twist_vector.push(acc);
        acc *= OMEGA_2N;
    }

    // apply twist to a, b
    let mut c = vec![F::ZERO; N];
    for i in 0..N {
        a[i] = a[i] * twist_vector[i];
        b[i] = b[i] * twist_vector[i];
    }

    // ntt, a, b
    ntt(&mut a, OMEGA_N);
    ntt(&mut b, OMEGA_N);

    // hadamard product a and b in frequency domain, producing c = ab in freq domain
    for i in 0..N {
        c[i] = a[i] * b[i];
    }

    // intt c
    intt(&mut c, OMEGA_N, Fp257(N as u16));

    // untwist 
    for i in 0..N {
        c[i] = c[i] * twist_vector[i].invert();
    }

    c
}



#[cfg(test)]
#[allow(non_snake_case)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::core::utils::{tensor_expand, inner_product};


    #[test]
    fn test_ring_multiplications_match() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // compute c = a*b both ways
        let c_by_ntt = ring_mul_negacyclic_ntt(a.clone(), b.clone());
        let a_times_b = circulant_matrix_ring_mul(&a, &b);

        assert_eq!(a_times_b, c_by_ntt);
    }
}