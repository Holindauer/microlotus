use crate::{
    falcon::ring_ops::ntt::bit_reverse,
    field::{fermat::Fp257, odd_prime_tower::OddPrimeTower16},
    speedyspartan::compiler::dag::{CircuitDAG, Wire},
};

type F = Fp257;
type K = OddPrimeTower16<F>;

pub fn ntt_gadget(
    c: &mut CircuitDAG<F, K>,
    vector: &mut Vec<Wire>,
    omega_pows: &Vec<Wire>,
    n: usize,
) {
    assert!(n.is_power_of_two());

    // bit rev perm, note this does not add gates
    let bits = (n as u64).ilog2() as u32;
    for i in 0..n {
        let j = bit_reverse(i, bits);
        if i < j {
            vector.swap(i, j);
        }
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

pub fn intt_gadget(
    c: &mut CircuitDAG<F, K>,
    vector: &mut Vec<Wire>,
    omega_inv_pows: &Vec<Wire>,
    n_inv: Wire,
    n: usize,
) {
    assert!(vector.len().is_power_of_two());

    // ntt w/ inverse omega
    ntt_gadget(c, vector, omega_inv_pows, n);

    // scale
    for i in 0..n {
        vector[i] = c.mul(vector[i], n_inv);
    }
}
