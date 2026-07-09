use crate::{
    field::{fermat::Fp257, field::Field, odd_prime_tower::OddPrimeTower16},
    speedyspartan::{
        circuits::swifft::ntt_gadget::{intt_gadget, ntt_gadget},
        compiler::dag::{CircuitDAG, Wire},
    },
};

// TODO maybe we should also have a version that does a bunch of ring muls in one gadget?

// Field is hardcoded due to the SWIFFT spec
type F = Fp257;
type K = OddPrimeTower16<F>;

pub struct FCirculantRingMul {}

impl FCirculantRingMul {
    // includes a, b into the witness
    pub fn ring_mul(circuit: &mut CircuitDAG<F, K>, a: Vec<F>, b: Vec<F>) -> Vec<Wire> {
        let _one = circuit.one();
        let zero = circuit.zero();

        let n = a.len();
        let mut output_wires = vec![];

        // input wires
        let a_wires: Vec<Wire> = (0..n).map(|i| circuit.input(a[i])).collect();
        let b_wires: Vec<Wire> = (0..n).map(|i| circuit.input(b[i])).collect();

        // negative a wires
        let neg_a_wires: Vec<Wire> = (0..n).map(|i| circuit.sub(zero, a_wires[i])).collect();

        for row in 0..n {
            let mut acc = circuit.zero();

            for col in 0..n {
                // f-circulant matrix row indexing of (row, col) element of a
                let a_idx = match row >= col {
                    true => row - col,
                    false => n + row - col,
                };

                // if we are in the f triangle, make negative the a element to
                // achieve a skew matrix
                if row >= col {
                    let a_times_b = circuit.mul(a_wires[a_idx], b_wires[col]);
                    acc = circuit.add(acc, a_times_b);
                } else {
                    let neg_a_times_b = circuit.mul(neg_a_wires[a_idx], b_wires[col]);
                    acc = circuit.add(acc, neg_a_times_b);
                }
            }

            output_wires.push(acc);
        }

        output_wires
    }
}

pub struct NTTRingMul {}

impl NTTRingMul {
    // includes a, b into the witness
    pub fn ring_mul(
        circuit: &mut CircuitDAG<F, K>,
        a: Vec<F>,
        b: Vec<F>,
        omega_n: F,
        omega_2n: F,
    ) -> Vec<Wire> {
        let n = a.len();

        let one = circuit.one();

        let n_inv_field: F = Fp257(n as u16).invert();
        let n_inv_wire = circuit.input(n_inv_field);

        let omega_inv_field: F = omega_n.invert();
        let omega_inv_wire = circuit.input(omega_inv_field);

        // input wires
        let omega_n_wire = circuit.input(omega_n);
        let omega_2n_wire = circuit.input(omega_2n);
        let omega_2n_inv_wire = circuit.input(omega_2n.invert());
        let mut a_wires: Vec<Wire> = (0..n).map(|i| circuit.input(a[i])).collect();
        let mut b_wires: Vec<Wire> = (0..n).map(|i| circuit.input(b[i])).collect();

        // build twist vec for negacyclic convolution
        let mut forward_twist_vector = vec![one];
        let mut backward_twist_vector = vec![one];
        for i in 0..(n - 1) {
            forward_twist_vector.push(circuit.mul(forward_twist_vector[i], omega_2n_wire));
            backward_twist_vector.push(circuit.mul(backward_twist_vector[i], omega_2n_inv_wire));
        }

        // powers of omega
        let mut omega_powers_wires = vec![one];
        let mut omega_inv_powers_wires = vec![one];
        for i in 0..(n - 1) {
            omega_powers_wires.push(circuit.mul(omega_powers_wires[i], omega_n_wire));
            omega_inv_powers_wires.push(circuit.mul(omega_inv_powers_wires[i], omega_inv_wire));
        }

        // twist a, b
        for i in 0..n {
            a_wires[i] = circuit.mul(a_wires[i], forward_twist_vector[i]);
            b_wires[i] = circuit.mul(b_wires[i], forward_twist_vector[i]);
        }

        // ntt a, b
        ntt_gadget(circuit, &mut a_wires, &omega_powers_wires, n);
        ntt_gadget(circuit, &mut b_wires, &omega_powers_wires, n);

        // output wires
        let mut c_wires: Vec<Wire> = vec![];

        // hadamard product a and b in frequency domain, producing c = ab in freq domain
        for i in 0..n {
            c_wires.push(circuit.mul(a_wires[i], b_wires[i]));
        }

        // intt c
        intt_gadget(
            circuit,
            &mut c_wires,
            &omega_inv_powers_wires,
            n_inv_wire,
            n,
        );

        // untwist c
        for i in 0..n {
            c_wires[i] = circuit.mul(c_wires[i], backward_twist_vector[i]);
        }

        c_wires
    }
}

pub struct SumcheckRingMul {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::field::Field,
        speedyspartan::circuits::swifft::reference::{N, OMEGA_2N, OMEGA_N},
    };
    use rand::{SeedableRng, rngs::StdRng};

    #[test]
    fn test_negacyclic_ntt_ring_mul_gadget() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let mut circuit = CircuitDAG::<F, K>::new();
        let _output_wires = NTTRingMul::ring_mul(&mut circuit, a, b, OMEGA_N, OMEGA_2N);

        println!("num gates: {}", circuit.nodes.len());
        // let compiled_circuit = circuit.build();
    }

    #[test]
    fn test_f_circulant_ring_mul_gadget() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let mut circuit = CircuitDAG::<F, K>::new();
        let _output_wires = FCirculantRingMul::ring_mul(&mut circuit, a, b);

        println!("num gates: {}", circuit.nodes.len());
        // let compiled_circuit = circuit.build();
    }
}
