use crate::{
    compiler::dag::{CircuitDAG, Wire},
    field::{fermat::Fp257, tower::Tower16},
};

// TODO maybe we should also have a version that does a bunch of ring muls in one gadget?

// Field is hardcoded due to the SWIFFT spec
type F = Fp257;
type K = Tower16<F>;

pub struct FCirculantRingMul { }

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
                    false => n + row - col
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

pub struct NegacyclicConvRingMul { c: CircuitDAG<F, K>}

pub struct SumcheckRingMul { c: CircuitDAG<F, K>}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::Fp257, field::Field},
        circuits::ring_ops::ntt::{OMEGA_2N, OMEGA_N, N, F}}
        ;

    #[test]
    fn test_f_circulant_ring_mul_gadget() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let mut circuit = CircuitDAG::<F, K>::new();
        let output_wires = FCirculantRingMul::ring_mul(&mut circuit, a, b);

        println!("num gates: {}", circuit.nodes.len());
        // let compiled_circuit = circuit.build();
    }
}