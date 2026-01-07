use crate::{
    field::{fermat::Fp65537, tower::Tower8}, compiler::{dag::{CircuitDAG, Wire}, circuit::Circuit},
    circuits::lm08_ring_sis::reference::{LM08_M, LM08_N, OMEGA_N, OMEGA_2N, OMEGA_2N_POWERS, OMEGA_2N_INV_POWERS, RingElement},
};

type F = Fp65537;
type K = Tower8<F>;

pub struct RingElmWire { pub coeffs: Vec<Wire> }

pub struct LM08Verifier { c: CircuitDAG<F, K> }

impl LM08Verifier {

    /// hash_matrix_freq expected to be in frequency domain
    pub fn new(
        hash_matrix_freq: Vec<RingElement<F>>,

    ) -> Self {
        let mut c = CircuitDAG::<F, K>::new();

        // reusable wires
        let one = c.one();
        let omega_n = c.input(OMEGA_N); // ! remove these
        let omega_2n = c.input(OMEGA_2N);

        // set hash matrix (frequency domain) as input
        let mut hash_matrix_freq_wire: Vec<RingElmWire> = Vec::with_capacity(LM08_M);
        for i in 0..LM08_M {
            let mut coeff_wires = Vec::with_capacity(LM08_N);
            for j in 0..LM08_N {
                coeff_wires.push(c.input(hash_matrix_freq[i].coeffs[j]));
            }

            hash_matrix_freq_wire.push(RingElmWire { coeffs: coeff_wires });
        }

        let mut omega_2n_powers = Vec::with_capacity(LM08_N);
        let mut omega_2n_inv_powers = Vec::with_capacity(LM08_N);

        // set powers of omega
        for i in 0..LM08_N {
            omega_2n_powers.push(c.input(OMEGA_2N_POWERS[i]));
            omega_2n_inv_powers.push(c.input(OMEGA_2N_INV_POWERS[i]));
        }

        Self { c }
    }

    pub fn verify() {}

    pub fn negacyclic_ntt() {

    }

    pub fn negacyclic_intt() {

    }

    pub fn compile(&mut self) -> Circuit<F, K> {
        self.c.build()
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    use rand::{SeedableRng, rngs::StdRng};
    use crate::circuits::lm08_ring_sis::reference::LM08;

    #[test]
    fn test() {
        let mut rng = StdRng::seed_from_u64(0u64);


        let lm08_reference = LM08::new(&mut rng);

        let mut lm08_circuit = LM08Verifier::new(lm08_reference.h_freq);

        let compiled_circuit = lm08_circuit.compile();
    }
}