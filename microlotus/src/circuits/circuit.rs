use crate::{
    compiler::{dag::{CircuitDAG, NodeId}, circuit::Circuit},
    field::{fermat::FermatPrimeField, field::Field},
};

// ! Question:
// ! what here needs to be constrained
// ! - input booleanity
// ! - output computed from circuit matches the provided output
// ! - primitive nth roots? It seems maybe if a trusted party writes the circuit, they could 
// !   just be constants. Then the circuit is committed to as part of speedy spartan. This 
// !   would probably match the onchain verification context as well.
// ! - fixed multipliers? Same as above

// Field is hardcoded due to the SWIFFT spec
type F = FermatPrimeField;

/// Gadget for verifying a purported SWIFFT compression function 
/// digest is computed following the SWIFFT spec
pub struct SWIFFT {
    input: Vec<F>,
    output: Vec<F>,
    fixed_multipliers: Vec<F>,
    n: usize,
    m: usize,
    omega_n: F,
    omega_2n: F,
    c: CircuitDAG<F>,
}

impl SWIFFT {
    pub fn new(
        input: Vec<F>,
        output: Vec<F>,
        fixed_multipliers: Vec<F>,
        n: usize,  
        m: usize, 
        omega_n: F, 
        omega_2n: F
    ) -> Self {

        let mut c = CircuitDAG::<F>::new();

        let one = c.one();

        // add swifft input and output as constants of the circuit
        let input_nodes: Vec<NodeId> = (0..input.len()).map(|i| c.input(input[i])).collect();
        let output_nodes: Vec<NodeId> = (0..output.len()).map(|i| c.input(output[i])).collect();

        // check that input is a binary matrix
        SWIFFT::check_input_booleanity(&mut c, &input_nodes);

        // The first step of the SWIFFT compression function is to multiply the input by twiddle powers
        let post_twiddle_input = SWIFFT::initial_twiddle_mul(&mut c, &input_nodes, omega_2n, m, n);

        Self { input, output, fixed_multipliers, m, n, omega_n, omega_2n, c }
    }

    pub fn compile(&mut self) -> Circuit<F> {

        // pad remaining gates to next power of two
        if !self.n_gates().is_power_of_two() {
            while !self.n_gates().is_power_of_two() {
                self.c.zero();
            }
        }

        self.c.build()
    }

    /// SWIFFT expects a binary NxM matrix. The circuit checks this by constraining
    /// each field element in the input by elm^2 - elm == 0
    fn check_input_booleanity(c: &mut CircuitDAG<F>, input: &Vec<NodeId>) {
        for i in 0..input.len() {
            let squared = c.mul(input[i], input[i]);
            let diff = c.sub(squared, input[i]);
            c.assert(diff, F::ZERO);
        }
    }

    fn initial_twiddle_mul(
        c: &mut CircuitDAG<F>, 
        input: &Vec<NodeId>, 
        omega_2n: F,
        m: usize, 
        n: usize
    ) -> Vec<NodeId> {
        // twiddle mul on each M length row
        let mut twiddle = F::ONE;  // omega^0

        // init w/ null node ids
        let mut post_twiddle_input = vec![NodeId(usize::MAX); n * m];

        for i in 0..n {
            for j in 0..m {
                let idx = i * m + j;
                let twiddle_io = c.input(twiddle);
                post_twiddle_input[idx] = c.mul(input[idx], twiddle_io);
            }
            twiddle = twiddle * omega_2n; 
        }

        post_twiddle_input

    }

    pub fn n_gates(&self) -> usize {
        self.c.nodes.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{circuits::swifft::{M, N, OMEGA_2N, OMEGA_N, swifft}, compiler::circuit::circuit_satisfiability_check};
    use rand::{rngs::StdRng, SeedableRng};

    type F = FermatPrimeField;

    // these values will depend on the instantiation
    fn fixed_multipliers(rng: &mut StdRng) -> Vec<F> {
        (0..(M*N)).map(|_| F::random(rng)).collect::<Vec<F>>()
    }

    // builds swifft circuit on the given inputs, returns circuit satisfiability
    fn swifft_setup(
        input: Vec<F>, 
        output: Vec<F>, 
        fixed_multipliers: Vec<F>
    ) -> bool {
        let mut swifft = SWIFFT::new(input, output, fixed_multipliers, N, M, OMEGA_N, OMEGA_2N);
        println!("\ngate count: {}\n", swifft.n_gates());
        let circuit = swifft.compile();
        circuit_satisfiability_check(&circuit.A, &circuit.B, &circuit.C, &circuit.z, &circuit.q_m)
    }

    #[test]
    fn test_non_boolean_input_fails() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // inputs
        let fixed_multipliers = fixed_multipliers(&mut rng);
        let non_bool_input: Vec<F> = (0..(N * M)).map(|_| F::random(&mut rng)).collect();
        let output = swifft(&non_bool_input, &fixed_multipliers);

        let valid_circuit = swifft_setup(non_bool_input, output, fixed_multipliers);
        assert!(!valid_circuit);
    }

    #[test]
    fn test_boolean_input_succeeds() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // inputs
        let boolean_input: Vec<F> = (0..(N * M)).map(|i| if i % 2 == 0 { F::ONE } else { F::ZERO } ).collect();
        let fixed_multipliers = fixed_multipliers(&mut rng);
        let output = swifft(&boolean_input, &fixed_multipliers);

        let valid_circuit = swifft_setup(boolean_input, output, fixed_multipliers);
        assert!(valid_circuit);
    }
}