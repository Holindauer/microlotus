use crate::{
    compiler::{dag::{CircuitDAG, Wire}, circuit::Circuit},
    field::{fermat::Fp257, tower::Tower16},
    circuits::ring_ops::ntt::bit_reverse,
};

// Field is hardcoded due to the SWIFFT spec
type F = Fp257;
type K = Tower16<F>;

/// Gadget for verifying a purported SWIFFT compression function output was computed
/// using the correct SWIFFT spec. The gadget verifies that the input matrix is a
/// binary matrix, then computes the SWIFFT output, asserting that the provided output
/// matches the output computed by the circuit.
/// 
/// The following assumptions are made:
/// - the primitive nth roots of unity are provided and included as constants in the 
///   public io portion of the witness. It is reasonable to expect that the usage of 
///   this circuit will involve a mutual understanding of the parameters of the particular
///   swifft compression function instantiation. As such, the primitive nth roots of unity
///   are considered parameters to the circuit. An ochain preprocess will be able to commit
///   to the circuit with these parameters.
/// - the same goes for fixed multipliers.
pub struct SWIFFT { c: CircuitDAG<F, K> }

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

        let mut c = CircuitDAG::<F, K>::new();

        // reusable wires
        let one = c.one();
        let zero = c.zero();
        let omega_n_wire = c.input(omega_n);

        // commit inputs and fixed multipliers as constants
        let input_wires: Vec<Wire> = (0..input.len()).map(|i| c.input(input[i])).collect();
        let fixed_multipliers_wires: Vec<Wire> = 
            (0..fixed_multipliers.len()).map(|i| c.input(fixed_multipliers[i])).collect();

        // constrain input message as a binary matrix
        SWIFFT::constrain_input_booleanity(&mut c, &input_wires, zero);

        // The first step of the SWIFFT compression function is to multiply the input by twiddle powers
        let mut post_twiddle_input = SWIFFT::twiddle_mul_step(&mut c, &input_wires, omega_2n, m, n, one);

        // ntt on each col
        SWIFFT::ntt_step(&mut c, &mut post_twiddle_input, omega_n_wire, m, n, one);

        // final fixed multiplier step
        let computed_output = 
            SWIFFT::fixed_multiplier_step(
                &mut c, &post_twiddle_input, &fixed_multipliers_wires, n, m, zero);
        
        // verify output matches
        for i in 0..n { c.assert_eq_wire_const(computed_output[i], output[i]); }

        Self { c }
    }

    pub fn compile(&mut self) -> Circuit<F, K> {
        self.c.build()
    }

    /// SWIFFT expects a binary NxM matrix. The circuit checks this by constraining
    /// each field element in the input by elm^2 - elm == 0
    fn constrain_input_booleanity(c: &mut CircuitDAG<F, K>, input: &Vec<Wire>, zero: Wire) {
        for i in 0..input.len() {
            let squared = c.mul(input[i], input[i]);
            let diff = c.sub(squared, input[i]);
            c.assert_eq_wire_wire(diff, zero);
        }
    }

    fn twiddle_mul_step(c: &mut CircuitDAG<F, K>, input: &Vec<Wire>, omega_2n: F, m: usize, n: usize, one: Wire) -> Vec<Wire> {

        // twiddle computation is computed from the input omega_2n wire
        let omega_2n_wire = c.input(omega_2n);
        let mut twiddle_wire = one;  // omega^0

        // init w/ null node ids
        let mut post_twiddle_input = vec![Wire(usize::MAX); n * m];

        for i in 0..n {
            for j in 0..m {
                let idx = i * m + j;
                post_twiddle_input[idx] = c.mul(input[idx], twiddle_wire);
            }
            twiddle_wire = c.mul(twiddle_wire, omega_2n_wire); 
        }

        post_twiddle_input

    }

    fn ntt_step(c: &mut CircuitDAG<F, K>, input: &mut Vec<Wire>, omega: Wire, m: usize, n: usize, one: Wire) {
        // ntt on each col
        for j in 0..m {

            // gather column id nodes, this does not add gates, just reorganizes
            let mut col = vec![Wire(usize::MAX); n];
            for i in 0..n { col[i] = input[i * m + j]; }

            // powers of omega
            let mut omega_pows = vec![one];
            for t in 1..n {
                omega_pows.push(c.mul(omega_pows[t - 1], omega));
            }

            // ntt columns
            ntt_gadget(c, &mut col, &omega_pows, n); // nth root of unity of n-point ntt

            // copy back to correct position
            for i in 0..n { input[i * m + j] = col[i]; }
        }
    }

    fn fixed_multiplier_step(c: &mut CircuitDAG<F, K>, input: &Vec<Wire>, fixed_multipliers: &Vec<Wire>, n: usize, m: usize, zero: Wire) -> Vec<Wire> {
        // null init output wires
        let mut output_wires = vec![Wire(usize::MAX); n];

        // fixed multipliers
        for i in 0..n {
            let mut acc = zero;
            for j in 0..m {
                let mul = c.mul(input[i * m + j], fixed_multipliers[i * m + j]);
                acc = c.add(acc, mul);
            }
            
            output_wires[i] = acc;
        }

        output_wires
    }

    pub fn n_gates(&self) -> usize {
        self.c.nodes.len()
    }
}

pub fn ntt_gadget(c: &mut CircuitDAG<F, K>, vector: &mut Vec<Wire>, omega_pows: &Vec<Wire>, n: usize) {
    assert!(n.is_power_of_two());

    // bit rev perm, note this does not add gates
    let bits = (n as u64).ilog2() as u32; 
    for i in 0..n {
        let j = bit_reverse(i, bits);
        if i < j { vector.swap(i, j); }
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
    n: usize
) {
    assert!(vector.len().is_power_of_two());

    // ntt w/ inverse omega
    ntt_gadget(c, vector, omega_inv_pows, n);

    // scale
    for i in 0..n {
        vector[i] = c.mul(vector[i], n_inv);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{field::field::Field, circuits::swifft::reference::{M, N, OMEGA_2N, OMEGA_N, swifft}, compiler::circuit::circuit_satisfiability_check};
    use rand::{rngs::StdRng, SeedableRng};

    type F = Fp257;

    // these values will depend on the instantiation
    fn fixed_multipliers(rng: &mut StdRng) -> Vec<F> {
        (0..(M*N)).map(|_| F::random(rng)).collect::<Vec<F>>()
    }

    // builds swifft circuit on the given inputs, returns circuit satisfiability
    fn swifft_circuit_satisfiability_check(input: Vec<F>, output: Vec<F>, fixed_multipliers: Vec<F>) -> bool {
        let mut swifft = SWIFFT::new(input, output, fixed_multipliers, N, M, OMEGA_N, OMEGA_2N);
        circuit_satisfiability_check(&swifft.compile())
    }

    #[test]
    fn test_swifft_valid_circuit() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // inputs
        let boolean_input: Vec<F> = (0..(N * M)).map(|i| if i % 2 == 0 { F::ONE } else { F::ZERO } ).collect();
        let fixed_multipliers = fixed_multipliers(&mut rng);
        let output = swifft(&boolean_input, &fixed_multipliers);

        assert!(swifft_circuit_satisfiability_check(boolean_input, output, fixed_multipliers));
    }

    #[test]
    fn test_invalid_swifft_output_fails() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // inputs
        let fixed_multipliers = fixed_multipliers(&mut rng);
        let boolean_input: Vec<F> = (0..(N * M)).map(|i| if i % 2 == 0 { F::ONE } else { F::ZERO } ).collect();
        let invalid_output: Vec<F> = (0..N).map(|_| F::random(&mut rng)).collect();

        assert!(!swifft_circuit_satisfiability_check(boolean_input, invalid_output, fixed_multipliers));
    }

    #[test]
    fn test_invalid_boolean_input_fails() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // inputs
        let fixed_multipliers = fixed_multipliers(&mut rng);

        let true_boolean_input: Vec<F> = (0..(N * M)).map(|i| if i % 2 == 0 { F::ONE } else { F::ZERO } ).collect();
        let false_boolean_input: Vec<F> = (0..(N * M)).map(|i| if i % 2 == 0 { F::ZERO } else { F::ONE } ).collect();

        let valid_output: Vec<F> = swifft(&true_boolean_input, &fixed_multipliers);

        assert!(!swifft_circuit_satisfiability_check(false_boolean_input, valid_output, fixed_multipliers));
    }

    #[test]
    fn test_non_boolean_input_fails() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // inputs
        let fixed_multipliers = fixed_multipliers(&mut rng);
        let non_bool_input: Vec<F> = (0..(N * M)).map(|_| F::random(&mut rng)).collect();
        let output = swifft(&non_bool_input, &fixed_multipliers);

        assert!(!swifft_circuit_satisfiability_check(non_bool_input, output, fixed_multipliers));
    }
}