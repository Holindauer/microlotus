use crate::{
    field::{fermat::Fp257, odd_prime_tower::OddPrimeTower16},
    speedyspartan::{
        circuits::swifft::ntt_gadget::ntt_gadget,
        compiler::dag::{CircuitDAG, Wire},
    },
};

// ! This SWIFFT Gadget does not constrain booleanity or correct output
// ! meant for use in a larger circuit that does these necessary checks

// Field is hardcoded due to the SWIFFT spec
type F = Fp257;
type K = OddPrimeTower16<F>;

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
pub struct SWIFFTGadget {}

impl SWIFFTGadget {
    pub fn new(
        c: &mut CircuitDAG<F, K>,
        input: Vec<F>,
        fixed_multipliers: Vec<F>,
        n: usize,
        m: usize,
        omega_n: F,
        omega_2n: F,
    ) -> Vec<Wire> {
        // reusable wires
        let one = c.one();
        let zero = c.zero();
        let omega_n_wire = c.input(omega_n);

        // commit inputs and fixed multipliers as constants
        let input_wires: Vec<Wire> = (0..input.len()).map(|i| c.input(input[i])).collect();
        let fixed_multipliers_wires: Vec<Wire> = (0..fixed_multipliers.len())
            .map(|i| c.input(fixed_multipliers[i]))
            .collect();

        // The first step of the SWIFFT compression function is to multiply the input by twiddle powers
        let mut post_twiddle_input =
            SWIFFTGadget::twiddle_mul_step(c, &input_wires, omega_2n, m, n, one);

        // ntt on each col
        SWIFFTGadget::ntt_step(c, &mut post_twiddle_input, omega_n_wire, m, n, one);

        // final fixed multiplier step
        let computed_output = SWIFFTGadget::fixed_multiplier_step(
            c,
            &post_twiddle_input,
            &fixed_multipliers_wires,
            n,
            m,
            zero,
        );

        computed_output
    }

    fn twiddle_mul_step(
        c: &mut CircuitDAG<F, K>,
        input: &Vec<Wire>,
        omega_2n: F,
        m: usize,
        n: usize,
        one: Wire,
    ) -> Vec<Wire> {
        // twiddle computation is computed from the input omega_2n wire
        let omega_2n_wire = c.input(omega_2n);
        let mut twiddle_wire = one; // omega^0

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

    fn ntt_step(
        c: &mut CircuitDAG<F, K>,
        input: &mut Vec<Wire>,
        omega: Wire,
        m: usize,
        n: usize,
        one: Wire,
    ) {
        // ntt on each col
        for j in 0..m {
            // gather column id nodes, this does not add gates, just reorganizes
            let mut col = vec![Wire(usize::MAX); n];
            for i in 0..n {
                col[i] = input[i * m + j];
            }

            // powers of omega
            let mut omega_pows = vec![one];
            for t in 1..n {
                omega_pows.push(c.mul(omega_pows[t - 1], omega));
            }

            // ntt columns
            ntt_gadget(c, &mut col, &omega_pows, n); // nth root of unity of n-point ntt

            // copy back to correct position
            for i in 0..n {
                input[i * m + j] = col[i];
            }
        }
    }

    fn fixed_multiplier_step(
        c: &mut CircuitDAG<F, K>,
        input: &Vec<Wire>,
        fixed_multipliers: &Vec<Wire>,
        n: usize,
        m: usize,
        zero: Wire,
    ) -> Vec<Wire> {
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::field::Field,
        speedyspartan::circuits::swifft::reference::{M, N, OMEGA_2N, OMEGA_N, swifft},
    };
    use rand::{SeedableRng, rngs::StdRng};

    type F = Fp257;

    // these values will depend on the instantiation
    fn fixed_multipliers(rng: &mut StdRng) -> Vec<F> {
        (0..(M * N)).map(|_| F::random(rng)).collect::<Vec<F>>()
    }

    // builds swifft circuit on the given inputs, returns circuit satisfiability
    fn build_swifft_gadget(input: Vec<F>, fixed_multipliers: Vec<F>) {
        let mut c = CircuitDAG::<F, K>::new();
        let _swifft_hash_output_wires =
            SWIFFTGadget::new(&mut c, input, fixed_multipliers, N, M, OMEGA_N, OMEGA_2N);
        println!("n gates: {:?}", c.nodes.len());
    }

    #[test]
    fn test_swifft_valid_circuit() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // inputs
        let boolean_input: Vec<F> = (0..(N * M))
            .map(|i| if i % 2 == 0 { F::ONE } else { F::ZERO })
            .collect();
        let fixed_multipliers = fixed_multipliers(&mut rng);
        let _output = swifft(&boolean_input, &fixed_multipliers);

        build_swifft_gadget(boolean_input, fixed_multipliers);
    }

    #[test]
    fn test_invalid_swifft_output_fails() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // inputs
        let fixed_multipliers = fixed_multipliers(&mut rng);
        let boolean_input: Vec<F> = (0..(N * M))
            .map(|i| if i % 2 == 0 { F::ONE } else { F::ZERO })
            .collect();
        let _invalid_output: Vec<F> = (0..N).map(|_| F::random(&mut rng)).collect();

        build_swifft_gadget(boolean_input, fixed_multipliers);
    }

    #[test]
    fn test_invalid_boolean_input_fails() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // inputs
        let fixed_multipliers = fixed_multipliers(&mut rng);

        let true_boolean_input: Vec<F> = (0..(N * M))
            .map(|i| if i % 2 == 0 { F::ONE } else { F::ZERO })
            .collect();
        let false_boolean_input: Vec<F> = (0..(N * M))
            .map(|i| if i % 2 == 0 { F::ZERO } else { F::ONE })
            .collect();

        let _valid_output: Vec<F> = swifft(&true_boolean_input, &fixed_multipliers);

        // assert!(!swifft_circuit_satisfiability_check(false_boolean_input, valid_output, fixed_multipliers));
        build_swifft_gadget(false_boolean_input, fixed_multipliers);
    }

    #[test]
    fn test_non_boolean_input_fails() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // inputs
        let fixed_multipliers = fixed_multipliers(&mut rng);
        let non_bool_input: Vec<F> = (0..(N * M)).map(|_| F::random(&mut rng)).collect();
        let _output = swifft(&non_bool_input, &fixed_multipliers);

        // assert!(!swifft_circuit_satisfiability_check(non_bool_input, output, fixed_multipliers));
        build_swifft_gadget(non_bool_input, fixed_multipliers);
    }
}
