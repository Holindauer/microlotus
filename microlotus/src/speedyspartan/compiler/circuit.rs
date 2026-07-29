use crate::{
    field::{extension_field::ExtensionField, field::Field},
    speedyspartan::compiler::{dag::Wire, gate::Gate},
};
use rand::{SeedableRng, rngs::StdRng};
use std::marker::PhantomData;

/// QAP arithmetic circuit arithmetized over the subfield F.
/// f(x) = (1 - ~q_m(x)) * (~z_A(x) + ~z_B(x) - ~z_C(x) + ~delta(x)) + ~q_m(x) * ( ~z_A(x) * ~z_B(x) - ~z_C(x) )
///
/// `constraint_delta[i]` is a verifier-known constant offset on addition rows, used to bind
/// fixed constants and public inputs: z_A + z_B - z_C + delta = 0.
#[derive(Debug, Clone)]
#[allow(non_snake_case)]
pub struct Circuit<F: Field, K: ExtensionField<F> + Field> {
    pub z: Vec<F>,
    pub q_m: Vec<F>,
    pub constraint_delta: Vec<F>,
    /// Public IO wires `(wire_index, expected_value)` bound into the constraint system and
    /// circuit-instance digest. Wire 0 (the constant-one wire) is excluded.
    pub public_inputs: Vec<(usize, F)>,
    pub gates: Vec<Gate<F>>,
    pub raw_addresses_A: Vec<usize>,
    pub raw_addresses_B: Vec<usize>,
    pub raw_addresses_C: Vec<usize>,
    pub n: usize,
    pub m: usize,
    _phantom: PhantomData<K>,
}

impl<F: Field, K: ExtensionField<F> + Field> Circuit<F, K> {
    #[allow(non_snake_case)]
    pub fn new(mut gates: Vec<Gate<F>>) -> Self {
        assert!(!gates.is_empty(), "gates must be non-empty");

        // Expand AssertEqWireConst into a constant bind plus an optional wire equality row.
        let mut expanded_gates = Vec::with_capacity(gates.len());
        for g in gates {
            match &g {
                Gate::AssertEqWireConst { wire, addr, value } => {
                    expanded_gates.push(Gate::AssertEqWireConst {
                        wire: *wire,
                        addr: *addr,
                        value: *value,
                    });
                    if wire != addr {
                        expanded_gates.push(Gate::assert_eq_wire_wire(*wire, *addr));
                    }
                }
                _ => expanded_gates.push(g),
            }
        }
        gates = expanded_gates;
        Self::pad_gates_to_next_power_of_two(&mut gates);

        // determine the number of gates that contribute to witness/io
        let mut max_wire: isize = -1;
        for g in &gates {
            match g {
                // Each of these gates contributes an element to the witness/io vector z.
                // Because we can make assert gates that do not contribute to z, z index
                // references will monotonically increase across cycles, but they will
                // potentially skip indices. Because of this, we can determine the size of
                // z by gathering the maximum index referenced by any gate in the circuit.
                Gate::IO { wire, .. }
                | Gate::Add { wire, .. }
                | Gate::Sub { wire, .. }
                | Gate::Mul { wire, .. }
                | Gate::AssertEqWireConst { wire, .. } => {
                    if *wire as isize > max_wire {
                        max_wire = *wire as isize;
                    }
                }
                _ => {}
            }
        }
        let n = (max_wire + 1).max(0) as usize;
        let m = gates.len();

        let mut q_m = vec![F::ZERO; m];
        let mut constraint_delta = vec![F::ZERO; m];
        let mut public_inputs = Vec::new();
        let mut z = vec![F::ZERO; n];
        let mut raw_addresses_A = Vec::with_capacity(m);
        let mut raw_addresses_B = Vec::with_capacity(m);
        let mut raw_addresses_C = Vec::with_capacity(m);

        /// Bind `z[wire] = value` via an addition row: z[wire] + z[0] - z[0] + delta = 0.
        fn bind_wire_constant<F: Field>(
            q_m: &mut [F],
            constraint_delta: &mut [F],
            raw_addresses_A: &mut Vec<usize>,
            raw_addresses_B: &mut Vec<usize>,
            raw_addresses_C: &mut Vec<usize>,
            row: usize,
            wire: usize,
            value: F,
        ) {
            q_m[row] = F::ZERO;
            constraint_delta[row] = F::ZERO - value;
            raw_addresses_A.push(wire);
            raw_addresses_B.push(0);
            raw_addresses_C.push(0);
        }

        for (i, g) in gates.iter().enumerate() {
            // handle first gate separately for symbolic execution of assert gates
            if i == 0 {
                match g {
                    Gate::IO { wire, value } => {
                        // The first gate must be IO(ONE): force z[0] = 1.
                        assert_eq!(*wire, 0);
                        assert_eq!(*value, F::ONE);

                        bind_wire_constant(
                            &mut q_m,
                            &mut constraint_delta,
                            &mut raw_addresses_A,
                            &mut raw_addresses_B,
                            &mut raw_addresses_C,
                            i,
                            *wire,
                            F::ONE,
                        );
                        z[*wire] = *value;
                    }
                    _ => panic!("first gate must be IO(ONE)"),
                }
                continue;
            }
            match g {
                // Public input: declared value is part of the statement and enforced by delta.
                Gate::IO { wire, value } => {
                    bind_wire_constant(
                        &mut q_m,
                        &mut constraint_delta,
                        &mut raw_addresses_A,
                        &mut raw_addresses_B,
                        &mut raw_addresses_C,
                        i,
                        *wire,
                        *value,
                    );
                    z[*wire] = *value;
                    public_inputs.push((*wire, *value));
                }
                // Constraint: 0 * (z[l] * z[r] - z[wire]) + (1 - 0) * (z[l] + z[r] - z[wire]) = 0
                Gate::Add { wire, l, r } => {
                    q_m[i] = F::ZERO;
                    z[*wire] = z[*l] + z[*r];
                    raw_addresses_A.push(*l);
                    raw_addresses_B.push(*r);
                    raw_addresses_C.push(*wire);
                }
                Gate::Sub { wire, l, r } => {
                    q_m[i] = F::ZERO;
                    z[*wire] = z[*l] - z[*r];
                    raw_addresses_A.push(*wire);
                    raw_addresses_B.push(*r);
                    raw_addresses_C.push(*l);
                }
                Gate::Mul { wire, l, r } => {
                    q_m[i] = F::ONE;
                    z[*wire] = z[*l] * z[*r];
                    raw_addresses_A.push(*l);
                    raw_addresses_B.push(*r);
                    raw_addresses_C.push(*wire);
                }
                // Enforce z[addr] = value (and z[wire] = z[addr] via an extra row when wire != addr).
                Gate::AssertEqWireConst { wire, addr, value } => {
                    bind_wire_constant(
                        &mut q_m,
                        &mut constraint_delta,
                        &mut raw_addresses_A,
                        &mut raw_addresses_B,
                        &mut raw_addresses_C,
                        i,
                        *addr,
                        *value,
                    );
                    z[*wire] = *value;
                    z[*addr] = *value;
                }
                Gate::AssertEqWireWire { l, r } => {
                    q_m[i] = F::ONE;
                    raw_addresses_A.push(*l);
                    raw_addresses_B.push(0);
                    raw_addresses_C.push(*r);
                }
            }
        }

        Self {
            z,
            q_m,
            constraint_delta,
            public_inputs,
            gates,
            raw_addresses_A,
            raw_addresses_B,
            raw_addresses_C,
            n,
            m,
            _phantom: PhantomData,
        }
    }

    /// extends z vector and A, B, C matrix rows to next power of two
    pub fn pad_witness_to_next_power_of_two(&mut self) {
        let n = self.z.len();
        let n_padded = n.next_power_of_two();

        if n == n_padded {
            return;
        }

        // Pad witness vector z
        self.z.resize(n_padded, F::ZERO);
        self.n = n_padded;
    }

    /// extends number of gates to the next power of two by adding
    /// dummy adding non witness contributing assert gates
    pub fn pad_gates_to_next_power_of_two(gates: &mut Vec<Gate<F>>) {
        let mut n_gates = gates.len();
        let target_n_gates = n_gates.next_power_of_two();

        if n_gates == target_n_gates {
            return;
        }

        let one_wire = Wire(0); // the 0'th wire is always one
        while n_gates < target_n_gates {
            // this wont add witness values
            gates.push(Gate::<F>::assert_eq_wire_wire(one_wire.0, one_wire.0));
            n_gates += 1;
        }
    }
}

/// Checks circuit satisfiability by checking all constraints eval to zero.
/// Does not instantiate full dense one hot matrices.
#[allow(non_snake_case)]
pub fn circuit_satisfiability_check<F: Field, K: ExtensionField<F> + Field>(
    c: &Circuit<F, K>,
) -> bool {
    for i in 0..c.m {
        let out = (F::ONE - c.q_m[i])
            * (c.z[c.raw_addresses_A[i]] + c.z[c.raw_addresses_B[i]] - c.z[c.raw_addresses_C[i]]
                + c.constraint_delta[i])
            + c.q_m[i]
                * (c.z[c.raw_addresses_A[i]] * c.z[c.raw_addresses_B[i]]
                    - c.z[c.raw_addresses_C[i]]);
        if out != F::ZERO {
            return false;
        }
    }
    true
}

pub fn example_circuit_log_k_4<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
    let mut rng = StdRng::seed_from_u64(0);

    let g0 = F::ONE;
    let g1 = F::random(&mut rng);
    let g2 = F::random(&mut rng);
    let g3 = F::random(&mut rng);
    let g4 = g1 - g2;
    let g5 = g3 * g0;
    let g6 = g4 + g5;
    let g7 = g6 + g1;
    let g8 = g7 * g2;
    let g9 = g8 + g1;
    let g10 = g9 * g0;
    let g11 = g10 + g3;
    let g12 = g11 * g4;
    let g13 = g12 + g1;
    let g14 = g13 * g0;

    // note: first IO gate must be fixed at 1 to enable symbolic execution of constant gates
    let gates: Vec<Gate<F>> = vec![
        Gate::<F>::io_with_out(0, g0),                // g0
        Gate::<F>::io_with_out(1, g1),                // g1
        Gate::<F>::io_with_out(2, g2),                // g2
        Gate::<F>::io_with_out(3, g3),                // g3
        Gate::<F>::sub_with_out(4, 1, 2),             // g4
        Gate::<F>::mul_with_out(5, 3, 0),             // g5
        Gate::<F>::add_with_out(6, 4, 5),             // g6
        Gate::<F>::add_with_out(7, 6, 1),             // g7
        Gate::<F>::mul_with_out(8, 7, 2),             // g8
        Gate::<F>::add_with_out(9, 8, 1),             // g9
        Gate::<F>::mul_with_out(10, 9, 0),            // g10
        Gate::<F>::add_with_out(11, 10, 3),           // g11
        Gate::<F>::mul_with_out(12, 11, 4),           // g12
        Gate::<F>::add_with_out(13, 12, 1),           // g13
        Gate::<F>::mul_with_out(14, 13, 0),           // g14
        Gate::<F>::assert_eq_wire_const(15, 14, g14), // g15
    ];

    assert!(gates.len().is_power_of_two());

    let circuit = Circuit::new(gates);

    assert!(circuit.gates.len().is_power_of_two());

    circuit
}

pub fn example_circuit_log_k<F: Field, K: ExtensionField<F> + Field>(
    log_k: usize,
) -> Circuit<F, K> {
    let total_gates = 1usize << log_k; // 2^log_k
    let num_add_gates = total_gates - 2; // total_gates - 1 IO - 1 assert

    let g0 = F::ONE;
    let mut gates = vec![Gate::<F>::io_with_out(0, g0)];
    let mut final_val = g0;
    let mut out_idx = 1;

    // use both mul and add gates
    for i in 0..num_add_gates {
        match i % 2 {
            0 => {
                gates.push(Gate::<F>::add_with_out(out_idx, out_idx - 1, out_idx - 1));
                final_val = final_val + final_val;
            }
            1 => {
                gates.push(Gate::<F>::mul_with_out(out_idx, out_idx - 1, out_idx - 1));
                final_val = final_val * final_val;
            }
            _ => unreachable!(),
        }

        out_idx += 1;
    }

    gates.push(Gate::<F>::assert_eq_wire_const(
        out_idx,
        out_idx - 1,
        final_val,
    ));

    Circuit::new(gates)
}

pub fn example_circuit_log_k_valid<F: Field, K: ExtensionField<F> + Field>(
    log_k: usize,
) -> Circuit<F, K> {
    let c = example_circuit_log_k::<F, K>(log_k);
    assert!(circuit_satisfiability_check(&c));
    c
}

pub fn example_circuit_log_k_invalid<F: Field, K: ExtensionField<F> + Field>(
    log_k: usize,
) -> Circuit<F, K> {
    let mut c = example_circuit_log_k::<F, K>(log_k);
    c.z[1] = F::ZERO; // corrupt an IO gate
    assert!(!circuit_satisfiability_check(&c));
    c
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{fermat::Fp257, trinomial_tower::TrinomialTower16};

    type F = Fp257;
    type K = TrinomialTower16<Fp257>;

    #[test]
    fn test_assert_eq_wire_wire_gate() {
        let mut rng = StdRng::seed_from_u64(0);

        let gates: Vec<Gate<F>> = vec![
            Gate::<F>::io_with_out(0, F::ONE),
            Gate::<F>::io_with_out(1, F::random(&mut rng)),
            Gate::<F>::io_with_out(2, F::random(&mut rng)),
            Gate::<F>::io_with_out(3, F::random(&mut rng)),
            Gate::<F>::assert_eq_wire_wire(0, 0),
            Gate::<F>::assert_eq_wire_wire(1, 1),
            Gate::<F>::assert_eq_wire_wire(2, 2),
            Gate::<F>::assert_eq_wire_wire(3, 3),
        ];

        assert!(gates.len().is_power_of_two());

        let circuit = Circuit::<F, K>::new(gates);

        assert!(circuit_satisfiability_check(&circuit));
    }

    #[test]
    fn test_example_circuit_various_log_k_valid() {
        for i in 4..=8 {
            let _ = example_circuit_log_k_valid::<F, K>(i);
        }
    }

    #[test]
    fn test_example_circuit_various_log_k_invalid() {
        for i in 4..=8 {
            let _ = example_circuit_log_k_invalid::<F, K>(i);
        }
    }
}
