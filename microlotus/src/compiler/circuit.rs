use crate::{field::{extension_field::ExtensionField, field::Field}, compiler::gate::{Gate, Op}};
use rand::{rngs::StdRng, SeedableRng};
use std::marker::PhantomData;

/// QAP arithmetic circuit arithmetized over the subfield F.
/// f(x) = (1 - ~q_m(x)) * (~z_A(x) + ~z_B(x) - ~z_C(x)) + ~q_m(x) * ( ~z_A(x) * ~z_B(x) - ~z_C(x) )
#[derive(Debug, Clone)]
#[allow(non_snake_case)]
pub struct Circuit<F: Field, K: ExtensionField<F> + Field> {
    pub z: Vec<F>,
    pub A: Vec<Vec<F>>,
    pub B: Vec<Vec<F>>,
    pub C: Vec<Vec<F>>,
    pub q_m: Vec<F>,
    pub gates: Vec<Gate<F>>,
    pub raw_addresses_A: Vec<usize>,
    pub raw_addresses_B: Vec<usize>,
    pub raw_addresses_C: Vec<usize>,
    _phantom: PhantomData<K>,
}

impl<F: Field, K: ExtensionField<F> + Field> Circuit<F, K> {
    #[allow(non_snake_case)]
    pub fn new(gates: Vec<Gate<F>>) -> Self {
        assert!(!gates.is_empty(), "gates must be non-empty");
        assert!(gates.len().is_power_of_two());

        match gates[0].op {
            Op::IO => {
                let v = gates[0].value.expect("first IO gate must have a value");
                assert!(v == F::ONE, "first gate must be IO(1) to supply the ONE wire");
            }
            _ => panic!("first gate must be IO(1) to supply the ONE wire"),
        }
        let one_idx = 0usize;

        let m = gates.len();
        let n = m; 

        let mut A = vec![vec![F::ZERO; n]; m];
        let mut B = vec![vec![F::ZERO; n]; m];
        let mut C = vec![vec![F::ZERO; n]; m];
        let mut q_m = vec![F::ZERO; m];

        let mut raw_addresses_A = vec![];
        let mut raw_addresses_B = vec![];
        let mut raw_addresses_C = vec![];

        let mut z: Vec<F> = Vec::with_capacity(n);

        // Evaluate rows in order; inputs must be prior outputs
        for (i, g) in gates.iter().enumerate() {
            match g.op {
                Op::IO => {
                    let val = g.value.expect("IO gate must carry a value");

                    // symbolic read of constant 
                    q_m[i] = F::ONE;
                    A[i][i] = F::ONE;
                    B[i][one_idx] = F::ONE;
                    C[i][i] = F::ONE;
                    z.push(val);

                    // raw addresses
                    raw_addresses_A.push(i);
                    raw_addresses_B.push(one_idx);
                    raw_addresses_C.push(i);
                }
                Op::Add => {
                    let l = g.left_address.expect("Add gate missing left_address");
                    let r = g.right_address.expect("Add gate missing right_address");

                    assert!(l < z.len() && r < z.len(), "Add inputs must be prior outputs");

                    // (1 - 0) * (z[l] + z[r] - z[i]]) == 0
                    q_m[i] = F::ZERO;
                    A[i][l] = F::ONE;
                    B[i][r] = F::ONE;
                    C[i][i] = F::ONE;
                    
                    raw_addresses_A.push(l);
                    raw_addresses_B.push(r);
                    raw_addresses_C.push(i);

                    z.push(z[l] + z[r]);
                }
                Op::Sub => {
                    let l = g.left_address.expect("Sub gate missing left_address");
                    let r = g.right_address.expect("Sub gate missing right_address");
                    assert!(l < z.len() && r < z.len(), "Sub inputs must be prior outputs");
                
                    // z[i] + z[r] - z[l] = 0  =>  z[i] = z[l] - z[r]
                    // This wiring enforces subtraction by checking that the difference plus the 
                    // subtrahend is equal to the minuend.
                    q_m[i] = F::ZERO;
                    A[i][i] = F::ONE;
                    B[i][r] = F::ONE;
                    C[i][l] = F::ONE; 
                
                    raw_addresses_A.push(i);
                    raw_addresses_B.push(r);
                    raw_addresses_C.push(l);
                
                    z.push(z[l] - z[r]);
                }
                Op::Mul => {
                    let l = g.left_address.expect("Mul gate missing left_address");
                    let r = g.right_address.expect("Mul gate missing right_address");

                    assert!(l < z.len() && r < z.len(), "Mul inputs must be prior outputs");

                    q_m[i]  = F::ONE;
                    A[i][l] = F::ONE;
                    B[i][r] = F::ONE;
                    C[i][i] = F::ONE;

                    raw_addresses_A.push(l);
                    raw_addresses_B.push(r);
                    raw_addresses_C.push(i);

                    z.push(z[l] * z[r]);
                },
                Op::AssertEqWireConst => {
                    let source_address = g.left_address.expect("Output gate missing left_address");
                    let value = g.value.expect("Output gate missing value");
                    assert!(source_address < z.len(), "Assert source address must be prior output");

                    // Assert gate is a symbolic assertion that the value at an address is equivalent 
                    //to a provided value. It does this by checking that q_m * (z[source_address] * 1 - value) == 0
                    // the value is pushed to the witness as a constant. This way the C matrix is able to access 
                    // the value as the supposed output value. The A, B, q_m matrices are wired as a multiplication
                    // of the source address w/ 1. This way, if the value multiplied by 1 is not equal to the provided 
                    // value, the constraint will fail
                    // A potential optimization here is to provide the ability to reference a past value in the 
                    // witness for the assert, rather than appending a new constant.
                    q_m[i] = F::ONE;
                    A[i][source_address] = F::ONE;
                    B[i][one_idx] = F::ONE;
                    C[i][i] = F::ONE;

                    raw_addresses_A.push(source_address);
                    raw_addresses_B.push(one_idx);
                    raw_addresses_C.push(i);

                    z.push(value);
                }
                Op::AssertEqWireWire => {
                    let left_address = g.left_address.expect("Output gate missing left_address");
                    let right_address = g.right_address.expect("Output gate missing right_address");
                    assert!(left_address < z.len() && right_address < z.len(), "wires must reference prior outputs");

                    // Assert gate is a symbolic assertion that the value at an address is equivalent 
                    // to a provided value. It does this by checking that q_m * (z[source_address] * 1 - value) == 0
                    // the value is pushed to the witness as a constant. This way the C matrix is able to access 
                    // the value as the supposed output value. The A, B, q_m matrices are wired as a multiplication
                    // of the source address w/ 1. This way, if the value multiplied by 1 is not equal to the provided 
                    // value, the constraint will fail
                    q_m[i] = F::ONE;
                    A[i][left_address] = F::ONE;
                    B[i][one_idx] = F::ONE;
                    C[i][right_address] = F::ONE;

                    raw_addresses_A.push(left_address);
                    raw_addresses_B.push(one_idx);
                    raw_addresses_C.push(right_address);
                }
            }
        }

        Self { z, A, B, C, q_m, gates, raw_addresses_A, raw_addresses_B, raw_addresses_C, _phantom: PhantomData }
    }
}

/// performs a full evaluation of circuit matrices across rows. This is the correct way
/// to check circuit satisfiability, because each matrix incurrs O(mxn) time for the 
/// matrix vector product w/ the z vector. This version will signal an invalid circuit
/// if the circuit matrices themselves do not satisfy the specified computaiton, including
/// if the matrices are not one hot. If the matrices are trusted to be one hot, it is 
/// preferable as a sanity check to use the circuit_satisfiability_check_fast function,
/// which will directly index the raw address of each matrix element.
#[allow(non_snake_case)]
pub fn circuit_satisfiability_check_slow<F: Field, K: ExtensionField<F>>(
    c: &Circuit<F, K>
) -> bool {
    let (m, n) = (c.A.len(), c.z.len());
    for i in 0..m {
        let (mut az, mut bz, mut cz) = (F::ZERO, F::ZERO, F::ZERO);
        for j in 0..n {
            az += c.A[i][j] * c.z[j];
            bz += c.B[i][j] * c.z[j];
            cz += c.C[i][j] * c.z[j];
        }
        let out = (F::ONE - c.q_m[i]) * (az + bz - cz) + c.q_m[i] * (az * bz - cz);
        if out != F::ZERO { return false; }
    }
    true
}

/// Fast version of circuit satisfiability check that does not check booleanity.
/// Only use this function if the boleanity of M matrices is trusted.
#[allow(non_snake_case)]
pub fn circuit_satisfiability_check_fast<F: Field, K: ExtensionField<F> + Field>(c: &Circuit<F, K>) -> bool {
    let m = c.A.len();
    for i in 0..m {
        let out = 
            (F::ONE - c.q_m[i]) * (c.z[c.raw_addresses_A[i]] + c.z[c.raw_addresses_B[i]] - c.z[c.raw_addresses_C[i]]) +  // add constraint
            c.q_m[i] * (c.z[c.raw_addresses_A[i]] * c.z[c.raw_addresses_B[i]] - c.z[c.raw_addresses_C[i]]);              // mul constraint
        if out != F::ZERO { return false; }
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
        Gate::<F>::io(g0),   // g0
        Gate::<F>::io(g1),   // g1
        Gate::<F>::io(g2),   // g2
        Gate::<F>::io(g3),   // g3
        Gate::<F>::sub(1, 2),   // g4
        Gate::<F>::mul(3, 0),   // g5
        Gate::<F>::add(4, 5),   // g6
        Gate::<F>::add(6, 1),   // g7
        Gate::<F>::mul(7, 2),   // g8
        Gate::<F>::add(8, 1),   // g9
        Gate::<F>::mul(9, 0),   // g10
        Gate::<F>::add(10, 3),  // g11
        Gate::<F>::mul(11, 4),  // g12
        Gate::<F>::add(12, 1),  // g13
        Gate::<F>::mul(13, 0),  // g14
        Gate::<F>::assert_eq_wire_const(14, g14), // g15
    ];

    assert!(gates.len().is_power_of_two());

    let circuit = Circuit::new(gates);

    assert!(circuit.A.len().is_power_of_two());
    assert!(circuit.z.len().is_power_of_two());

    circuit
}

pub fn example_circuit_log_k<F: Field, K: ExtensionField<F> + Field>(log_k: usize) -> Circuit<F, K> {
    let total_gates = 1usize << log_k; // 2^log_k
    let num_add_gates = total_gates - 2; // total_gates - 1 IO - 1 assert
    
    let g0 = F::ONE;
    let mut gates = vec![Gate::<F>::io(g0)];
    let mut final_val = g0;

    for i in 0..num_add_gates {
        gates.push(Gate::<F>::add(i, i));
        final_val = final_val + final_val;
    }

    gates.push(Gate::<F>::assert_eq_wire_const(num_add_gates, final_val));
    Circuit::new(gates)
}

pub fn example_circuit_log_k_4_valid<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
    let c = example_circuit_log_k_4::<F, K>();
    assert!(circuit_satisfiability_check_fast(&c));
    c
}

pub fn example_circuit_log_k_4_invalid<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
    let mut c = example_circuit_log_k_4::<F, K>();
    c.z[1] = F::ZERO; // corrupt an IO gate
    assert!(!circuit_satisfiability_check_fast(&c));
    c
}

pub fn example_circuit_log_k_valid<F: Field, K: ExtensionField<F> + Field>(log_k: usize) -> Circuit<F, K> {
    let c = example_circuit_log_k::<F, K>(log_k);
    assert!(circuit_satisfiability_check_fast(&c));
    c
}

pub fn example_circuit_log_k_invalid<F: Field, K: ExtensionField<F> + Field>(log_k: usize) -> Circuit<F, K> {
    let mut c = example_circuit_log_k::<F, K>(log_k);
    c.z[1] = F::ZERO; // corrupt an IO gate
    assert!(!circuit_satisfiability_check_fast(&c));
    c
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{fermat::FermatPrimeField, fermat_tower::FermatTower};

    type F = FermatPrimeField;
    type K = FermatTower<FermatPrimeField>;

    #[test] 
    fn test_assert_eq_wire_wire_gate() {
        let mut rng = StdRng::seed_from_u64(0);

        let gates: Vec<Gate<F>> = vec![
            Gate::<F>::io(F::ONE), 
            Gate::<F>::io(F::random(&mut rng)), 
            Gate::<F>::io(F::random(&mut rng)), 
            Gate::<F>::io(F::random(&mut rng)), 
            Gate::<F>::assert_eq_wire_wire(0, 0), 
            Gate::<F>::assert_eq_wire_wire(1, 1), 
            Gate::<F>::assert_eq_wire_wire(2, 2), 
            Gate::<F>::assert_eq_wire_wire(3, 3), 
        ];
    
        assert!(gates.len().is_power_of_two());
    
        let circuit = Circuit::<F, K>::new(gates);
        
        assert!(circuit.A.len().is_power_of_two());
        assert!(circuit.z.len().is_power_of_two());
    }

    #[test]
    fn test_example_circuit_log_k_4_valid() {
        let c = example_circuit_log_k_4_valid::<F, K>();
        assert_eq!(c.z.len().ilog2() as usize, 4, "log_k ne 4");
    }

    #[test]
    fn test_example_circuit_log_k_4_invalid() {
        let c = example_circuit_log_k_4_invalid::<F, K>();
        assert_eq!(c.A[0].len().ilog2() as usize, 4, "log_k ne 4");
    }

    #[test]
    fn test_example_circuit_various_log_k_valid() {
        for i in 4..=8 {
            let c = example_circuit_log_k_valid::<F, K>(i);
            assert_eq!(c.A[0].len().ilog2() as usize, i, "log_k ne {}", i);
        }
    }

    #[test]
    fn test_example_circuit_various_log_k_invalid() {
        for i in 4..=8 {
            let c = example_circuit_log_k_invalid::<F, K>(i);
            assert_eq!(c.A[0].len().ilog2() as usize, i, "log_k ne {}", i);
        }
    }

    #[test]
    fn test_all_rows_one_hot() {
        let c = example_circuit_log_k_4::<F, K>();
        for i in 0..c.A.len() {
            let cnt = |row: &Vec<F>| row.iter().filter(|&&x| x == F::ONE).count();
            assert_eq!(cnt(&c.A[i]), 1);
            assert_eq!(cnt(&c.B[i]), 1);
            assert_eq!(cnt(&c.C[i]), 1);
        }
    }
}
