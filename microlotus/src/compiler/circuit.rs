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
                Op::Assert => {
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
            }
        }

        assert_eq!(z.len(), n, "z length must equal number of gates");

        Self { z, A, B, C, q_m, gates, raw_addresses_A, raw_addresses_B, raw_addresses_C, _phantom: PhantomData }
    }
}

#[allow(non_snake_case)]
pub fn circuit_satisfiability_check<F: Field>(
    A: &Vec<Vec<F>>,
    B: &Vec<Vec<F>>,
    C: &Vec<Vec<F>>,
    z: &Vec<F>,
    q_m: &Vec<F>,
) -> bool {
    let m = A.len();
    let n = z.len();
    for i in 0..m {
        let (mut az, mut bz, mut cz) = (F::ZERO, F::ZERO, F::ZERO);
        for j in 0..n {
            az += A[i][j] * z[j];
            bz += B[i][j] * z[j];
            cz += C[i][j] * z[j];
        }
        let out = (F::ONE - q_m[i]) * (az + bz - cz) + q_m[i] * (az * bz - cz);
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
        Gate::<F>::assert(14, g14), // g15
    ];

    assert!(gates.len().is_power_of_two());

    let circuit = Circuit::new(gates);

    assert!(circuit.A.len().is_power_of_two());
    assert!(circuit.z.len().is_power_of_two());

    circuit
}

pub fn example_circuit_log_k_6<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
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

    let g15 = g14 + g14;
    let g16 = g15 + g15;
    let g17 = g16 + g16;
    let g18 = g17 + g17;
    let g19 = g18 + g18;
    let g20 = g19 + g19;
    let g21 = g20 + g20;
    let g22 = g21 + g21;
    let g23 = g22 + g22;
    let g24 = g23 + g23;
    let g25 = g24 + g24;
    let g26 = g25 + g25;
    let g27 = g26 + g26;
    let g28 = g27 + g27;
    let g29 = g28 + g28;
    let g30 = g29 + g29;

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
        Gate::<F>::add(14, 14), // g15
        Gate::<F>::add(15, 15), // g16
        Gate::<F>::add(16, 16), // g17
        Gate::<F>::add(17, 17), // g18
        Gate::<F>::add(18, 18), // g19
        Gate::<F>::add(19, 19), // g20
        Gate::<F>::add(20, 20), // g21
        Gate::<F>::add(21, 21), // g22
        Gate::<F>::add(22, 22), // g23
        Gate::<F>::add(23, 23), // g24
        Gate::<F>::add(24, 24), // g25
        Gate::<F>::add(25, 25), // g26
        Gate::<F>::add(26, 26), // g27
        Gate::<F>::add(27, 27), // g28
        Gate::<F>::add(28, 28), // g29
        Gate::<F>::add(29, 29), // g30
        Gate::<F>::assert(30, g30), // g31
    ];

    assert!(gates.len().is_power_of_two());

    let circuit = Circuit::new(gates);

    assert!(circuit.A.len().is_power_of_two());
    assert!(circuit.z.len().is_power_of_two());

    circuit
}

pub fn example_circuit_log_k_4_valid<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
    let c = example_circuit_log_k_4::<F, K>();
    assert!(circuit_satisfiability_check(&c.A, &c.B, &c.C, &c.z, &c.q_m));
    c
}

pub fn example_circuit_log_k_4_invalid<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
    let mut c = example_circuit_log_k_4::<F, K>();
    c.z[1] = F::ZERO; // corrupt an IO gate
    assert!(!circuit_satisfiability_check(&c.A, &c.B, &c.C, &c.z, &c.q_m));
    c
}

pub fn example_circuit_log_k_6_valid<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
    let c = example_circuit_log_k_6::<F, K>();
    assert!(circuit_satisfiability_check(&c.A, &c.B, &c.C, &c.z, &c.q_m));
    c
}
pub fn example_circuit_log_k_6_invalid<F: Field, K: ExtensionField<F> + Field>() -> Circuit<F, K> {
    let mut c = example_circuit_log_k_6::<F, K>();
    c.z[1] = F::ZERO; // corrupt an IO gate
    assert!(!circuit_satisfiability_check(&c.A, &c.B, &c.C, &c.z, &c.q_m));
    c
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{fermat::FermatPrimeField, fermat_tower::FermatTower};

    type F = FermatPrimeField;
    type K = FermatTower<FermatPrimeField>;

    #[test]
    fn test_example_circuit_log_k_4_valid() {
        let _ = example_circuit_log_k_4_valid::<F, K>();
    }

    #[test]
    fn test_example_circuit_log_k_4_invalid() {
        let _ = example_circuit_log_k_4_invalid::<F, K>();
    }

    #[test]
    fn test_example_circuit_log_k_6_valid() {
        let _ = example_circuit_log_k_6_valid::<F, K>();
    }

    #[test]
    fn test_example_circuit_log_k_6_invalid() {
        let _ = example_circuit_log_k_6_invalid::<F, K>();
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

    #[test]
    fn test_circuit_false_asserts_fail() {
        let circuit = Circuit::<F, K>::new( vec![
            Gate::<F>::io(F::ONE),   
            Gate::<F>::add(0, 0), 
            Gate::<F>::mul(1, 1),
            Gate::<F>::assert(2, F::ONE),
        ]);

        assert!(!circuit_satisfiability_check(&circuit.A, &circuit.B, &circuit.C, &circuit.z, &circuit.q_m));
    }
}
