use crate::{field::{extension_field::ExtensionField, field::Field}, compiler::{gate::Gate, dag::Wire}};
use rand::{rngs::StdRng, SeedableRng};
use std::marker::PhantomData;

/// QAP arithmetic circuit arithmetized over the subfield F.
/// f(x) = (1 - ~q_m(x)) * (~z_A(x) + ~z_B(x) - ~z_C(x)) + ~q_m(x) * ( ~z_A(x) * ~z_B(x) - ~z_C(x) )
#[derive(Debug, Clone)]
#[allow(non_snake_case)]
pub struct Circuit<F: Field, K: ExtensionField<F> + Field> {
    pub z: Vec<F>,
    // pub A: Vec<Vec<F>>,
    // pub B: Vec<Vec<F>>,
    // pub C: Vec<Vec<F>>,
    pub q_m: Vec<F>,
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
    pub fn new(gates: Vec<Gate<F>>) -> Self {
        assert!(!gates.is_empty(), "gates must be non-empty");

        // determine the number of gates that contribute to witness/io
        let mut max_wire: isize = -1;
        for g in &gates {
            match g {
                // Each of these gates contributes an element to the witness/io vector z. 
                // Because we can make assert gates that do not contribute to z, z index 
                // references will monotonically increase across cycles, but they will 
                // potentially skip indices. Because of this, we can determine the size of 
                // z by gathering the maximum index referenced by any gate in the circuit.
                Gate::IO { wire, .. } | Gate::Add { wire, .. } | Gate::Sub { wire, .. } | Gate::Mul { wire, .. } | Gate::AssertEqWireConst { wire, .. } => {
                    if *wire as isize > max_wire { max_wire = *wire as isize; }
                }
                _ => {}
            }
        }
        let n = (max_wire + 1).max(0) as usize;
        let m = gates.len();

        println!("at matrix alloc");

        // pre allocate matrices
        // let mut A = vec![vec![F::ZERO; n]; m];
        // let mut B = vec![vec![F::ZERO; n]; m];
        // let mut C = vec![vec![F::ZERO; n]; m];

        let mut q_m = vec![F::ZERO; m];
        let mut z   = vec![F::ZERO; n];

        println!("after matrix alloc");

        let mut raw_addresses_A = Vec::with_capacity(m);
        let mut raw_addresses_B = Vec::with_capacity(m);
        let mut raw_addresses_C = Vec::with_capacity(m);

        for (i, g) in gates.iter().enumerate() {

            // handle first gate seperately for synbolic execution of assert gates
            if i == 0 {
                match g {
                    Gate::IO { wire, value } => {
                        // The first gate must be IO(ONE) for symbolic execution of assert gates
                        assert_eq!(*wire, 0);
                        assert_eq!(*value, F::ONE);

                        // Constraint: 1 * (z[wire] * 1 - z[wire]) + (1 - 1) * (z[wire] * 1 - z[wire]) = 0
                        q_m[i]      = F::ONE;     // wire multiplication
                        // A[i][*wire] = F::ONE;     // A[i] gets z[wire]
                        // B[i][0]     = F::ONE;     // B[i] gets 1
                        // C[i][*wire] = F::ONE;     // C[i] gets z[wire]
                        z[*wire] = *value;        // z[wire] set to value (in this case, 1)

                        raw_addresses_A.push(*wire);
                        raw_addresses_B.push(0);
                        raw_addresses_C.push(*wire);
                    }
                    _ => {}
                }
                continue;
            }
            match g {
                // Constraint: 1 * (z[wire] * 1 - z[wire]) + (1 - 1) * (z[wire] + 1 - z[wire]) = 0
                Gate::IO { wire, value } => {
                    q_m[i]      = F::ONE;         // wire multiplication
                    // A[i][*wire] = F::ONE;         // A[i] gets z[wire]
                    // B[i][0]     = F::ONE;         // B[i] gets 1
                    // C[i][*wire] = F::ONE;         // C[i] gets z[wire]
                    z[*wire]    = *value;         // z[wire] set to value

                    raw_addresses_A.push(*wire);
                    raw_addresses_B.push(0);
                    raw_addresses_C.push(*wire);
                }
                // Constraint: 0 * (z[l] * z[r] - z[wire]) + (1 - 0) * (z[l] + z[r] - z[wire]) = 0
                Gate::Add { wire, l, r } => {
                    q_m[i]      = F::ZERO;        // wire addition
                    // A[i][*l]    = F::ONE;         // A[i] gets z[l]
                    // B[i][*r]    = F::ONE;         // B[i] gets z[r]
                    // C[i][*wire] = F::ONE;         // C[i] gets z[wire]
                    z[*wire]    = z[*l] + z[*r];  // z[wire] set to z[l] + z[r]

                    raw_addresses_A.push(*l);
                    raw_addresses_B.push(*r);
                    raw_addresses_C.push(*wire);
                }
                // Constraint: 0 * (z[wire] * z[r] - z[l]) + (1 - 0) * (z[wire] + z[r] - z[l]) = 0
                // symbolic substraction: z[wire] + z[r] = z[l] -> z[wire] = z[l] - z[r]
                Gate::Sub { wire, l, r } => {
                    q_m[i]      = F::ZERO;        // wire addition
                    // A[i][*wire] = F::ONE;         // A[i] gets z[wire]
                    // B[i][*r]    = F::ONE;         // B[i] gets z[r]
                    // C[i][*l]    = F::ONE;         // C[i] gets z[l]
                    z[*wire]    = z[*l] - z[*r];  // z[wire] set to z[l] - z[r]

                    raw_addresses_A.push(*wire);
                    raw_addresses_B.push(*r);
                    raw_addresses_C.push(*l);
                }
                // Constraint: 1 * (z[l] * z[r] - z[wire]) + (1 - 1) * (z[l] + z[r] - z[wire]) = 0
                Gate::Mul { wire, l, r } => {
                    q_m[i]      = F::ONE;         // wire multiplication
                    // A[i][*l]    = F::ONE;         // A[i] gets z[l]
                    // B[i][*r]    = F::ONE;         // B[i] gets z[r]
                    // C[i][*wire] = F::ONE;         // C[i] gets z[wire]
                    z[*wire]    = z[*l] * z[*r];  // z[wire] set to z[l] * z[r]

                    raw_addresses_A.push(*l);
                    raw_addresses_B.push(*r);
                    raw_addresses_C.push(*wire);
                }
                // Constraint: 1 * (z[addr] * 1 - z[wire]) + (1 - 1) * (z[addr] + 1 - z[wire]) = 0
                Gate::AssertEqWireConst { wire, addr, value } => {
                    q_m[i]       = F::ONE;         // wire multiplication
                    // A[i][*addr]  = F::ONE;         // A[i] gets z[addr]
                    // B[i][0]      = F::ONE;         // B[i] gets 1
                    // C[i][*wire]  = F::ONE;         // C[i] gets z[wire]
                    z[*wire]     = *value;         // z[wire] set to constant value

                    raw_addresses_A.push(*addr);
                    raw_addresses_B.push(0);
                    raw_addresses_C.push(*wire);
                }
                // Constraint: 1 * (z[l] * z[one_idx] - z[r]) + (1 - 1) * (z[l] + z[one_idx] - z[r]) = 0
                Gate::AssertEqWireWire { l, r } => {
                    q_m[i]       = F::ONE;         // wire multiplication
                    // A[i][*l]     = F::ONE;         // A[i] gets z[l]
                    // B[i][0]      = F::ONE;         // B[i] gets 1
                    // C[i][*r]     = F::ONE;         // C[i] gets z[r]

                    raw_addresses_A.push(*l);
                    raw_addresses_B.push(0);
                    raw_addresses_C.push(*r);
                }
            }
        }
        let m = gates.len();
        let n = z.len();

        Self { 
            z, 
            // A, B, C, 
            q_m, gates, raw_addresses_A, raw_addresses_B, raw_addresses_C, 
            
            n, m, 
            
            _phantom: PhantomData}
    }

    /// extends z vector and A, B, C matrix rows to next power of two
    pub fn pad_witness_to_next_power_of_two(&mut self) {
        let n = self.z.len();
        let n_padded = n.next_power_of_two();
        
        if n == n_padded { return; }
        
        // Pad witness vector z
        self.z.resize(n_padded, F::ZERO);
        
        // Pad each row of matrices A, B, C
        // for i in 0..self.A.len() {
        //     self.A[i].resize(n_padded, F::ZERO);
        //     self.B[i].resize(n_padded, F::ZERO);
        //     self.C[i].resize(n_padded, F::ZERO);
        // }
    }

    /// extends number of gates to the next power of two by adding 
    /// dummy adding non witness contributing assert gates
    pub fn pad_gates_to_next_power_of_two(gates: &mut Vec<Gate<F>>) {
        let mut n_gates = gates.len();
        let target_n_gates = n_gates.next_power_of_two();

        if n_gates == target_n_gates { return; }
        
        let one_wire = Wire(0); // the 0'th wire is always one
        while n_gates < target_n_gates {
            // this wont add witness values
            gates.push(Gate::<F>::assert_eq_wire_wire(one_wire.0, one_wire.0));
            n_gates += 1;
        }
    }
}

// /// performs a full evaluation of circuit matrices across rows. This is the correct way
// /// to check circuit satisfiability, because each matrix incurrs O(mxn) time for the 
// /// matrix vector product w/ the z vector. This version will signal an invalid circuit
// /// if the circuit matrices themselves do not satisfy the specified computaiton, including
// /// if the matrices are not one hot. If the matrices are trusted to be one hot, it is 
// /// preferable as a sanity check to use the circuit_satisfiability_check_fast function,
// /// which will directly index the raw address of each matrix element.
// #[allow(non_snake_case)]
// pub fn circuit_satisfiability_check_slow<F: Field, K: ExtensionField<F>>(c: &Circuit<F, K>) -> bool {
//     let (m, n) = (c.A.len(), c.z.len());
//     for i in 0..m {
//         let (mut az, mut bz, mut cz) = (F::ZERO, F::ZERO, F::ZERO);
//         for j in 0..n {
//             az += c.A[i][j] * c.z[j];
//             bz += c.B[i][j] * c.z[j];
//             cz += c.C[i][j] * c.z[j];
//         }
//         let out = (F::ONE - c.q_m[i]) * (az + bz - cz) + c.q_m[i] * (az * bz - cz);
//         if out != F::ZERO { return false; }
//     }
//     true
// }

/// Fast version of circuit satisfiability check that does not check booleanity.
/// Only use this function if the boleanity of M matrices is trusted.
#[allow(non_snake_case)]
pub fn circuit_satisfiability_check_fast<F: Field, K: ExtensionField<F> + Field>(c: &Circuit<F, K>) -> bool {


    // !
    // let m = c.A.len();
    let m = c.gates.len();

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
        Gate::<F>::io_with_out(0, g0),   // g0
        Gate::<F>::io_with_out(1, g1),   // g1
        Gate::<F>::io_with_out(2, g2),   // g2
        Gate::<F>::io_with_out(3, g3),   // g3
        Gate::<F>::sub_with_out(4, 1, 2),   // g4
        Gate::<F>::mul_with_out(5, 3, 0),   // g5
        Gate::<F>::add_with_out(6, 4, 5),   // g6
        Gate::<F>::add_with_out(7, 6, 1),   // g7
        Gate::<F>::mul_with_out(8, 7, 2),   // g8
        Gate::<F>::add_with_out(9, 8, 1),   // g9
        Gate::<F>::mul_with_out(10, 9, 0),   // g10
        Gate::<F>::add_with_out(11, 10, 3),  // g11
        Gate::<F>::mul_with_out(12, 11, 4),  // g12
        Gate::<F>::add_with_out(13, 12, 1),  // g13
        Gate::<F>::mul_with_out(14, 13, 0),  // g14
        Gate::<F>::assert_eq_wire_const(15, 14, g14), // g15
    ];

    assert!(gates.len().is_power_of_two());

    let circuit = Circuit::new(gates);

    // assert!(circuit.A.len().is_power_of_two());
    assert!(circuit.gates.len().is_power_of_two());

    circuit
}

pub fn example_circuit_log_k<F: Field, K: ExtensionField<F> + Field>(log_k: usize) -> Circuit<F, K> {
    println!("example_circuit_log_k");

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
            },
            1 => {
                gates.push(Gate::<F>::mul_with_out(out_idx, out_idx - 1, out_idx - 1));
                final_val = final_val * final_val;
            },
            _ => unreachable!(),
        }

        out_idx += 1;
    }

    gates.push(Gate::<F>::assert_eq_wire_const(out_idx, out_idx - 1, final_val));

    println!("gates assembled");

    Circuit::new(gates)
}

pub fn example_circuit_log_k_valid<F: Field, K: ExtensionField<F> + Field>(log_k: usize) -> Circuit<F, K> {
    println!("Building circuit");
    let c = example_circuit_log_k::<F, K>(log_k);
    println!("Circuit built");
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

        // assert!(circuit.A.len().is_power_of_two());
    }

    #[test]
    fn test_example_circuit_various_log_k_valid() {
        for i in 4..=8 {
            let c = example_circuit_log_k_valid::<F, K>(i);
            // assert_eq!(c.A[0].len().ilog2() as usize, i, "log_k ne {}", i);
        }
    }

    #[test]
    fn test_example_circuit_various_log_k_invalid() {
        for i in 4..=8 {
            let c = example_circuit_log_k_invalid::<F, K>(i);
            // assert_eq!(c.A[0].len().ilog2() as usize, i, "log_k ne {}", i);
        }
    }

    // #[test]
    // fn test_all_rows_one_hot() {
    //     let c = example_circuit_log_k_4::<F, K>();
    //     for i in 0..c.A.len() {
    //         let cnt = |row: &Vec<F>| row.iter().filter(|&&x| x == F::ONE).count();
    //         assert_eq!(cnt(&c.A[i]), 1);
    //         assert_eq!(cnt(&c.B[i]), 1);
    //         assert_eq!(cnt(&c.C[i]), 1);
    //     }
    // }
}
