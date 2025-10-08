use crate::field::field::Field;
use std::marker::PhantomData;

#[derive(Debug, PartialEq)]
pub enum Op { Add, Mul, Const }

#[derive(Debug)]
pub struct Gate<F: Field> {
    pub op: Op,
    pub left_address: Option<usize>,
    pub right_address: Option<usize>,
    pub value: Option<F>,
}

impl<F: Field> Gate<F> {
    pub fn add(left_address: usize, right_address: usize) -> Self {
        Self { 
            op: Op::Add, 
            left_address: Some(left_address), 
            right_address: Some(right_address), 
            value: None 
        }
    }

    pub fn mul(left_address: usize, right_address: usize) -> Self {
        Self { 
            op: Op::Mul, 
            left_address: Some(left_address), 
            right_address: Some(right_address), 
            value: None 
        }
    }

    pub fn constant(value: F) -> Self {
        Self { 
            op: Op::Const, 
            left_address: None, 
            right_address: None, 
            value: Some(value) 
        }
    }

    // pub fn const(value: F) -> Self {
    //     Self { op: Op::Const, left_address: 0, right_address: 0, _phantom: PhantomData }
    // }

    // pub fn eval(&self, values: &[F]) -> F {
    //     match self.op {
    //         Op::Add => values[self.left_address] + values[self.right_address],
    //         Op::Mul => values[self.left_address] * values[self.right_address],
    //         Op::Const => values[self.left_address],
    //     }
    // }
}

// QAP circuit 
#[derive(Debug)]
pub struct Circuit<F: Field> {
    pub z: Vec<F>,
    pub A: Vec<Vec<F>>,
    pub B: Vec<Vec<F>>,
    pub C: Vec<Vec<F>>,
    pub q_m: Vec<F>,
    pub q_l: Vec<F>,
    pub q_r: Vec<F>,
    pub q_o: Vec<F>,
    pub q_c: Vec<F>,
}

/// Circuit builder for quadratic arithmetic programs
impl<F: Field> Circuit<F> {
    // pub fn new(gates: Vec<Gate<F>>, m: usize, n: usize) {
    //     //-> Self {

    //     // One-hot wiring matrices A,B,C: m rows × n cols
    //     let mut A = vec![vec![F::ZERO; n]; m];
    //     let mut B = vec![vec![F::ZERO; n]; m];
    //     let mut C = vec![vec![F::ZERO; n]; m];
        
    //     // Selector columns
    //     let mut q_l = vec![F::ZERO; m];
    //     let mut q_r = vec![F::ZERO; m];
    //     let mut q_o = vec![F::ZERO; m];
    //     let mut q_m = vec![F::ZERO; m];
    //     let mut q_c = vec![F::ZERO; m];

    //     for (i, g) in gates.iter().enumerate() {

    //         if g.op == Op::Add {

    //         }
    //         // match g.op {
    //         //     Op::Add => {
    //         //     }
    //         //     Op::Mul => {
    //         //     }
    //         //     Op::Const => {
    //         //     }
    //         // }
    //     }

    //     // let mut lookup_table = vec![];    // addresses 0,1
    //     // let mut left_addresses = vec![];
    //     // let mut right_addresses = vec![];

    //     // for g in &gates {
    //     //     let out = g.eval(&lookup_table);
    //     //     lookup_table.push(out);            
    //     //     left_addresses.push(g.left_address);
    //     //     right_addresses.push(g.right_address);
    //     // }

    //     // Self { lookup_table, left_addresses, right_addresses, gates }
    // }

    pub fn new(gates: Vec<Gate<F>>) -> Self {
        let m = gates.len();
        let n = m; // one output per gate

        // Output vector z[i] = output value of gate i
        let mut z: Vec<F> = Vec::with_capacity(n);

        // One-hot wiring matrices A,B,C: m rows × n cols
        let mut A = vec![vec![F::ZERO; n]; m];
        let mut B = vec![vec![F::ZERO; n]; m];
        let mut C = vec![vec![F::ZERO; n]; m];

        // Selector columns
        let mut q_l = vec![F::ZERO; m];
        let mut q_r = vec![F::ZERO; m];
        let mut q_o = vec![F::ZERO; m];
        let mut q_m = vec![F::ZERO; m];
        let mut q_c = vec![F::ZERO; m];

        // Build z by evaluating gates in order,
        // and fill (A,B,C) one-hots + q_* per row.
        for (i, g) in gates.iter().enumerate() {
            match g.op {
                Op::Const => {
                    let val = g.value.expect("const gate must have a value");

                    // enforce: z[i] - val = 0  → q_l=1, q_c=-val, a_i = i
                    q_l[i] = F::ONE;
                    q_c[i] = -val;

                    // one hot encode index i to sepcify that the 
                    // ith value of z is the constant value
                    A[i][i] = F::ONE;
                    z.push(val);
                }

                Op::Add => {
                    let l = g.left_address.expect("Add gate missing left_address");
                    let r = g.right_address.expect("Add gate missing right_address");
                    assert!(l < z.len() && r < z.len()); // must be prior outputs

                    // enforce: z[l] + z[r] - z[i] = 0
                    q_l[i] = F::ONE;
                    q_r[i] = F::ONE;
                    q_o[i] = -F::ONE;

                    // wire the l'th index of z as the left input
                    // wire the r'th index of z as the right input
                    // wire the i'th index of z as the output
                    A[i][l] = F::ONE;
                    B[i][r] = F::ONE;
                    C[i][i] = F::ONE;
                    z.push(z[l] + z[r]);
                }

                Op::Mul => {
                    let l = g.left_address.expect("Mul gate missing left_address");
                    let r = g.right_address.expect("Mul gate missing right_address");
                    assert!(l < z.len() && r < z.len(),
                        "Mul gate inputs must reference prior outputs");

                    // enforce: z[l]*z[r] - z[i] = 0
                    q_m[i] = F::ONE;
                    q_o[i] = -F::ONE;

                    // wire the l'th index of z as the left input
                    // wire the r'th index of z as the right input
                    // wire the i'th index of z as the output
                    A[i][l] = F::ONE;
                    B[i][r] = F::ONE;
                    C[i][i] = F::ONE;

                    // compute output value
                    let out = z[l] * z[r];
                    z.push(out);
                }
            }
        }

        Self { z, A, B, C, q_m, q_l, q_r, q_o, q_c }
    }
}


#[cfg(test)]
mod tests {
    use super::*;


    #[cfg(test)]
    mod tests {
        use super::*;
        use rand::{rngs::StdRng, SeedableRng};
        use crate::{field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field}};
    
        type F = FermatTower<FermatPrimeField>;
    
        fn example_circuit() {
        //  -> (Circuit<F>, F, F) {
            let mut rng = StdRng::seed_from_u64(0);
    
            let x = F::random(&mut rng); // addr 1
            let y = F::random(&mut rng); // addr 2
    
            // manual circuit eval
            let g1 = x;
            let g2 = y;
            let g3 = g1 * g2;
            let g4 = g3 + x;
            let g5 = g4 + y;
            let g6 = g5 * g5;
            let g7 = g6 + g6;
            let g8 = g7 * g7;
        
    
            let gates = vec![
                Gate::<F>::constant(x), // g1 = x
                Gate::<F>::constant(y), // g2 = y
                Gate::<F>::mul(0, 1),   // g3 = g1 * g2
                Gate::<F>::add(2, 0),   // g4 = g3 + x
                Gate::<F>::add(3, 1),   // g5 = g4 + y
                Gate::<F>::mul(4, 4),   // g6 = g5 * g5
                Gate::<F>::add(5, 5),   // g7 = g6 + g6
                Gate::<F>::mul(6, 6),   // g8 = g7 * g7
            ];

    
            let circuit = Circuit::new(gates);

            // check final value in z vector is the correct circuit output
            assert!(circuit.z.last().unwrap() == &g8);
        }
    
        #[test]
        fn test_circuit() {
            example_circuit();
            // internal asserts will fail if the circuit itself is not correct
            // let (_circuit, _x, _y) = example_circuit();
        }
    
        
    }
}