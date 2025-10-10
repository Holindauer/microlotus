use crate::field::field::Field;
use rand::{rngs::StdRng, SeedableRng};

#[derive(Debug, PartialEq, Clone)]
pub enum Op { Add, Mul, Const }

#[derive(Debug, Clone)]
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
}

// QAP circuit for speedy spartan
#[derive(Debug)]
#[allow(non_snake_case)]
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
    pub addr_A: Vec<F>,
    pub addr_B: Vec<F>,
    pub addr_C: Vec<F>,
    pub gates: Vec<Gate<F>>,
}

/// Circuit builder for quadratic arithmetic programs
impl<F: Field> Circuit<F> {
    #[allow(non_snake_case)]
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

        let mut addr_A = vec![F::ZERO; m];
        let mut addr_B = vec![F::ZERO; m];
        let mut addr_C = vec![F::ZERO; m];

        // Build z by evaluating gates in order,
        // and fill (A,B,C) one-hots + q_* per row.
        let mut address_i = F::ZERO;
        for (i, g) in gates.clone().iter().enumerate() {
            match g.op {
                Op::Const => {
                    let val = g.value.expect("const gate must have a value");
                    // enforce: z_c - val = 0  by weights q_o=1, q_c=-val, c_i = i
                    q_o[i] = F::ONE;
                    q_c[i] = -val;

                    C[i][i] = F::ONE;   // output lives in C
                    z.push(val);

                    // The A,B matrices are canceled in the wiring by q_l and q_r
                    // So we just arbitrarily set them to i in this case. But this
                    // may need to be adjusted at some point for more explicit handling
                    // of io than the current constant gate approach.
                    addr_A[i] = address_i;
                    addr_B[i] = address_i;
                    addr_C[i] = address_i;
                    
                    // Increment address to the next round
                    address_i += F::ONE;
                }

                Op::Add => {
                    let l = g.left_address.expect("Add gate missing left_address");
                    let r = g.right_address.expect("Add gate missing right_address");
                    assert!(l < z.len() && r < z.len()); // must be prior outputs

                    // enforce: z[l] + z[r] - z[i] = 0 by weights q_l=1, q_r=1, q_o=-1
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

                    // addr_A(i) and addr_B(i) will already have been filled at this point
                    // since the circuitry for those wires has already been filled in
                    addr_A[i] = addr_A[l];
                    addr_B[i] = addr_B[r];

                    // The C address access the output of this gate, and is set to the current iteration idx
                    addr_C[i] = address_i;
                    address_i += F::ONE;
                }

                Op::Mul => {
                    let l = g.left_address.expect("Mul gate missing left_address");
                    let r = g.right_address.expect("Mul gate missing right_address");
                    assert!(l < z.len() && r < z.len(),
                        "Mul gate inputs must reference prior outputs");

                    // enforce: z[l]*z[r] - z[i] = 0 by weights q_m=1, q_o=-1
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

                    // addr_A(i) and addr_B(i) will already have been filled at this point
                    // since the circuitry for those wires has already been filled in
                    addr_A[i] = addr_A[l];
                    addr_B[i] = addr_B[r];

                    // The C address access the output of this gate, and is set to the current iteration idx
                    addr_C[i] = address_i;
                    address_i += F::ONE;
                }
            }
        }

        Self { z, A, B, C, q_m, q_l, q_r, q_o, q_c, addr_A, addr_B, addr_C, gates }
    }
}

/// n x m matrices A, B, C have rows that are one-hot vectors
/// z is the witness vector
/// q_m, q_l, q_r, q_m, q_c are m length vectors
/// 
/// 
/// The plonkish satisfiability check is:
/// 
/// 0 = q_l ◦ Az + q_r ◦ Bz + q_o ◦ Cz + q_m ◦ Az ◦ Bz + q_c
#[allow(non_snake_case)]
fn plonkish_satisfiability_check<F: Field>(
    A: &Vec<Vec<F>>,
    B: &Vec<Vec<F>>,
    C: &Vec<Vec<F>>,
    z: &Vec<F>,
    q_m: &Vec<F>,
    q_l: &Vec<F>,
    q_r: &Vec<F>,
    q_o: &Vec<F>,
    q_c: &Vec<F>,
) -> bool {
    let m = A.len();  
    let n = z.len();

    for i in 0..m {
        let mut az = F::ZERO;
        let mut bz = F::ZERO;
        let mut cz = F::ZERO;
        
        for j in 0..n {
            az += A[i][j] * z[j];
            bz += B[i][j] * z[j];
            cz += C[i][j] * z[j];
        }

        let out = q_l[i] * az + q_r[i] * bz + q_o[i] * cz + q_m[i] * az * bz + q_c[i];

        if out != F::ZERO { 
            return false; 
        }
    }

    true
}

#[allow(non_snake_case)]
pub fn example_circuit<F: Field>() -> Circuit<F> {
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

    assert!(plonkish_satisfiability_check(
        &circuit.A, 
        &circuit.B, 
        &circuit.C, 
        &circuit.z, 
        &circuit.q_m, 
        &circuit.q_l, 
        &circuit.q_r, 
        &circuit.q_o, 
        &circuit.q_c
    ));

    circuit
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{field::{fermat::FermatPrimeField, fermat_tower::FermatTower}};
    
    type F = FermatTower<FermatPrimeField>;

    #[test]
    fn test_circuit() {
        // plonkish satisfiability check is done internally
        let _circuit = example_circuit::<F>();
    }
}