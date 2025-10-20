use crate::{field::field::Field, snark::gate::{Gate, Op}};
use rand::{rngs::StdRng, SeedableRng};

/// plonksih QAP circuit arithmetization for speedy spartan
/// arithmetization corresponds roughly to equation 83 of https://eprint.iacr.org/2025/105.pdf
/// 
/// Circuit satisfiability is checked by
// f(x) = (1 - ~q_m(x)) * (~z_A(x) + ~z_B(x) - ~z_C(x)) + ~q_m(x) * ( ~z_A(x) * ~z_B(x) - ~z_C(x))
#[derive(Debug, Clone)]
#[allow(non_snake_case)]
pub struct ArithmeticCircuit<F: Field> {
    pub z: Vec<F>,
    pub A: Vec<Vec<F>>,
    pub B: Vec<Vec<F>>,
    pub C: Vec<Vec<F>>,
    pub q_m: Vec<F>,
    pub public_io_gates: Vec<Gate<F>>,
    pub logic_gates: Vec<Gate<F>>,
}

/// Circuit builder for quadratic arithmetic programs
impl<F: Field> ArithmeticCircuit<F> {

    #[allow(non_snake_case)]
    pub fn new(public_io_gates: Vec<Gate<F>>, logic_gates: Vec<Gate<F>>) -> Self {

        // M matrices are m x n size. m refers to the number of logic gates. n refers to 
        // the size of the witness vector z, which includes both public io and circuit logic.
        let m = logic_gates.len();
        let n = public_io_gates.len() + logic_gates.len();

        // z is the witness vector the prover commits to including both public io and circuit logic.
        let mut z: Vec<F> = Vec::with_capacity(n);
    
        // load public io into z first
        for g in &public_io_gates {
            assert!(matches!(g.op, Op::IO));
            z.push(g.value.expect("IO gate must have a value"));
        }
        let io_len = z.len();
    
        // 2) Allocate M matrices with final sizes (m rows × n cols)
        let mut A = vec![vec![F::ZERO; n]; m];
        let mut B = vec![vec![F::ZERO; n]; m];
        let mut C = vec![vec![F::ZERO; n]; m];
        let mut q_m = vec![F::ZERO; m];
    
        // 3) Wire logic rows; addresses are absolute indices into z
        for (i, g) in logic_gates.iter().enumerate() {

            // offset the output index to account for public io in z
            let out_idx = io_len + i; 
    
            match g.op {
                Op::Add => {
                    let l = g.left_address.unwrap();
                    let r = g.right_address.unwrap();
                    assert!(l < z.len() && r < z.len(), "inputs must be prior wires");

                    q_m[i] = F::ZERO;
                    A[i][l] = F::ONE;  B[i][r] = F::ONE;  C[i][out_idx] = F::ONE;
                    assert_eq!(z.len(), out_idx, "outputs must be appended in row order");

                    z.push(z[l] + z[r]);
                }
                Op::Mul => {
                    let l = g.left_address.unwrap();
                    let r = g.right_address.unwrap();
                    assert!(l < z.len() && r < z.len(), "inputs must be prior wires");
                    
                    q_m[i] = F::ONE;
                    A[i][l] = F::ONE;  B[i][r] = F::ONE;  C[i][out_idx] = F::ONE;
                    assert_eq!(z.len(), out_idx);

                    z.push(z[l] * z[r]);
                }
                _ => unreachable!("circuit logic only supports Add/Mul gates"),
            }
        }
    
        Self { z, A, B, C, q_m, public_io_gates, logic_gates }
    }
}

/// n x m matrices A, B, C have rows that are one-hot vectors
/// z is the witness vector
/// q_m is an m length wiring vector for determining add/mul gate
/// 
/// Circuit satisfiability is checked by
// f(x) = (1 - ~q_m(x)) * (~z_A(x) + ~z_B(x) - ~z_C(x)) + ~q_m(x) * ( ~z_A(x) * ~z_B(x) - ~z_C(x))
#[allow(non_snake_case)]
pub fn arithmetic_circuit_satisfiability_check<F: Field>(
    A: &Vec<Vec<F>>, 
    B: &Vec<Vec<F>>, 
    C: &Vec<Vec<F>>, 
    z: &Vec<F>, 
    q_m: &Vec<F>,
) -> bool {
    let (m, n) = (A.len(), z.len());  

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

pub fn example_circuit<F: Field>() -> ArithmeticCircuit<F> {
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

    let public_io_gates = vec![
        Gate::<F>::io(x), // g1 = x
        Gate::<F>::io(y), // g2 = y
    ];

    let logic_gates = vec![
        Gate::<F>::mul(0, 1),   // g3 = g1 * g2
        Gate::<F>::add(2, 0),   // g4 = g3 + x
        Gate::<F>::add(3, 1),   // g5 = g4 + y
        Gate::<F>::mul(4, 4),   // g6 = g5 * g5
        Gate::<F>::add(5, 5),   // g7 = g6 + g6
        Gate::<F>::mul(6, 6),   // g8 = g7 * g7
    ];

    let circuit = ArithmeticCircuit::new(public_io_gates, logic_gates);

    // check final value in z vector is the correct circuit output
    assert!(circuit.z.last().unwrap() == &g8);

    circuit
}

#[allow(non_snake_case)]
pub fn example_arithmetic_circuit_valid<F: Field>() -> ArithmeticCircuit<F> {
    let c = example_circuit::<F>();
    assert!(arithmetic_circuit_satisfiability_check(&c.A, &c.B, &c.C, &c.z, &c.q_m));
    c
}

#[allow(non_snake_case)]
pub fn example_arithmetic_circuit_invalid<F: Field>() -> ArithmeticCircuit<F> {
    // dubiously modify the witness to make it invalid
    let mut c = example_circuit::<F>();
    c.z[0] = F::ZERO;
    assert!(!arithmetic_circuit_satisfiability_check(&c.A, &c.B, &c.C, &c.z, &c.q_m));
    c
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{field::{fermat::FermatPrimeField, fermat_tower::FermatTower}};
    
    type F = FermatTower<FermatPrimeField>;

    #[test]
    fn test_example_circuit_valid() {
        let _circuit = example_arithmetic_circuit_valid::<F>();
    }
    #[test]
    fn test_example_circuit_invalid() {
        let _circuit = example_arithmetic_circuit_invalid::<F>();
    }
}