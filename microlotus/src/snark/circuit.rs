use crate::{field::field::Field, snark::{gate::{Gate, Op}}};
use rand::{rngs::StdRng, SeedableRng};

/// QAP arithmetic circuit 
/// f(x) = (1 - ~q_m(x)) * (~z_A(x) + ~z_B(x) - ~z_C(x)) + ~q_m(x) * ( ~z_A(x) * ~z_B(x) - ~z_C(x) )
#[derive(Debug, Clone)]
#[allow(non_snake_case)]
pub struct Circuit<F: Field> {
    pub z: Vec<F>,
    pub A: Vec<Vec<F>>,
    pub B: Vec<Vec<F>>,
    pub C: Vec<Vec<F>>,
    pub q_m: Vec<F>,
    pub gates: Vec<Gate<F>>,
    pub raw_addresses_A: Vec<usize>,
    pub raw_addresses_B: Vec<usize>,
    pub raw_addresses_C: Vec<usize>,
}

impl<F: Field> Circuit<F> {
    #[allow(non_snake_case)]
    pub fn new(gates: Vec<Gate<F>>) -> Self {
        assert!(!gates.is_empty(), "gates must be non-empty");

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

                    q_m[i]  = F::ZERO;
                    A[i][l] = F::ONE;
                    B[i][r] = F::ONE;
                    C[i][i] = F::ONE;
                    
                    raw_addresses_A.push(l);
                    raw_addresses_B.push(r);
                    raw_addresses_C.push(i);

                    z.push(z[l] + z[r]);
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
                }
            }
        }

        assert_eq!(z.len(), n, "z length must equal number of gates");

        Self { z, A, B, C, q_m, gates, raw_addresses_A, raw_addresses_B, raw_addresses_C }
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

pub fn example_circuit<F: Field>() -> Circuit<F> {
    let mut rng = StdRng::seed_from_u64(0);

    // note: first IO gate must be fixed at 1 to enable symbolic execution of constant gates
    let gates: Vec<Gate<F>> = vec![
        Gate::<F>::io(F::ONE), 
        Gate::<F>::io(F::random(&mut rng)),
        Gate::<F>::io(F::random(&mut rng)),
        Gate::<F>::io(F::random(&mut rng)),
        Gate::<F>::add(1, 2),
        Gate::<F>::mul(3, 0),
        Gate::<F>::add(4, 5),
        Gate::<F>::mul(6, 1),
        Gate::<F>::add(7, 2),
        Gate::<F>::mul(8, 4),
        Gate::<F>::add(9, 5),
        Gate::<F>::mul(10, 2),
        Gate::<F>::add(11, 3),
        Gate::<F>::mul(12, 6),
        Gate::<F>::add(13, 8),
        Gate::<F>::mul(14, 14),
    ];

    assert!(gates.len().is_power_of_two());

    let circuit = Circuit::new(gates);

    assert!(circuit.A.len().is_power_of_two());
    assert!(circuit.z.len().is_power_of_two());

    circuit
}

pub fn example_circuit_valid<F: Field>() -> Circuit<F> {
    let c = example_circuit::<F>();
    assert!(circuit_satisfiability_check(&c.A, &c.B, &c.C, &c.z, &c.q_m));
    c
}

pub fn example_circuit_invalid<F: Field>() -> Circuit<F> {
    let mut c = example_circuit::<F>();
    c.z[1] = F::ZERO; // corrupt an IO gate
    assert!(!circuit_satisfiability_check(&c.A, &c.B, &c.C, &c.z, &c.q_m));
    c
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{fermat::FermatPrimeField, fermat_tower::FermatTower};
    type F = FermatTower<FermatPrimeField>;

    #[test]
    fn test_example_circuit_valid() {
        let _c = example_circuit_valid::<F>();
    }

    #[test]
    fn test_example_circuit_invalid() {
        let _c = example_circuit_invalid::<F>();
    }

    #[test]
    fn test_all_rows_one_hot() {
        let c = example_circuit::<F>();
        for i in 0..c.A.len() {
            let cnt = |row: &Vec<F>| row.iter().filter(|&&x| x == F::ONE).count();
            assert_eq!(cnt(&c.A[i]), 1);
            assert_eq!(cnt(&c.B[i]), 1);
            assert_eq!(cnt(&c.C[i]), 1);
        }
    }
}
