use crate::field::field::Field;
use crate::circuit::Circuit;

fn unit_vector<F: Field>(i: usize, length: usize) -> Vec<F> {
    let mut vec = vec![F::ZERO; length];
    vec[i] = F::ONE;
    vec
}


/// nxm matrices A, B, C have rows that are one-hot vectors
/// z is the witness vector
/// q_m, q_l, q_r, q_m, q_c are m length vectors
/// 
/// 
/// The plonkish satisfiability check is:
/// 
/// 0 = q_l ◦ Az + q_r ◦ Bz + q_o ◦ Cz + q_m ◦ Az ◦ Bz + q_c
/// 
fn plonkish_satisfiability_check<F: Field>(
    A: Vec<Vec<F>>,
    B: Vec<Vec<F>>,
    C: Vec<Vec<F>>,
    z: Vec<F>,
    q_m: Vec<F>,
    q_l: Vec<F>,
    q_r: Vec<F>,
    q_o: Vec<F>,
    q_c: Vec<F>,
) -> bool {

    let n = A.len();
    let m = A[0].len();

    let mut Az = vec![F::ZERO; n];
    let mut Bz = vec![F::ZERO; n];
    let mut Cz = vec![F::ZERO; n];

    for i in 0..n {
        for j in 0..m {
            Az[i] += A[i][j] * z[j];
            Bz[i] += B[i][j] * z[j];
            Cz[i] += C[i][j] * z[j];
        }
    }


    for i in 0..m {
        for j in 0..n {
        }
    }
    true
}

// #[cfg(test)]
// mod tests {
//     use std::iter::repeat_with;

//     use rand::{rngs::StdRng, SeedableRng};
//     use crate::{
//         field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
//         circuit::{Circuit, Gate, Op},
//     };

//     use super::*;

//     type F= FermatTower<FermatPrimeField>;


//     #[test]
//     fn test_plonkish_satisfiability_check() {
//         let mut rng = StdRng::seed_from_u64(0);

//         let m = 16;
//         let n = 16;

//         // manual circuit eval
//         let x = F::random(&mut rng);
//         let y = F::random(&mut rng);
//         let w1 = x * y;
//         let w2 = w1 + x;
//         let w3 = w2 + y;
//         let w4 = w3 * w3;
//         let w5 = w4 * w4;
//         let out = w5 * w5;
        

//         let gates = vec![
//             Gate::<F>::new(Op::Mul, 0, 1), // w1 = x*y, addr 2   
//             Gate::<F>::new(Op::Add, 2, 0), // w2 = w1+x, addr 3
//             Gate::<F>::new(Op::Add, 3, 1), // w3 = w2+y, addr 4
//             Gate::<F>::new(Op::Mul, 4, 4), // w4 = w3*w3, addr 5
//             Gate::<F>::new(Op::Mul, 5, 5), // w5 = w4*w4, addr 6
//             Gate::<F>::new(Op::Mul, 6, 6), // w6 = w5*w5, addr 7
//         ];

//         let circuit = Circuit::new(gates, x, y);

//         assert_eq!(out, *circuit.lookup_table.last().unwrap());


//     }
// }