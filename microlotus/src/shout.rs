use crate::field::field::Field;
use std::marker::PhantomData;

fn unit_vector<F: Field>(i: usize, length: usize) -> Vec<F> {
    let mut vec = vec![F::ZERO; length];
    vec[i] = F::ONE;
    vec
}


#[derive(Debug)]
pub enum Op { Add, Mul }

#[derive(Debug)]
pub struct Gate<F: Field> {
    op: Op,
    left_address: usize,
    right_address: usize,
    _phantom: PhantomData<F>,
}

impl<F: Field> Gate<F> {
    pub fn new(op: Op, left_address: usize, right_address: usize) -> Self {
        Self { op, left_address, right_address, _phantom: PhantomData }
    }

    pub fn eval(&self, values: &Vec<F>) -> F {
        match self.op {
            Op::Add => values[self.left_address] + values[self.right_address],
            Op::Mul => values[self.left_address] * values[self.right_address],
        }
    }
}

#[derive(Debug)]
pub struct Circuit<F: Field> {
    lookup_table: Vec<F>,
    left_addresses: Vec<usize>,
    right_addresses: Vec<usize>,
    gates: Vec<Gate<F>>,
}

impl<F: Field> Circuit<F> {
    pub fn new(gates: Vec<Gate<F>>, x: F, y: F) -> Self {

        let mut lookup_table = vec![x, y];    // addresses 0,1
        let mut left_addresses = vec![0, 1];
        let mut right_addresses = vec![0, 1];

        for g in &gates {
            let out = g.eval(&lookup_table);
            lookup_table.push(out);            
            left_addresses.push(g.left_address);
            right_addresses.push(g.right_address);
        }

        Self { lookup_table, left_addresses, right_addresses, gates }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field, extension_field::ExtensionField};

    type F = FermatTower<FermatPrimeField>;

    // K is the size of the lookup table
    const LOG_K: usize = 3;
    const K: usize = 1 << LOG_K; 

    // T is the number of cycles needed to perform each read across
    // the gate evaluations
    const NUM_INPUTS: usize = 2;
    const T: usize = 2 * (K - NUM_INPUTS); 

    #[test]
    fn test_circuit() {
        let mut rng = StdRng::seed_from_u64(0);

        let x = F::random(&mut rng); // addr 1
        let y = F::random(&mut rng); // addr 2

        // manual circuit eval
        let w1 = x * y;
        let w2 = w1 + x;
        let w3 = w2 + y;
        let w4 = w3 * w3;
        let w5 = w4 * w4;
        let out = w5 * w5;

        let gates = vec![
            Gate::<F>::new(Op::Mul, 0, 1), // w1 = x*y, addr 2   
            Gate::<F>::new(Op::Add, 2, 0), // w2 = w1+x, addr 3
            Gate::<F>::new(Op::Add, 3, 1), // w3 = w2+y, addr 4
            Gate::<F>::new(Op::Mul, 4, 4), // w4 = w3*w3, addr 5
            Gate::<F>::new(Op::Mul, 5, 5), // w5 = w4*w4, addr 6
            Gate::<F>::new(Op::Mul, 6, 6), // w6 = w5*w5, addr 7
        ];
        assert_eq!(gates.len() + 2, K); // +2 because of inputs

        let circuit = Circuit::new(gates, x, y);

        assert_eq!(circuit.lookup_table.len(), K);
        assert_eq!(out, *circuit.lookup_table.last().unwrap());
    }

    // d=1
    #[test]
    fn test_read_address_encoding() {
        let mut rng = StdRng::seed_from_u64(0);

        let x = F::random(&mut rng); // addr 1
        let y = F::random(&mut rng); // addr 2

        // manual circuit eval
        let w1 = x * y;
        let w2 = w1 + x;
        let w3 = w2 + y;
        let w4 = w3 * w3;
        let w5 = w4 * w4;
        let out = w5 * w5;

        let gates = vec![
            Gate::<F>::new(Op::Mul, 0, 1), // w1 = x*y, addr 2   
            Gate::<F>::new(Op::Add, 2, 0), // w2 = w1+x, addr 3
            Gate::<F>::new(Op::Add, 3, 1), // w3 = w2+y, addr 4
            Gate::<F>::new(Op::Mul, 4, 4), // w4 = w3*w3, addr 5
            Gate::<F>::new(Op::Mul, 5, 5), // w5 = w4*w4, addr 6
            Gate::<F>::new(Op::Mul, 6, 6), // w6 = w5*w5, addr 7
        ];
        assert_eq!(gates.len() + 2, K); // +2 because of inputs

        let circuit = Circuit::new(gates, x, y);

        assert_eq!(circuit.lookup_table.len(), K);
        assert_eq!(out, *circuit.lookup_table.last().unwrap());

        // rae isa K x T matrix where each column j is one-hot encoding of the address 
        // of the read only memory (public lookup table) at that cycle
        let mut rae = vec![vec![F::ZERO; T]; K];

        // Test utility so that we can verify the address reads for the particular address are correct
        let mut address_read_trace = vec![0usize; T];


        // build one hot
        for (i, gate) in circuit.gates.iter().enumerate() {
            rae[gate.left_address][2 * i]  = F::ONE;
            rae[gate.right_address][2 * i + 1] = F::ONE;

            address_read_trace[2 * i]  = gate.left_address;
            address_read_trace[2 * i + 1] = gate.right_address;
        }

        // check each column is one-hot
        for j in 0..T {
            let mut col_sum = F::ZERO;
            for addr in 0..K { col_sum += rae[addr][j]; }
            assert_eq!(col_sum, F::ONE);
        }

        // fold rae against the table and compare to the addressed value
        let lookup_table = circuit.lookup_table;
        for j in 0..T {
            let mut acc = F::ZERO;
            for k in 0..K { acc += rae[k][j] * lookup_table[k]; }
            assert_eq!(acc, lookup_table[address_read_trace[j]]);
        }
    }
}