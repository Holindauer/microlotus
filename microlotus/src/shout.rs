


#[cfg(test)]
mod tests {
    use std::iter::repeat_with;

    use rand::{rngs::StdRng, SeedableRng};
    use crate::field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field};

    use super::*;

    type F = FermatPrimeField;
    type K = FermatTower<F>;

    fn unit_vector(i: usize, length: usize) -> Vec<K> {
        let mut vec = vec![K::ZERO; length];
        vec[i] = K::ONE;
        vec
    }

    #[derive(Debug)]
    pub enum Op {
        Add,
        Mul,
    }

    #[derive(Debug)]
    pub struct Gate {
        op: Op,
        left_address: usize,
        right_address: usize,
    }

    impl Gate {
        pub fn new(op: Op, left_address: usize, right_address: usize) -> Self {
            Self { op, left_address, right_address }
        }

        pub fn eval(&self, values: &Vec<K>) -> K {
            match self.op {
                Op::Add => values[self.left_address] + values[self.right_address],
                Op::Mul => values[self.left_address] * values[self.right_address],
            }
        }
    }

    #[derive(Debug)]
    pub struct Circuit {
        values: Vec<K>,
        left_addresses: Vec<usize>,
        right_addresses: Vec<usize>,
        gates: Vec<Gate>,
    }

    impl Circuit {
        pub fn new(gates: Vec<Gate>, x: K, y: K) -> Self {

            let mut values = vec![x, y];        // addresses 0,1
            let mut left_addresses = vec![0, 1];
            let mut right_addresses = vec![0, 1];

            for g in &gates {
                let out = g.eval(&values);
                values.push(out);            
                left_addresses.push(g.left_address);
                right_addresses.push(g.right_address);
            }

            Self { values, left_addresses, right_addresses, gates }
        }
    }

    #[test]
    fn test_rae() {
        let mut rng = StdRng::seed_from_u64(0);

        let log_k = 3;
        let k = 1 << log_k;

        let x = K::random(&mut rng); // addr 1
        let y = K::random(&mut rng); // addr 2

        // manual circuit eval
        let w1 = x * y;
        let w2 = w1 + x;
        let w3 = w2 + y;
        let w4 = w3 * w3;
        let w5 = w4 * w4;
        let out = w5 * w5;

        let gates = vec![
            Gate::new(Op::Mul, 0, 1), // w1 = x*y, addr 2   
            Gate::new(Op::Add, 2, 0), // w2 = w1+x, addr 3
            Gate::new(Op::Add, 3, 1), // w3 = w2+y, addr 4
            Gate::new(Op::Mul, 4, 4), // w4 = w3*w3, addr 5
            Gate::new(Op::Mul, 5, 5), // w5 = w4*w4, addr 6
            Gate::new(Op::Mul, 6, 6), // w6 = w5*w5, addr 7
        ];
        assert_eq!(gates.len() + 2, k); // +2 because of inputs

        let circuit = Circuit::new(gates, x, y);

        assert_eq!(circuit.values.len(), k);
        assert_eq!(out, *circuit.values.last().unwrap());

        // T = number of read cycles
        let t = 2 * circuit.gates.len();

        // build RAE (K x T) and fill columns in left/right alternation

        // rae is a k x t matrix where each column is a one-hot encoding of the address read at that cycle
        // left reads are in even columns, right reads are in odd columns
        let mut rae = vec![vec![K::ZERO; t]; k];
        for (i, gate) in circuit.gates.iter().enumerate() {
            rae[gate.left_address][2 * i]   = K::ONE;
            rae[gate.right_address][ 2 * i + 1] = K::ONE;
        }

        // check each column is one-hot
        for j in 0..t {
            let mut col_sum = K::ZERO;
            for addr in 0..k { col_sum += rae[addr][j]; }
            assert_eq!(col_sum, K::ONE);
        }
    }
}