use crate::field::field::Field;
use std::marker::PhantomData;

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

    pub fn eval(&self, values: &[F]) -> F {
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

// build read access encoding w/ potentially padded T if not power of two
fn build_rae_with_padding<F: Field>(gates: &[Gate<F>], k: usize, t_raw: usize) -> (Vec<Vec<F>>, Vec<usize>, usize) {
    let t_pad = t_raw.next_power_of_two();
    let mut rae = vec![vec![F::ZERO; t_pad]; k];
    let mut addr_trace = vec![0usize; t_pad];

    for (i, g) in gates.iter().enumerate() {
        let j_l = 2 * i;
        let j_r = 2 * i + 1;
        if j_l < t_raw {
            rae[g.left_address][j_l] = F::ONE;
            addr_trace[j_l] = g.left_address;
        }
        if j_r < t_raw {
            rae[g.right_address][j_r] = F::ONE;
            addr_trace[j_r] = g.right_address;
        }
    }
    (rae, addr_trace, t_pad)
}

fn unit_vector<F: Field>(i: usize, length: usize) -> Vec<F> {
    let mut vec = vec![F::ZERO; length];
    vec[i] = F::ONE;
    vec
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        fri::FRI, random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak,
    };

    type F = FermatTower<FermatPrimeField>;

    // K is the size of the lookup table
    const LOG_K: usize = 3;
    const K: usize = 1 << LOG_K; 

    // T is the number of cycles needed to perform each read across
    // the gate evaluations
    const NUM_INPUTS: usize = 2;
    const T: usize = 2 * (K - NUM_INPUTS); 

    const LOG_INV_RATE: usize = 1;

    fn example_circuit() -> (Circuit<F>, F, F) {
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

        (circuit, x, y)
    }

    #[test]
    fn test_circuit() {
        // internal asserts will fail if the circuit itself is not correct
        let (_circuit, _x, _y) = example_circuit();
    }

    // d=1
    #[test]
    fn test_read_address_encoding() {
        let (circuit, _, _) = example_circuit();

        let t_raw = T;
        let (rae, address_read_trace, t_pad) = build_rae_with_padding(&circuit.gates, K, t_raw);

        // one-hot columns sum to 1, padded columns sum to 0
        for j in 0..t_pad {
            let mut col_sum = F::ZERO;
            for addr in 0..K { col_sum += rae[addr][j]; }
            if j < t_raw { assert_eq!(col_sum, F::ONE); }
            else { assert_eq!(col_sum, F::ZERO); }
        }

        // fold rae against the table and compare to addressed value (or zero for padding)
        let lookup_table = &circuit.lookup_table;
        for j in 0..t_pad {
            let mut acc = F::ZERO;
            for k in 0..K { 
                acc += rae[k][j] * lookup_table[k]; 
            }
            if j < t_raw { 
                assert_eq!(acc, lookup_table[address_read_trace[j]]); 
            }
            else { 
                assert_eq!(acc, F::ZERO); 
            }
        }
    }

    #[test]
    fn test_shout() {
        let mut rng = StdRng::seed_from_u64(0);

        let (circuit, x, y) = example_circuit();

        let t_raw = T;
        let (rae, address_read_trace, t_pad) = build_rae_with_padding(&circuit.gates, K, t_raw);

        // column one-hot columns sum to 1, padded columns sum to 0
        for j in 0..t_pad {
            let mut col_sum = F::ZERO;
            for addr in 0..K { 
                col_sum += rae[addr][j]; 
            }
            if j < t_raw { 
                assert_eq!(col_sum, F::ONE); 
            }
            else { 
                assert_eq!(col_sum, F::ZERO); 
            }
        }

        // fold rae against the table and compare to addressed value (or zero for padding)
        let lookup_table = &circuit.lookup_table;
        for j in 0..t_pad {
            let mut acc = F::ZERO;
            for k in 0..K { 
                acc += rae[k][j] * lookup_table[k]; 
            }
            if j < t_raw { 
                assert_eq!(acc, lookup_table[address_read_trace[j]]); 
            }
            else { 
                assert_eq!(acc, F::ZERO); 
            }
        }

        let flattened_rae = rae.iter().flatten().collect::<Vec<&F>>();
        assert_eq!(flattened_rae.len(), K * t_pad);


        let log_t_pad = t_pad.ilog2() as usize;

        let log_fri_commitment_size = LOG_K * log_t_pad;
        

        let encoding_scheme: RandomFoldableCode<F> = RandomFoldableCode::new(log_fri_commitment_size, LOG_INV_RATE, &mut rng);
        let fri: FRI<F, MerkleTreeKeccak> = FRI::new(log_fri_commitment_size, LOG_INV_RATE, &encoding_scheme);
        
    }
}