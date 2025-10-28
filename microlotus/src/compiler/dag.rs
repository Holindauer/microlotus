use crate::{field::field::Field, compiler::{circuit::Circuit, gate::Gate}};

#[derive(Debug, Clone, Copy)]
pub struct NodeId(pub usize);

// directed acyclic gate graph
pub struct CircuitDAG<F: Field> {
    pub nodes: Vec<Gate<F>>
}

impl<F: Field> CircuitDAG<F> {
    pub fn new() -> Self {
        Self { nodes: vec![] }
    }

    pub fn build(&mut self) -> Circuit<F> {
        Circuit::new(self.nodes.clone())
    }

    pub fn new_id(&self) -> NodeId {
        NodeId(self.nodes.len())
    }

    pub fn one(&mut self) -> NodeId {
        let id = self.new_id();
        self.nodes.push(Gate::io(F::ONE));
        id
    }

    pub fn zero(&mut self) -> NodeId {
        let id = self.new_id();
        self.nodes.push(Gate::io(F::ZERO));
        id
    }
    
    pub fn input(&mut self, value: F) -> NodeId {
        let id = self.new_id();
        self.nodes.push(Gate::io(value));
        id
    }

    pub fn add(&mut self, left: NodeId, right: NodeId) -> NodeId {
        let id = self.new_id();
        self.nodes.push(Gate::add(left.0, right.0));
        id
    }

    pub fn sub(&mut self, left: NodeId, right: NodeId) -> NodeId {
        let id = self.new_id();
        self.nodes.push(Gate::sub(left.0, right.0));
        id
    }

    pub fn mul(&mut self, left: NodeId, right: NodeId) -> NodeId {
        let id = self.new_id();
        self.nodes.push(Gate::mul(left.0, right.0));
        id
    }

    pub fn assert(&mut self, address: NodeId, value: F) {
        self.nodes.push(Gate::assert(address.0, value));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{field::fermat::FermatPrimeField, compiler::circuit::circuit_satisfiability_check};

    type F = FermatPrimeField;

    #[test]
    fn test_circuit_dag_simple() {
        
        let mut c = CircuitDAG::<F>::new();

        let one = c.one();
        let three = c.input(F::from(3));
        let two = c.input(F::from(2));
        c.assert(two, F::from(2));
 
        let circuit = c.build();

        assert!(circuit_satisfiability_check(&circuit.A, &circuit.B, &circuit.C, &circuit.z, &circuit.q_m));
    }

    #[test]
    fn test_circuit_dag_false_asserts_fail() {
        
        let mut c = CircuitDAG::<F>::new();

        let one = c.one();
        let three = c.input(F::from(3));
        let two = c.input(F::from(2));
        c.assert(two, F::from(3));
 
        let circuit = c.build();

        assert!(!circuit_satisfiability_check(&circuit.A, &circuit.B, &circuit.C, &circuit.z, &circuit.q_m));
    }
}