use crate::{field::{extension_field::ExtensionField, field::Field}, compiler::{circuit::Circuit, gate::Gate}};
use std::marker::PhantomData;

#[derive(Debug, Clone, Copy)]
pub struct Wire(pub usize);

// directed acyclic gate graph
pub struct CircuitDAG<F: Field, K: ExtensionField<F> + Field> {
    pub nodes: Vec<Gate<F>>,
    _phantom: PhantomData<K>,
}

impl<F: Field, K: ExtensionField<F> + Field> CircuitDAG<F, K> {
    pub fn new() -> Self {
        Self { nodes: vec![], _phantom: PhantomData }
    }

    pub fn build(&mut self) -> Circuit<F, K> {
        Circuit::<F, K>::new(self.nodes.clone())
    }

    pub fn new_id(&self) -> Wire {
        Wire(self.nodes.len())
    }

    pub fn one(&mut self) -> Wire {
        let id = self.new_id();
        self.nodes.push(Gate::io(F::ONE));
        id
    }

    pub fn zero(&mut self) -> Wire {
        let id = self.new_id();
        self.nodes.push(Gate::io(F::ZERO));
        id
    }
    
    pub fn input(&mut self, value: F) -> Wire {
        let id = self.new_id();
        self.nodes.push(Gate::io(value));
        id
    }

    pub fn add(&mut self, left: Wire, right: Wire) -> Wire {
        let id = self.new_id();
        self.nodes.push(Gate::add(left.0, right.0));
        id
    }

    pub fn sub(&mut self, left: Wire, right: Wire) -> Wire {
        let id = self.new_id();
        self.nodes.push(Gate::sub(left.0, right.0));
        id
    }

    pub fn mul(&mut self, left: Wire, right: Wire) -> Wire {
        let id = self.new_id();
        self.nodes.push(Gate::mul(left.0, right.0));
        id
    }

    pub fn assert_eq_wire_const(&mut self, address: Wire, value: F) {
        self.nodes.push(Gate::assert_eq_wire_const(address.0, value));
    }

    pub fn assert_eq_wire_wire(&mut self, left: Wire, right: Wire) {
        self.nodes.push(Gate::assert_eq_wire_wire(left.0, right.0));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{field::{fermat::FermatPrimeField, fermat_tower::FermatTower}, compiler::circuit::circuit_satisfiability_check_slow};

    type F = FermatPrimeField;
    type K = FermatTower<FermatPrimeField>;

    #[test]
    fn test_circuit_dag_assert_eq_wire_const_valid() {
        
        let mut c = CircuitDAG::<F, K>::new();

        let _one = c.one();
        let _three = c.input(F::from(3));
        let two = c.input(F::from(2));
        c.assert_eq_wire_const(two, F::from(2));
 
        let circuit = c.build();

        assert!(circuit_satisfiability_check_slow(&circuit));
    }

    #[test]
    fn test_circuit_dag_assert_eq_wire_const_invalid() {
        
        let mut c = CircuitDAG::<F, K>::new();

        let _one = c.one();
        let _three = c.input(F::from(3));
        let two = c.input(F::from(2));
        c.assert_eq_wire_const(two, F::from(3));
 
        let circuit = c.build();

        assert!(!circuit_satisfiability_check_slow(&circuit));
    }

    #[test]
    fn test_circuit_dag_assert_eq_wire_wire_valid() {
        
        let mut c = CircuitDAG::<F, K>::new();

        let _one = c.one();
        let _three = c.input(F::from(3));
        let two = c.input(F::from(2));
        c.assert_eq_wire_wire(two, two);
 
        let circuit = c.build();

        assert!(circuit_satisfiability_check_slow(&circuit));
    }
}