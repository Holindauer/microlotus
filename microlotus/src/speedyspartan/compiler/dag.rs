use crate::{
    field::{extension_field::ExtensionField, field::Field},
    speedyspartan::compiler::{circuit::Circuit, gate::Gate},
};
use std::marker::PhantomData;

#[derive(Debug, Clone, Copy)]
pub struct Wire(pub usize);

pub struct CircuitDAG<F: Field, K: ExtensionField<F> + Field> {
    pub nodes: Vec<Gate<F>>,
    pub num_witness_contributing_nodes: usize,
    _phantom: PhantomData<K>,
}

impl<F: Field, K: ExtensionField<F> + Field> CircuitDAG<F, K> {
    pub fn new() -> Self {
        Self {
            nodes: vec![],
            num_witness_contributing_nodes: 0,
            _phantom: PhantomData,
        }
    }

    pub fn build(&mut self) -> Circuit<F, K> {
        println!("num gates prior to padding: {}", self.nodes.len());

        // pad number of gates to the next power of two
        Circuit::<F, K>::pad_gates_to_next_power_of_two(&mut self.nodes);
        println!("num gates after padding: {}", self.nodes.len());

        // build circuit from dag nodes
        let mut circuit = Circuit::<F, K>::new(self.nodes.clone());

        // pad witness and A,B,C matrix row length to next power of two
        circuit.pad_witness_to_next_power_of_two();

        circuit
    }

    #[inline]
    fn new_id(&mut self) -> Wire {
        let w = Wire(self.num_witness_contributing_nodes);
        self.num_witness_contributing_nodes += 1;
        w
    }

    pub fn one(&mut self) -> Wire {
        let out = self.new_id().0;
        assert!(
            out == 0,
            "first wire must be IO(ONE) for symbolic execution in assert gates"
        );
        self.nodes.push(Gate::io_with_out(out, F::ONE));
        Wire(out)
    }

    pub fn zero(&mut self) -> Wire {
        let out = self.new_id().0;
        self.nodes.push(Gate::io_with_out(out, F::ZERO));
        Wire(out)
    }

    pub fn input(&mut self, value: F) -> Wire {
        let out = self.new_id().0;
        self.nodes.push(Gate::io_with_out(out, value));
        Wire(out)
    }

    pub fn add(&mut self, left: Wire, right: Wire) -> Wire {
        let out = self.new_id().0;
        self.nodes.push(Gate::add_with_out(out, left.0, right.0));
        Wire(out)
    }

    pub fn sub(&mut self, left: Wire, right: Wire) -> Wire {
        let out = self.new_id().0;
        self.nodes.push(Gate::sub_with_out(out, left.0, right.0));
        Wire(out)
    }

    pub fn mul(&mut self, left: Wire, right: Wire) -> Wire {
        let out = self.new_id().0;
        self.nodes.push(Gate::mul_with_out(out, left.0, right.0));
        Wire(out)
    }

    pub fn assert_eq_wire_const(&mut self, address: Wire, value: F) -> Wire {
        let out = self.new_id().0;
        self.nodes
            .push(Gate::assert_eq_wire_const(out, address.0, value));
        Wire(out)
    }

    pub fn assert_eq_wire_wire(&mut self, left: Wire, right: Wire) {
        self.nodes.push(Gate::assert_eq_wire_wire(left.0, right.0));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{fermat::Fp257, trinomial_tower::TrinomialTower16},
        speedyspartan::compiler::circuit::circuit_satisfiability_check,
    };

    type F = Fp257;
    type K = TrinomialTower16<Fp257>;

    #[test]
    fn test_circuit_dag_assert_eq_wire_const_valid() {
        let mut c = CircuitDAG::<F, K>::new();

        let _one = c.one();
        let _three = c.input(F::from(3));
        let two = c.input(F::from(2));
        c.assert_eq_wire_const(two, F::from(2));

        assert!(circuit_satisfiability_check(&c.build()));
    }

    #[test]
    fn test_circuit_dag_assert_eq_wire_const_invalid() {
        let mut c = CircuitDAG::<F, K>::new();

        let _one = c.one();
        let _three = c.input(F::from(3));
        let two = c.input(F::from(2));
        c.assert_eq_wire_const(two, F::from(3));

        assert!(!circuit_satisfiability_check(&c.build()));
    }

    #[test]
    fn test_circuit_dag_assert_eq_wire_wire_valid() {
        let mut c = CircuitDAG::<F, K>::new();

        let _one = c.one();
        let _three = c.input(F::from(3));
        let two = c.input(F::from(2));
        c.assert_eq_wire_wire(two, two);

        assert!(circuit_satisfiability_check(&c.build()));
    }
}
