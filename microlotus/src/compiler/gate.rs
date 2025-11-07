use crate::field::field::Field;

#[derive(Debug, PartialEq, Clone, Copy)]
pub enum Op { Add, Sub, Mul, IO, AssertEqWireConst, AssertEqWireWire }

#[derive(Debug, Clone, Copy)]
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

    pub fn sub(left_address: usize, right_address: usize) -> Self {
        Self { 
            op: Op::Sub, 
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

    pub fn io(value: F) -> Self {
        Self { 
            op: Op::IO, 
            left_address: None, 
            right_address: None, 
            value: Some(value) 
        }
    }

    // assert checks that a value at an address is equal to a given value
    pub fn assert_eq_wire_const(address: usize, value: F) -> Self {
        Self { 
            op: Op::AssertEqWireConst, 
            left_address: Some(address), 
            right_address: None, 
            value: Some(value) 
        }
    }

    // assert checks that a value at an address is equal to a given value
    pub fn assert_eq_wire_wire(address_left: usize, address_right: usize) -> Self {
        Self { 
            op: Op::AssertEqWireWire, 
            left_address: Some(address_left), 
            right_address: Some(address_right), 
            value: None 
        }
    }
}