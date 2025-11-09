use crate::field::field::Field;

/// Gate abstraction for circuit building
/// Gates can either contribute to the witness/io vector, or reference prior gates
#[derive(Debug, Clone)]
pub enum Gate<F: Field> {
    IO { wire: usize, value: F },                             // contributes result to z[wire]
    Add { wire: usize, l: usize, r: usize },                  // contributes result to z[wire]
    Sub { wire: usize, l: usize, r: usize },                  // contributes result to z[wire]
    Mul { wire: usize, l: usize, r: usize },                  // contributes result to z[wire]
    AssertEqWireConst { wire: usize, addr: usize, value: F }, // contributes const to z[wire]
    AssertEqWireWire  { l: usize, r: usize },                 // no z contribution
}

impl<F: Field> Gate<F> {
    #[inline] 
    pub fn io_with_out(wire: usize, value: F) -> Self { 
        Self::IO { wire, value } 
    }

    #[inline] 
    pub fn add_with_out(wire: usize, l: usize, r: usize) -> Self { 
        Self::Add { wire, l, r } 
    }

    #[inline] 
    pub fn sub_with_out(wire: usize, l: usize, r: usize) -> Self {
        Self::Sub { wire, l, r } 
    }

    #[inline] 
    pub fn mul_with_out(wire: usize, l: usize, r: usize) -> Self { 
        Self::Mul { wire, l, r } 
    }

    #[inline] 
    pub fn assert_eq_wire_const(wire: usize, addr: usize, value: F) -> Self { 
        Self::AssertEqWireConst { wire, addr, value } 
    }

    #[inline] 
    pub fn assert_eq_wire_wire(l: usize, r: usize) -> Self {
        Self::AssertEqWireWire { l, r }
    }
}
