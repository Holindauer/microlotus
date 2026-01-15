use crate::{
    compiler::{dag::{CircuitDAG, Wire}, circuit::Circuit},
    field::{fermat::Fp257, tower::Tower16},
    circuits::swifft::reference::bit_reverse,
};

// Field is hardcoded due to the SWIFFT spec
type F = Fp257;
type K = Tower16<F>;

pub struct FCirculantRingMul { c: CircuitDAG<F, K> }

pub struct NegacyclicConvRingMul { c: CircuitDAG<F, K>}

pub struct SumcheckRingMul { c: CircuitDAG<F, K>}

#[cfg(test)]
mod tests {
    use super::*;
}