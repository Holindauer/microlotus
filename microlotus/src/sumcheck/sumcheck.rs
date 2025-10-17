use crate::{core::utils::Error, field::field::Field};

pub trait SumcheckProver<F: Field> {
    fn execute(&mut self) -> Result<Vec<F>, Error>;
    fn fold(&mut self, challenge: F) -> Result<(), Error>;
    fn finalize(self) -> Result<Vec<F>, Error>;
}

#[derive(Clone, Copy, Debug)]
pub enum FoldDirection {
    HighToLow,
    LowToHigh,
}

// Construct lagrange basis polynomials on points {0,1,2}
// L0(r) = (r-1)(r-2) / 2
// L1(r) =  r(r-2)   / (1-2)
// Lα(r)  =  r(r-1)  / (2(2-1))
#[inline(always)]     
pub fn lagrange_quadratic<F: Field>(r: F) -> (F, F, F) {
    let two = F::ONE + F::ONE;
    let l0 = (r - F::ONE) * (r - two) * two.invert();
    let l1 = r * (r - two) * (F::ONE - two).invert();
    let la = r * (r - F::ONE) * (two * (two - F::ONE)).invert();

    (l0, l1, la)
}

/// Construct Lagrange basis polynomials on points {0,1,2,3,4}.
/// Returns (L0(r), L1(r), L2(r), L3(r), L4(r)) 
#[inline(always)]
pub fn lagrange_quartic<F: Field>(r: F) -> (F, F, F, F, F) {
    let (one, two, three) = (F::ONE, F::ONE + F::ONE, F::ONE + F::ONE + F::ONE);
    let (four, six) = (two + two, three + three); 
    let twenty_four = six * four;

    let l0 = (r - one) * (r - two) * (r - three) * (r - four) * twenty_four.invert();
    let l1 = r * (r - two) * (r - three) * (r - four) * (-six).invert();
    let l2 = r * (r - one) * (r - three) * (r - four) * four.invert();
    let l3 = r * (r - one) * (r - two)   * (r - four) * (-six).invert();
    let l4 = r * (r - one) * (r - two)   * (r - three) * twenty_four.invert();

    (l0, l1, l2, l3, l4)
}

pub fn check_round_msg_consistency_quadratic<F: Field>(g: &[F], claim: F, challenge: F) -> F {
    assert_eq!(g.len(), 3);

    // check round msg consistency
    assert_eq!(g[0] + g[1], claim);

    // Interpolate g(r) from {g(0), g(1), g(2)}
    let (l0, l1, l2) = lagrange_quadratic::<F>(challenge);
    g[0] * l0 + g[1] * l1 + g[2] * l2
}

/// Sum-check round message consistency for degree ≤ 4 (quartic) univariate.
/// `g` is [g(0), g(1), g(2), g(3), g(4)].
/// Ensures g(0)+g(1) == `claim`, then returns g(r) via quartic interpolation.
#[inline(always)]
pub fn check_round_msg_consistency_quartic<F: Field>(g: &[F], claim: F, challenge: F) -> F {
    assert_eq!(g.len(), 5);

    // check round msg consistency
    assert_eq!(g[0] + g[1], claim);

    let (l0, l1, l2, l3, l4) = lagrange_quartic::<F>(challenge);
    g[0]*l0 + g[1]*l1 + g[2]*l2 + g[3]*l3 + g[4]*l4
}
