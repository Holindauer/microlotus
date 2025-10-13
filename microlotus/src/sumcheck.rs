use crate::{utils::Error, field::field::Field};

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

// Construct lagrange basis polynomials on points {0,1,2, 3}
// L0(r) = (r-1)(r-2)(r-3) / ((0-1)(0-2)(0-3)) = (r-1)(r-2)(r-3) / (-6)
// L1(r) =  r(r-2)(r-3)   / ((1-0)(1-2)(1-3)) =  r(r-2)(r-3)   / ( 2)
// L2(r) =  r(r-1)(r-3)   / ((2-0)(2-1)(2-3)) =  r(r-1)(r-3)   / (-2)
// L3(r) =  r(r-1)(r-2)   / ((3-0)(3-1)(3-2)) =  r(r-1)(r-2)   / ( 6)
#[inline(always)]
pub fn lagrange_cubic<F: Field>(r: F) -> (F, F, F, F) {
    let (one, two, three) = (F::ONE, F::ONE + F::ONE, F::ONE + F::ONE + F::ONE);     
    let six  = three + three;

    let l0 = (r - one) * (r - two) * (r - three) * (-six.invert());
    let l1 = r * (r - two) * (r - three) * two.invert(); 
    let l2 = r * (r - one) * (r - three) * (-two.invert());
    let l3 = r * (r - one) * (r - two) * six.invert();

    (l0, l1, l2, l3)
}

pub fn check_round_msg_consistency_quadratic<F: Field>(g: &[F], claim: F, challenge: F) -> F {
    assert_eq!(g.len(), 3);

    let (g0_eval, g1_eval, g2_eval) = (g[0], g[1], g[2]);

    // Ensure the round msg is consistent with the previous claim
    assert_eq!(g0_eval + g1_eval, claim, "sumcheck round msg inconsistent");

    // Interpolate g(r) from {g(0), g(1), g(2)}
    let (l0, l1, l2) = lagrange_quadratic::<F>(challenge);
    g0_eval * l0 + g1_eval * l1 + g2_eval * l2
}

// Sum-check round message consistency for a degree ≤ 3 sumcheck product
// The first two coefficients are the even/odd evaluations at the first var
// The last two are extrapolated evals off the cube at 2,3
#[inline(always)]
pub fn check_round_msg_consistency_cubic<F: Field>(g: &[F], claim: F, challenge: F) -> F {
    assert_eq!(g.len(), 4);

    assert_eq!(g[0] + g[1], claim, "sumcheck round msg inconsistent");

    // Interpolate g(r) from lagrange coefficients
    let (l0, l1, l2, l3) = lagrange_cubic::<F>(challenge);
    g[0] * l0 + g[1] * l1 + g[2] * l2 + g[3] * l3
}