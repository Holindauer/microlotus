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
    let l3 = r * (r - one) * (r - two) * (r - four) * (-six).invert();
    let l4 = r * (r - one) * (r - two) * (r - three) * twenty_four.invert();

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
    g[0] * l0 + g[1] * l1 + g[2] * l2 + g[3] * l3 + g[4] * l4
}

/// checks the round msg is consisten w/ claim and interpolates the evaluation at r
/// works generically over univariate round messages
pub fn check_round_msg_consistency_deg_generic<F: Field>(g: &[F], claim: F, r: F) -> F {
    assert_eq!(g[0] + g[1], claim);
    interp_round_msg(g, r)
}

/// Lagrange-interpolates a univariate round message given as evaluations
/// [g(0), ..., g(deg)] at the challenge r, without any claim consistency check.
pub fn interp_round_msg<F: Field>(g: &[F], r: F) -> F {
    let m = g.len();

    let mut xs = Vec::with_capacity(m);
    let mut x = F::ZERO;
    for _ in 0..m {
        xs.push(x);
        x = x + F::ONE;
    }

    // lagrange interp
    let mut acc = F::ZERO;
    for i in 0..m {
        let xi = xs[i];
        let mut denom = F::ONE;
        let mut num = F::ONE;
        for j in 0..m {
            if i == j {
                continue;
            }
            let xj = xs[j];
            denom = denom * (xi - xj);
            num = num * (r - xj);
        }
        let li = num * denom.invert();
        acc = acc + g[i] * li;
    }
    acc
}
