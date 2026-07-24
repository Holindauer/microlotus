use crate::{core::utils::Error, field::field::Field, profile};

pub trait SumcheckProver<F: Field> {
    fn round_msg(&mut self) -> Result<Vec<F>, Error>;
    fn bind_variable(&mut self, challenge: F) -> Result<(), Error>;
    fn eval_claims(&mut self) -> Result<Vec<F>, Error>;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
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

pub fn check_round_msg_quadratic<F: Field>(g: &[F], claim: F, challenge: F) -> F {
    // check round msg is degree 2
    assert_eq!(g.len(), 3);

    // check round msg consistency with claim
    assert_eq!(g[0] + g[1], claim);

    // Interpolate g(r) from {g(0), g(1), g(2)}
    let (l0, l1, l2) = lagrange_quadratic::<F>(challenge);
    g[0] * l0 + g[1] * l1 + g[2] * l2
}

/// Sum-check round message consistency for degree ≤ 4 (quartic) univariate.
/// `g` is [g(0), g(1), g(2), g(3), g(4)].
/// Ensures g(0)+g(1) == `claim`, then returns g(r) via quartic interpolation.
#[inline(always)]
pub fn check_round_msg_quartic<F: Field>(g: &[F], claim: F, challenge: F) -> F {
    // check round msg is degree 4
    assert_eq!(g.len(), 5);

    // check round msg consistency with claim
    assert_eq!(g[0] + g[1], claim);

    let (l0, l1, l2, l3, l4) = lagrange_quartic::<F>(challenge);
    g[0] * l0 + g[1] * l1 + g[2] * l2 + g[3] * l3 + g[4] * l4
}

/// Degree-3 specialization of check_round_msg_consistency: asserts
/// g(0) + g(1) == claim and evaluates g at r by Lagrange interpolation
/// over nodes {0,1,2,3} with hardcoded barycentric denominators
/// [−6, 2, −2, 6]. `inv6` is precomputed once by [`deg3_inv6`].
pub fn check_round_msg_cubic<F: Field>(g: &[F; 4], claim: F, r: F, inv6: F) -> F {
    // check round msg is degree 3
    assert_eq!(g.len(), 4);

    // check round msg consistency with claim
    assert_eq!(g[0] + g[1], claim);

    let one = F::ONE;
    let two = one + one;
    let three = two + one;
    let w = [-inv6, three * inv6, -(three * inv6), inv6];

    let n0 = r;
    let n1 = r - one;
    let n2 = r - two;
    let n3 = r - three;

    // numerators Π_{j≠i}(r − j)
    let l0 = n1 * n2 * n3;
    let l1 = n0 * n2 * n3;
    let l2 = n0 * n1 * n3;
    let l3 = n0 * n1 * n2;

    g[0] * (w[0] * l0) + g[1] * (w[1] * l1) + g[2] * (w[2] * l2) + g[3] * (w[3] * l3)
}

pub fn deg3_inv6<F: Field>() -> F {
    let one = F::ONE;
    let six = (one + one) * (one + one + one);
    six.invert()
}

/// checks the round msg is consisten w/ claim and interpolates the evaluation at r
/// works generically over univariate round messages
pub fn check_round_msg_deg_generic<F: Field>(g: &[F], claim: F, r: F, degree: usize) -> F {
    assert_eq!(g[0] + g[1], claim);
    assert_eq!(g.len(), degree + 1);

    let mut xs = Vec::with_capacity(degree + 1);
    let mut x = F::ZERO;
    for _ in 0..degree + 1 {
        xs.push(x);
        x = x + F::ONE;
    }

    // lagrange interp
    let mut acc = F::ZERO;
    for i in 0..degree + 1 {
        let xi = xs[i];
        let mut denom = F::ONE;
        let mut num = F::ONE;
        for j in 0..degree + 1 {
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

// Generic degree 2 round message function for sumchecks of the form \sum_x a(x) b(x)
#[inline(always)]
pub fn round_msg_deg_2<F: Field>(
    a: &[F],
    b: &[F],
    fold_direction: FoldDirection,
) -> Result<Vec<F>, Error> {
    profile!("round_msg_deg_2");
    debug_assert_eq!(a.len(), b.len());

    let cur_len = a.len();
    let n_half = cur_len >> 1;

    let two = F::ONE + F::ONE;

    let (g_at_0, g_at_1, g_at_alpha) = match fold_direction {
        FoldDirection::HighToLow => {
            let (mut g_at_0, mut g_at_1, mut g_at_alpha) = (F::ZERO, F::ZERO, F::ZERO);
            for i in 0..n_half {
                let a_lo = a[i];
                let a_hi = a[n_half + i];
                let b_lo = b[i];
                let b_hi = b[n_half + i];

                let da = a_hi - a_lo;
                let db = b_hi - b_lo;

                g_at_0 += a_lo * b_lo;
                g_at_1 += a_hi * b_hi;

                let a_alpha = a_lo + two * da;
                let b_alpha = b_lo + two * db;
                g_at_alpha += a_alpha * b_alpha;
            }

            (g_at_0, g_at_1, g_at_alpha)
        }
        FoldDirection::LowToHigh => {
            let (mut g_at_0, mut g_at_1, mut g_at_alpha) = (F::ZERO, F::ZERO, F::ZERO);
            for i in 0..n_half {
                let a_lo = a[i << 1];
                let a_hi = a[(i << 1) | 1];
                let b_lo = b[i << 1];
                let b_hi = b[(i << 1) | 1];

                let da = a_hi - a_lo;
                let db = b_hi - b_lo;

                g_at_0 += a_lo * b_lo;
                g_at_1 += a_hi * b_hi;

                let a_alpha = a_lo + two * da;
                let b_alpha = b_lo + two * db;
                g_at_alpha += a_alpha * b_alpha;
            }

            (g_at_0, g_at_1, g_at_alpha)
        }
    };

    Ok(vec![g_at_0, g_at_1, g_at_alpha])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::FalconOddPrimeTower16;
    use rand::{SeedableRng, rngs::StdRng};

    #[test]
    fn test_deg3_matches_generic() {
        type F = FalconOddPrimeTower16;
        let mut rng = StdRng::seed_from_u64(7);
        let inv6 = deg3_inv6::<F>();
        for _ in 0..200 {
            let g0 = F::random(&mut rng);
            let g1 = F::random(&mut rng);
            let g2 = F::random(&mut rng);
            let g3 = F::random(&mut rng);
            let g = [g0, g1, g2, g3];
            let claim = g0 + g1;
            let r = F::random(&mut rng);
            let via_deg3 = check_round_msg_cubic(&g, claim, r, inv6);
            let via_generic = check_round_msg_deg_generic(&g, claim, r, 3);
            assert_eq!(via_deg3, via_generic);
        }
    }
}
