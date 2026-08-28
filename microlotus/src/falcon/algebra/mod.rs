//! Shared Falcon algebra used by both prover and verifier.

pub mod certificate;
pub mod crt;
pub mod norm;

use crate::field::tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield};

/// `Σ_i w_i · s_i` where the `w_i` live in the tower extension and the `s_i` in
/// its prime subfield.
///
/// Scaling a tower element by a subfield scalar is a coefficientwise multiply,
/// so the terms accumulate into the tower's delayed-reduction accumulator and
/// pay one reduction per `ACC_MUL_CAP` additions instead of one per term. This
/// replaces `w * K::lift(s)`, which does a full extension multiply.
pub fn scale_subfield_sum<F, K>(terms: impl IntoIterator<Item = (K, F)>) -> K
where
    F: OddPrimeTowerSubfield,
    K: OddPrimeTowerExtension<F>,
{
    let mut total = K::ZERO;
    let mut acc = K::zero_acc();
    let mut pending = 0usize;
    for (w, s) in terms {
        K::scale_subfield_acc(&w, s, &mut acc);
        pending += 1;
        if pending == K::ACC_MUL_CAP {
            total += K::reduce_acc(&acc);
            acc = K::zero_acc();
            pending = 0;
        }
    }
    if pending > 0 {
        total += K::reduce_acc(&acc);
    }
    total
}
