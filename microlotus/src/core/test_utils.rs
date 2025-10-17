use crate::field::field::Field;
use rand::Rng;

#[inline(always)]
pub fn random_mle<F: Field>(r: &mut impl Rng, n_vars: usize) -> Vec<F> {
    (0..(1 << n_vars)).map(|_| F::random(r)).collect()
}
