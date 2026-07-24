use crate::field::field::Field;
use rand::Rng;
use std::{
    process,
    time::{SystemTime, UNIX_EPOCH},
};

pub fn random_mle<F: Field>(rng: &mut impl Rng, n_vars: usize) -> Vec<F> {
    (0..(1 << n_vars)).map(|_| F::random(rng)).collect()
}

pub fn random_mles<F: Field>(rng: &mut impl Rng, n_vars: usize, num_mles: usize) -> Vec<Vec<F>> {
    (0..num_mles)
        .map(|_| {
            (0..(1 << n_vars))
                .map(|_| F::random(rng))
                .collect::<Vec<F>>()
        })
        .collect::<Vec<Vec<F>>>()
}

pub fn random_eval_point<F: Field>(rng: &mut impl Rng, n_vars: usize) -> Vec<F> {
    (0..n_vars).map(|_| F::random(rng)).collect::<Vec<F>>()
}