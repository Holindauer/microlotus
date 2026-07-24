use crate::field::field::Field;
use rand::Rng;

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

pub fn random_point<F: Field>(rng: &mut impl Rng, n_vars: usize) -> Vec<F> {
    (0..n_vars).map(|_| F::random(rng)).collect::<Vec<F>>()
}

pub fn random_bytes(count: usize) -> Vec<Vec<u8>> {
    let mut rng = rand::rng();
    (0..count)
        .map(|_| {
            let len = rng.random_range(10..50);
            (0..len).map(|_| rng.random_range(0..=255u8)).collect()
        })
        .collect()
}
