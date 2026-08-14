use criterion::{Criterion, criterion_group, criterion_main};
use microlotus::{
    core::{test_utils::random_mle, utils::*},
    field::{fermat::Fp257, field::Field, tower::TrinomialTower16},
    iopp::{fri::fold_codeword_high_to_low, random_foldable_codes::RandomFoldableCode},
};
use rand::{SeedableRng, rngs::StdRng};

type F = Fp257;
type K = TrinomialTower16<Fp257>;

fn utils_bench(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);

    for &size in &[1_000, 10_000, 100_000] {
        let a: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
        let b: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
        c.bench_function(&format!("inner_product_{size}"), |bench| {
            bench.iter(|| inner_product(&a, &b))
        });
        c.bench_function(&format!("serialize_field_elements_{size}"), |b| {
            b.iter(|| serialize_field_elements(&a))
        });
    }

    for &n_vars in &[8, 12, 16] {
        let challenges: Vec<F> = (0..n_vars).map(|_| F::random(&mut rng)).collect();
        c.bench_function(&format!("tensor_expand_{n_vars}"), |b| {
            b.iter(|| tensor_expand(&challenges))
        });
        c.bench_function(&format!("eq_r_eval_{n_vars}"), |b| {
            b.iter(|| eq_r_eval(&challenges, &challenges))
        });

        let mle = random_mle::<F>(&mut rng, n_vars);
        let challenge = F::random(&mut rng);
        c.bench_function(&format!("fold_mle_high_to_low_{n_vars}"), |bench| {
            bench.iter(|| {
                let mut mle = mle.clone();
                fold_mle_high_to_low(&mut mle, challenge);
                mle
            })
        });
        c.bench_function(&format!("fold_mle_low_to_high_{n_vars}"), |bench| {
            bench.iter(|| {
                let mut mle = mle.clone();
                fold_mle_low_to_high(&mut mle, challenge);
                mle
            })
        });
    }

    const INV_LOG_RATE: usize = 1;
    for &log_n in &[8, 12] {
        let encoding_scheme = RandomFoldableCode::<K>::new(log_n, INV_LOG_RATE, &mut rng);
        let values: Vec<K> = (0..(1 << log_n)).map(|_| K::random(&mut rng)).collect();
        let challenge = K::random(&mut rng);
        c.bench_function(&format!("fold_codeword_high_to_low_{log_n}"), |bench| {
            bench.iter(|| {
                let mut values = values.clone();
                fold_codeword_high_to_low(&mut values, challenge, &encoding_scheme, 0, log_n);
                values
            })
        });
    }
}

criterion_group!(benches, utils_bench);
criterion_main!(benches);
