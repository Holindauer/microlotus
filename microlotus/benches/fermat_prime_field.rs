use criterion::{Criterion, criterion_group, criterion_main};
use microlotus::field::{fermat::Fp257, field::Field};
use rand::{SeedableRng, rngs::StdRng};

type F = Fp257;

fn fermat_prime_field_ops_bench(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    let (a, b) = (F::random(&mut rng), F::random(&mut rng));

    c.bench_function("add", |bench| bench.iter(|| a + b));
    c.bench_function("sub", |bench| bench.iter(|| a - b));
    c.bench_function("mul", |bench| bench.iter(|| a * b));
    c.bench_function("neg", |bench| bench.iter(|| -a));
    c.bench_function("invert", |bench| bench.iter(|| a.invert()));
    c.bench_function("power_1000", |bench| bench.iter(|| a.power(1000)));
    c.bench_function("to_bytes", |bench| bench.iter(|| a.to_bytes()));
    c.bench_function("from_bytes", |bench| {
        let bytes = a.to_bytes();
        bench.iter(|| F::from_bytes(&bytes))
    });
}

criterion_group!(benches, fermat_prime_field_ops_bench);
criterion_main!(benches);
