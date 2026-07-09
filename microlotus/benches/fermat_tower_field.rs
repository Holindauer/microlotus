use criterion::{Criterion, criterion_group, criterion_main};
use microlotus::field::{
    extension_field::ExtensionField, fermat::Fp257, field::Field, tower::TrinomialTower16,
};
use rand::{SeedableRng, rngs::StdRng};

type F = Fp257;
type K = TrinomialTower16<Fp257>;

fn fermat_tower_field_ops_bench(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    let (a, b) = (K::random(&mut rng), K::random(&mut rng));
    let f = F::random(&mut rng);
    let bases: Vec<F> = (0..16).map(|_| F::random(&mut rng)).collect();

    c.bench_function("add", |bench| bench.iter(|| a + b));
    c.bench_function("sub", |bench| bench.iter(|| a - b));
    c.bench_function("mul", |bench| bench.iter(|| a * b));
    c.bench_function("neg", |bench| bench.iter(|| -a));
    c.bench_function("invert", |bench| bench.iter(|| a.invert()));
    c.bench_function("power_1000", |bench| bench.iter(|| a.power(1000)));
    c.bench_function("lift", |bench| bench.iter(|| K::lift(f)));
    c.bench_function("basis_decompose", |bench| {
        bench.iter(|| K::basis_decompose(a).collect::<Vec<F>>())
    });
    c.bench_function("recombine_bases", |bench| {
        bench.iter(|| K::recombine_bases(bases.clone()))
    });
    c.bench_function("to_bytes", |bench| bench.iter(|| a.to_bytes()));
    c.bench_function("from_bytes", |bench| {
        let bytes = a.to_bytes();
        bench.iter(|| K::from_bytes(&bytes))
    });
}

criterion_group!(benches, fermat_tower_field_ops_bench);
criterion_main!(benches);
