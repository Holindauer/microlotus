// use criterion::{criterion_group, criterion_main, Criterion};
// use microlotus::{
//     field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field, extension_field::ExtensionField},
// };
// use rand::{SeedableRng, rngs::StdRng};

// type F = FermatPrimeField;
// type K = FermatTower<FermatPrimeField>;

// fn bench_add(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let (a, b) = (K::random(&mut rng), K::random(&mut rng));
//     c.bench_function("fermat_tower_add", |bench| {  bench.iter(|| a + b) });
// }

// fn bench_sub(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let (a, b) = (K::random(&mut rng), K::random(&mut rng));
//     c.bench_function("fermat_tower_sub", |bench| { bench.iter(|| a - b) });
// }

// fn bench_mul(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let (a, b) = (K::random(&mut rng), K::random(&mut rng));
//     c.bench_function("fermat_tower_mul", |bench| { bench.iter(|| a * b) });
// }

// fn bench_neg(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let a = K::random(&mut rng);
//     c.bench_function("fermat_tower_neg", |bench| { bench.iter(|| -a) });
// }

// fn bench_add_assign(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let (a, b) = (K::random(&mut rng), K::random(&mut rng));
//     c.bench_function("fermat_tower_add_assign", |bench| {
//         let mut result = a;
//         bench.iter(|| { result += b; })
//     });
// }

// fn bench_sub_assign(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let (a, b) = (K::random(&mut rng), K::random(&mut rng));
//     c.bench_function("fermat_tower_sub_assign", |bench| {
//         let mut result = a;
//         bench.iter(|| { result -= b; })
//     });
// }

// fn bench_mul_assign(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let (a, b) = (K::random(&mut rng), K::random(&mut rng));
//     c.bench_function("fermat_tower_mul_assign", |bench| {
//         let mut result = a;
//         bench.iter(|| { result *= b; })
//     });
// }

// fn bench_invert(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let a = K::random(&mut rng);
//     c.bench_function("fermat_tower_invert", |bench| { bench.iter(|| a.invert()) });
// }

// fn bench_power(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let a = K::random(&mut rng);
//     let exponents = [2, 10, 100, 1000, 10000];
//     for &exp in &exponents {
//         c.bench_function(&format!("fermat_tower_power_exp{}", exp), |bench| {
//             bench.iter(|| a.power(exp))
//         });
//     }
// }

// fn bench_random(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     c.bench_function("fermat_tower_random", |bench| { bench.iter(|| K::random(&mut rng)) });
// }

// fn bench_from_bytes(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let a = K::random(&mut rng);
//     let bytes = a.to_bytes();
//     c.bench_function("fermat_tower_from_bytes", |bench| { bench.iter(|| K::from_bytes(&bytes)) });
// }

// fn bench_to_bytes(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let a = K::random(&mut rng);
//     c.bench_function("fermat_tower_to_bytes", |bench| { bench.iter(|| a.to_bytes()) });
// }

// fn bench_is_zero(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let zero = K::ZERO;
//     let non_zero = K::random(&mut rng);
//     c.bench_function("fermat_tower_is_zero_true", |bench| { bench.iter(|| zero.is_zero()) });
//     c.bench_function("fermat_tower_is_zero_false", |bench| { bench.iter(|| non_zero.is_zero()) });
// }

// fn bench_lift(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let f = F::random(&mut rng);
//     c.bench_function("fermat_tower_lift", |bench| { bench.iter(|| K::lift(f)) });
// }

// fn bench_basis_decompose(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let k = K::random(&mut rng);
    
//     c.bench_function("fermat_tower_basis_decompose", |bench| {
//         bench.iter(|| K::basis_decompose(k).collect::<Vec<F>>())
//     });
// }

// fn bench_recombine_bases(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let bases: Vec<F> = (0..16).map(|_| F::random(&mut rng)).collect();
    
//     c.bench_function("fermat_tower_recombine_bases", |bench| {
//         bench.iter(|| K::recombine_bases(bases.clone()))
//     });
// }

// fn fermat_tower_field_ops_bench(c: &mut Criterion) {
//     bench_add(c);
//     bench_sub(c);
//     bench_mul(c);
//     bench_neg(c);
//     bench_add_assign(c);
//     bench_sub_assign(c);
//     bench_mul_assign(c);
//     bench_invert(c);
//     bench_power(c);
//     bench_random(c);
//     bench_from_bytes(c);
//     bench_to_bytes(c);
//     bench_is_zero(c);
//     bench_lift(c);
//     bench_basis_decompose(c);
//     bench_recombine_bases(c);
// }

// criterion_group!(benches, fermat_tower_field_ops_bench);
// criterion_main!(benches);

