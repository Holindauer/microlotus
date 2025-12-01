// use criterion::{criterion_group, criterion_main, Criterion};
// use microlotus::{
//     field::{fermat::FermatPrimeField, field::Field},
// };
// use rand::{SeedableRng, rngs::StdRng};

// type F = FermatPrimeField;

// fn bench_fermat_add(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let (a, b) = (F::random(&mut rng), F::random(&mut rng));
//     c.bench_function("fermat_prime_add", |bench| { bench.iter(|| a + b) });
// }

// fn bench_fermat_sub(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let (a, b) = (F::random(&mut rng), F::random(&mut rng));
//     c.bench_function("fermat_prime_sub", |bench| { bench.iter(|| a - b) });
// }

// fn bench_fermat_mul(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let (a, b) = (F::random(&mut rng), F::random(&mut rng));
//     c.bench_function("fermat_prime_mul", |bench| { bench.iter(|| a * b) });
// }

// fn bench_fermat_neg(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let a = F::random(&mut rng);
//     c.bench_function("fermat_prime_neg", |bench| { bench.iter(|| -a) });
// }

// fn bench_fermat_add_assign(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let(a, b) = (F::random(&mut rng), F::random(&mut rng));
//     c.bench_function("fermat_prime_add_assign", |bench| {
//         let mut result = a;
//         bench.iter(|| { result += b; })
//     });
// }

// fn bench_fermat_sub_assign(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let (a, b) = (F::random(&mut rng), F::random(&mut rng));
//     c.bench_function("fermat_prime_sub_assign", |bench| {
//         let mut result = a;
//         bench.iter(|| { result -= b; })
//     });
// }

// fn bench_fermat_mul_assign(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let (a, b) = (F::random(&mut rng), F::random(&mut rng));
//     c.bench_function("fermat_prime_mul_assign", |bench| {
//         let mut result = a;
//         bench.iter(|| { result *= b; })
//     });
// }

// fn bench_fermat_invert(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let a = F::random(&mut rng);
//     c.bench_function("fermat_prime_invert", |bench| {
//         bench.iter(|| a.invert())
//     });
// }

// fn bench_fermat_power(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let a = F::random(&mut rng);
//     let exponents = [2, 10, 100, 1000, 10000];
    
//     for &exp in &exponents {
//         c.bench_function(&format!("fermat_prime_power_exp{}", exp), |bench| {
//             bench.iter(|| a.power(exp))
//         });
//     }
// }

// fn bench_fermat_random(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     c.bench_function("fermat_prime_random", |bench| { bench.iter(|| F::random(&mut rng)) });
// }

// fn bench_fermat_from_bytes(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let a = F::random(&mut rng);
//     let bytes = a.to_bytes();
    
//     c.bench_function("fermat_prime_from_bytes", |bench| {
//         bench.iter(|| F::from_bytes(&bytes))
//     });
// }

// fn bench_fermat_to_bytes(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let a = F::random(&mut rng);
    
//     c.bench_function("fermat_prime_to_bytes", |bench| {
//         bench.iter(|| a.to_bytes())
//     });
// }

// fn bench_fermat_is_zero(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let zero = F::ZERO;
//     let non_zero = F::random(&mut rng);
    
//     c.bench_function("fermat_prime_is_zero_true", |bench| {
//         bench.iter(|| zero.is_zero())
//     });
    
//     c.bench_function("fermat_prime_is_zero_false", |bench| {
//         bench.iter(|| non_zero.is_zero())
//     });
// }

// fn fermat_prime_field_ops_bench(c: &mut Criterion) {
//     bench_fermat_add(c);
//     bench_fermat_sub(c);
//     bench_fermat_mul(c);
//     bench_fermat_neg(c);
//     bench_fermat_add_assign(c);
//     bench_fermat_sub_assign(c);
//     bench_fermat_mul_assign(c);
//     bench_fermat_invert(c);
//     bench_fermat_power(c);
//     bench_fermat_random(c);
//     bench_fermat_from_bytes(c);
//     bench_fermat_to_bytes(c);
//     bench_fermat_is_zero(c);
// }

// criterion_group!(benches, fermat_prime_field_ops_bench);
// criterion_main!(benches);

