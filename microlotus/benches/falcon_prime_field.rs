//! Falcon prime field (`q = 12289`) microbenchmarks.
//!
//! Compares canonical vs Montgomery representations, plus a reduction-primitive
//! shootout over Falcon-1024-sized arrays.

use criterion::{Criterion, black_box, criterion_group, criterion_main};
use microlotus::field::falcon::{
    Fp12289, Fp12289Mont, barrett_reduce, barrett_reduce_signed, kred, kred_2x, montgomery_reduce,
    montymul, reduce_rem,
};
use microlotus::field::field::Field;
use rand::{Rng, SeedableRng, rngs::StdRng};

const Q: u16 = 12289;
const N: usize = 1024;

fn bench_field_ops<F: Field>(c: &mut Criterion, tag: &str) {
    let mut rng = StdRng::seed_from_u64(0);
    let a = F::random(&mut rng);
    let b = F::random(&mut rng);

    c.bench_function(&format!("{tag}_add"), |bn| {
        bn.iter(|| black_box(a) + black_box(b))
    });
    c.bench_function(&format!("{tag}_mul"), |bn| {
        bn.iter(|| black_box(a) * black_box(b))
    });
    c.bench_function(&format!("{tag}_invert"), |bn| {
        bn.iter(|| black_box(a).invert())
    });
}

fn bench_pointwise_mul<F: Field>(c: &mut Criterion, tag: &str) {
    let mut rng = StdRng::seed_from_u64(1);
    let xs: Vec<F> = (0..N).map(|_| F::random(&mut rng)).collect();
    let ys: Vec<F> = (0..N).map(|_| F::random(&mut rng)).collect();
    c.bench_function(&format!("{tag}_pointwise_mul_{N}"), |bn| {
        bn.iter(|| {
            let mut acc = F::ZERO;
            for i in 0..N {
                acc = acc + black_box(xs[i]) * black_box(ys[i]);
            }
            acc
        })
    });
}

fn bench_reductions(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(2);
    let products: Vec<u32> = (0..N)
        .map(|_| {
            let a = rng.random_range(0..Q) as u32;
            let b = rng.random_range(0..Q) as u32;
            a * b
        })
        .collect();
    let pairs: Vec<(u16, u16)> = (0..N)
        .map(|_| (rng.random_range(0..Q), rng.random_range(0..Q)))
        .collect();
    let signed: Vec<i32> = products.iter().map(|&x| x as i32 - (1 << 27)).collect();

    c.bench_function("reduce_rem", |bn| {
        bn.iter(|| {
            let mut acc = 0u32;
            for &x in &products {
                acc = acc.wrapping_add(reduce_rem(black_box(x)) as u32);
            }
            acc
        })
    });
    c.bench_function("barrett_reduce", |bn| {
        bn.iter(|| {
            let mut acc = 0u32;
            for &x in &products {
                acc = acc.wrapping_add(barrett_reduce(black_box(x)) as u32);
            }
            acc
        })
    });
    c.bench_function("montgomery_reduce", |bn| {
        bn.iter(|| {
            let mut acc = 0u32;
            for &x in &products {
                acc = acc.wrapping_add(montgomery_reduce(black_box(x)) as u32);
            }
            acc
        })
    });
    c.bench_function("montymul", |bn| {
        bn.iter(|| {
            let mut acc = 0u32;
            for &(a, b) in &pairs {
                acc = acc.wrapping_add(montymul(black_box(a), black_box(b)) as u32);
            }
            acc
        })
    });
    c.bench_function("kred", |bn| {
        bn.iter(|| {
            let mut acc = 0i32;
            for &x in &products {
                acc = acc.wrapping_add(kred(black_box(x as i32)));
            }
            acc
        })
    });
    c.bench_function("kred_2x", |bn| {
        bn.iter(|| {
            let mut acc = 0i32;
            for &x in &products {
                acc = acc.wrapping_add(kred_2x(black_box(x as i32)));
            }
            acc
        })
    });
    c.bench_function("barrett_reduce_signed", |bn| {
        bn.iter(|| {
            let mut acc = 0i32;
            for &x in &signed {
                acc = acc.wrapping_add(barrett_reduce_signed(black_box(x)));
            }
            acc
        })
    });
}

fn falcon_prime_field_bench(c: &mut Criterion) {
    bench_field_ops::<Fp12289>(c, "canonical");
    bench_field_ops::<Fp12289Mont>(c, "montgomery");
    bench_pointwise_mul::<Fp12289>(c, "canonical");
    bench_pointwise_mul::<Fp12289Mont>(c, "montgomery");
    bench_reductions(c);
}

criterion_group!(benches, falcon_prime_field_bench);
criterion_main!(benches);
