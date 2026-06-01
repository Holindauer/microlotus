//! Benchmarks for the Falcon prime field `F_q`, `q = 12289`.
//!
//! Two things are measured:
//!  1. Standard field ops for both representations (`Fp12289` canonical vs
//!     `Fp12289Mont` Montgomery), so the multiply paths can be compared.
//!  2. A "reduction shootout": raw throughput of each reduction primitive over a
//!     fixed array, to identify the single fastest reduction empirically.

use criterion::{Criterion, black_box, criterion_group, criterion_main};
use microlotus::field::falcon::{
    Fp12289, Fp12289Mont, barrett_reduce, barrett_reduce_signed, kred, kred_2x, montgomery_reduce,
    montymul, reduce_rem,
};
use microlotus::field::field::Field;
use rand::{Rng, SeedableRng, rngs::StdRng};

const Q: u16 = 12289;
const N: usize = 1024; // a Falcon-1024 polynomial's worth of coefficients

fn rand_field<F: Field>(rng: &mut StdRng) -> F {
    F::random(rng)
}

// ----------------------------------------------------------------------------
// Standard single-op benchmarks, parameterized over the field representation.
// ----------------------------------------------------------------------------

fn bench_field_ops<F: Field>(c: &mut Criterion, tag: &str) {
    let mut rng = StdRng::seed_from_u64(0);
    let a: F = rand_field(&mut rng);
    let b: F = rand_field(&mut rng);

    c.bench_function(&format!("{tag}_add"), |bn| bn.iter(|| black_box(a) + black_box(b)));
    c.bench_function(&format!("{tag}_sub"), |bn| bn.iter(|| black_box(a) - black_box(b)));
    c.bench_function(&format!("{tag}_mul"), |bn| bn.iter(|| black_box(a) * black_box(b)));
    c.bench_function(&format!("{tag}_neg"), |bn| bn.iter(|| -black_box(a)));
    c.bench_function(&format!("{tag}_invert"), |bn| bn.iter(|| black_box(a).invert()));

    for &exp in &[10u32, 1000, 10000] {
        c.bench_function(&format!("{tag}_power_exp{exp}"), |bn| {
            bn.iter(|| black_box(a).power(black_box(exp)))
        });
    }
}

// A realistic chained workload: pointwise product of two length-N vectors,
// accumulated. This is where the Montgomery representation should win, since it
// never leaves the Montgomery domain between multiplications.
fn bench_pointwise_mul<F: Field>(c: &mut Criterion, tag: &str) {
    let mut rng = StdRng::seed_from_u64(1);
    let xs: Vec<F> = (0..N).map(|_| rand_field(&mut rng)).collect();
    let ys: Vec<F> = (0..N).map(|_| rand_field(&mut rng)).collect();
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

// ----------------------------------------------------------------------------
// Reduction shootout: throughput of each primitive over a fixed array.
// ----------------------------------------------------------------------------

fn bench_reductions(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(2);
    // Products of two reduced elements: the inputs a real `mul` must reduce.
    let products: Vec<u32> = (0..N)
        .map(|_| {
            let a = rng.random_range(0..Q) as u32;
            let b = rng.random_range(0..Q) as u32;
            a * b
        })
        .collect();
    // Reduced pairs for montymul (operates on two reduced operands directly).
    let pairs: Vec<(u16, u16)> = (0..N)
        .map(|_| (rng.random_range(0..Q), rng.random_range(0..Q)))
        .collect();
    let signed: Vec<i32> = products.iter().map(|&x| x as i32 - (1 << 27)).collect();

    // Field-multiply head-to-head: each computes a fully-reduced a*b mod q from
    // two reduced operands, so the multiply cost is included and identical; the
    // only difference is the reduction. (montymul yields a Montgomery-domain
    // result, included for reference.)
    c.bench_function("fieldmul_rem_array", |bn| {
        bn.iter(|| {
            let mut acc = 0u32;
            for &(a, b) in &pairs {
                acc = acc.wrapping_add(reduce_rem(black_box(a) as u32 * black_box(b) as u32) as u32);
            }
            acc
        })
    });
    c.bench_function("fieldmul_barrett_array", |bn| {
        bn.iter(|| {
            let mut acc = 0u32;
            for &(a, b) in &pairs {
                acc = acc
                    .wrapping_add(barrett_reduce(black_box(a) as u32 * black_box(b) as u32) as u32);
            }
            acc
        })
    });

    c.bench_function("reduce_rem_array", |bn| {
        bn.iter(|| {
            let mut acc = 0u32;
            for &x in &products {
                acc = acc.wrapping_add(reduce_rem(black_box(x)) as u32);
            }
            acc
        })
    });
    c.bench_function("barrett_reduce_array", |bn| {
        bn.iter(|| {
            let mut acc = 0u32;
            for &x in &products {
                acc = acc.wrapping_add(barrett_reduce(black_box(x)) as u32);
            }
            acc
        })
    });
    c.bench_function("montgomery_reduce_array", |bn| {
        bn.iter(|| {
            let mut acc = 0u32;
            for &x in &products {
                acc = acc.wrapping_add(montgomery_reduce(black_box(x)) as u32);
            }
            acc
        })
    });
    c.bench_function("montymul_array", |bn| {
        bn.iter(|| {
            let mut acc = 0u32;
            for &(a, b) in &pairs {
                acc = acc.wrapping_add(montymul(black_box(a), black_box(b)) as u32);
            }
            acc
        })
    });
    c.bench_function("kred_array", |bn| {
        bn.iter(|| {
            let mut acc = 0i32;
            for &x in &products {
                acc = acc.wrapping_add(kred(black_box(x as i32)));
            }
            acc
        })
    });
    c.bench_function("kred_2x_array", |bn| {
        bn.iter(|| {
            let mut acc = 0i32;
            for &x in &products {
                acc = acc.wrapping_add(kred_2x(black_box(x as i32)));
            }
            acc
        })
    });
    c.bench_function("barrett_reduce_signed_array", |bn| {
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
    bench_field_ops::<Fp12289>(c, "falcon_canonical");
    bench_field_ops::<Fp12289Mont>(c, "falcon_montgomery");
    bench_pointwise_mul::<Fp12289>(c, "falcon_canonical");
    bench_pointwise_mul::<Fp12289Mont>(c, "falcon_montgomery");
    bench_reductions(c);
}

criterion_group!(benches, falcon_prime_field_bench);
criterion_main!(benches);
