use criterion::{Criterion, criterion_group, criterion_main};
use microlotus::{
    field::{fermat::Fp257, field::Field, tower::Tower16},
    iopp::random_foldable_code::RandomFoldableCode,
};
use rand::{SeedableRng, rngs::StdRng};

type K = Tower16<Fp257>;

const LOG_NS: [usize; 4] = [8, 12, 16, 20];
const INV_LOG_RATE: usize = 1;
const RFC_SEED: u64 = 0;

fn bench_rfc(c: &mut Criterion, log_n: usize, inv_log_rate: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);

    let mle = (0..(1 << log_n))
        .map(|_| K::random(&mut rng))
        .collect::<Vec<K>>();

    c.bench_function(&format!("init log_n={}", log_n), |b| {
        b.iter(|| {
            RandomFoldableCode::<K>::new(inv_log_rate, RFC_SEED);
        })
    });

    let rfc = RandomFoldableCode::new(inv_log_rate, RFC_SEED);

    c.bench_function(&format!("encode log_n={}", log_n), |b| {
        b.iter(|| {
            rfc.encode(&mle);
        })
    });
}

fn random_foldable_code_bench(c: &mut Criterion) {
    for log_n in LOG_NS {
        bench_rfc(c, log_n, INV_LOG_RATE);
    }
}

criterion_group!(benches, random_foldable_code_bench);
criterion_main!(benches);
