use criterion::{Criterion, criterion_group, criterion_main};
use microlotus::{
    field::{fermat::Fp257, field::Field, tower::TrinomialTower16},
    iopp::random_foldable_codes::RandomFoldableCode,
};
use rand::{SeedableRng, rngs::StdRng};

type K = TrinomialTower16<Fp257>;

const LOG_NS: [usize; 3] = [8, 12, 16];
const INV_LOG_RATE: usize = 1;

fn random_foldable_code_bench(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);

    for &log_n in &LOG_NS {
        let mle: Vec<K> = (0..(1 << log_n)).map(|_| K::random(&mut rng)).collect();

        c.bench_function(&format!("init_{log_n}"), |b| {
            b.iter(|| {
                let mut rng = StdRng::seed_from_u64(0);
                RandomFoldableCode::<K>::new(log_n, INV_LOG_RATE, &mut rng)
            })
        });

        let rfc = RandomFoldableCode::new(log_n, INV_LOG_RATE, &mut rng);
        c.bench_function(&format!("encode_{log_n}"), |b| b.iter(|| rfc.encode(&mle)));
    }
}

criterion_group!(benches, random_foldable_code_bench);
criterion_main!(benches);
