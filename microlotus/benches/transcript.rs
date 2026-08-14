use criterion::{Criterion, criterion_group, criterion_main};
use microlotus::{
    core::transcript::ProofTranscript,
    field::{fermat::Fp257, field::Field, tower::TrinomialTower16},
};
use rand::{SeedableRng, rngs::StdRng};

type F = TrinomialTower16<Fp257>;

fn transcript_bench(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);

    for &size in &[100, 1_000, 10_000] {
        let vec: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();

        c.bench_function(&format!("absorb_field_vec_{size}"), |b| {
            let mut transcript = ProofTranscript::<F>::new();
            b.iter(|| transcript.absorb_field_vec(&vec))
        });
    }

    for &size in &[10, 100, 1_000] {
        c.bench_function(&format!("squeeze_field_vector_{size}"), |b| {
            let mut transcript = ProofTranscript::<F>::new();
            b.iter(|| transcript.squeeze_field_vector(size))
        });
    }
}

criterion_group!(benches, transcript_bench);
criterion_main!(benches);
