use criterion::{Criterion, criterion_group, criterion_main};
use microlotus::{
    core::transcript::ProverTranscript,
    field::{fermat::Fp257, field::Field, tower::TrinomialTower16},
};
use rand::{SeedableRng, rngs::StdRng};

type F = TrinomialTower16<Fp257>;

fn transcript_bench(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);

    for &size in &[100, 1_000, 10_000] {
        let vec: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();

        c.bench_function(&format!("write_field_vec_{size}"), |b| {
            let mut prover = ProverTranscript::<F>::new();
            b.iter(|| prover.write_field_vec(&vec))
        });

        let mut prover = ProverTranscript::<F>::new();
        prover.write_field_vec(&vec);
        let prover = prover;
        c.bench_function(&format!("read_field_vec_{size}"), |b| {
            b.iter(|| {
                let mut verifier = prover.clone().to_verifier();
                verifier.read_field_vec()
            })
        });
    }

    for &size in &[10, 100, 1_000] {
        c.bench_function(&format!("sample_field_vector_{size}"), |b| {
            let mut prover = ProverTranscript::<F>::new();
            b.iter(|| prover.sample_field_vector(size))
        });
    }

    c.bench_function("to_verifier", |b| {
        let mut prover = ProverTranscript::<F>::new();
        prover.write_bytes(b"seed");
        prover.sample_field_vector(64);
        b.iter(|| prover.clone().to_verifier())
    });
}

criterion_group!(benches, transcript_bench);
criterion_main!(benches);
