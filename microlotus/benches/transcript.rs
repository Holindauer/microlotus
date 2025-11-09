use criterion::{criterion_group, criterion_main, Criterion};
use microlotus::{
    core::transcript::{ProverTranscript, VerifierTranscript},
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
};
use rand::{SeedableRng, rngs::StdRng};

type F = FermatTower<FermatPrimeField>;

fn bench_prover_transcript_new(c: &mut Criterion) {
    c.bench_function("prover_transcript_new", |b| {
        b.iter(|| ProverTranscript::<F>::new(0))
    });
}

fn bench_prover_transcript_write_bytes(c: &mut Criterion) {
    let data = b"test data for benchmarking";
    c.bench_function("prover_transcript_write_bytes", |b| {
        let mut prover = ProverTranscript::<F>::new(0);
        b.iter(|| { prover.write_bytes(data); })
    });
}

fn bench_prover_transcript_write_field_elm(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    let element = F::random(&mut rng);
    c.bench_function("prover_transcript_write_field_elm", |b| {
        let mut prover = ProverTranscript::<F>::new(42);
        b.iter(|| prover.write_field_elm(element) )
    });
}

fn bench_prover_transcript_write_field_vec(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    for &size in &[10, 100, 1000, 10000] {
        let vec: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
        c.bench_function(&format!("prover_transcript_write_field_vec_size{}", size), |b| {
            let mut prover = ProverTranscript::<F>::new(0);
            b.iter(|| prover.write_field_vec(&vec) )
        });
    }
}

fn bench_prover_transcript_sample_field_vector(c: &mut Criterion) {
    for &size in &[1, 10, 100, 1000] {
        c.bench_function(&format!("prover_transcript_sample_field_vector_size{}", size), |b| {
            let mut prover = ProverTranscript::<F>::new(0);
            b.iter(|| prover.sample_field_vector(size) )
        });
    }
}

fn bench_prover_transcript_sample_usize(c: &mut Criterion) {
    c.bench_function("prover_transcript_sample_usize", |b| {
        let mut prover = ProverTranscript::<F>::new(0);
        b.iter(|| prover.sample_usize() )
    });
}

fn bench_prover_transcript_to_verifier(c: &mut Criterion) {
    c.bench_function("prover_transcript_to_verifier", |b| {
        let mut prover = ProverTranscript::<F>::new(0);
        prover.write_bytes(b"test");
        prover.sample_field_vector(10);
        prover.write_bytes(b"more data");
        b.iter(|| { let _ = prover.clone().to_verifier(); })
    });
}

fn bench_verifier_transcript_read_bytes(c: &mut Criterion) {
    c.bench_function("verifier_transcript_read_bytes", |b| {
        let mut prover = ProverTranscript::<F>::new(0);
        prover.write_bytes(b"test data");
        let mut verifier = prover.to_verifier();
        b.iter(|| verifier.read_bytes() )
    });
}

fn bench_verifier_transcript_read_field_elm(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    let element = F::random(&mut rng);
    
    c.bench_function("verifier_transcript_read_field_elm", |b| {
        let mut prover = ProverTranscript::<F>::new(0);
        prover.write_field_elm(element);
        let mut verifier = prover.to_verifier();
        b.iter(|| verifier.read_field_elm() )
    });
}

fn bench_verifier_transcript_read_field_vec(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    
    for &size in &[10, 100, 1000, 10000] {
        let vec: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
        
        c.bench_function(&format!("verifier_transcript_read_field_vec_size{}", size), |b| {
            let mut prover = ProverTranscript::<F>::new(0);
            prover.write_field_vec(&vec);
            let mut verifier = prover.to_verifier();
            b.iter(|| verifier.read_field_vec() )
        });
    }
}

fn bench_verifier_transcript_sample_field_vector(c: &mut Criterion) {
    for &size in &[1, 10, 100, 1000] {
        c.bench_function(&format!("verifier_transcript_sample_field_vector_size{}", size), |b| {
            let mut prover = ProverTranscript::<F>::new(0);
            prover.sample_field_vector(size);
            let mut verifier = prover.to_verifier();
            b.iter(|| verifier.sample_field_vector(size) )
        });
    }
}

fn bench_verifier_transcript_sample_usize(c: &mut Criterion) {
    c.bench_function("verifier_transcript_sample_usize", |b| {
        let mut prover = ProverTranscript::<F>::new(0);
        prover.sample_usize();
        let mut verifier = prover.to_verifier();
        b.iter(|| verifier.sample_usize() )
    });
}

fn bench_verifier_transcript_save_proof(c: &mut Criterion) {
    let test_file = "bench_proof.bin";
    
    c.bench_function("verifier_transcript_save_proof", |b| {
        let mut prover = ProverTranscript::<F>::new(0);
        prover.write_bytes(b"commit 0");
        prover.write_bytes(b"commit 1");
        prover.sample_field_vector(10);
        prover.write_field_elm(F::random(&mut StdRng::seed_from_u64(0)));
        prover.write_field_vec(&(0..100).map(|_| F::random(&mut StdRng::seed_from_u64(1))).collect::<Vec<_>>());
        let verifier = prover.to_verifier();
        b.iter(|| verifier.save_proof(test_file).unwrap() )
    });
    
    std::fs::remove_file(test_file).ok();
}

fn bench_verifier_transcript_load_proof(c: &mut Criterion) {
    let mut prover = ProverTranscript::<F>::new(0);
    prover.write_bytes(b"commit 0");
    prover.write_bytes(b"commit 1");
    prover.sample_field_vector(10);
    prover.write_field_elm(F::random(&mut StdRng::seed_from_u64(0)));
    prover.write_field_vec(&(0..100).map(|_| F::random(&mut StdRng::seed_from_u64(1))).collect::<Vec<_>>());
    let verifier = prover.to_verifier();
    let test_file = "bench_proof.bin";
    verifier.save_proof(test_file).unwrap();
    c.bench_function("verifier_transcript_load_proof", |b| {
        b.iter(|| VerifierTranscript::<F>::load_proof(test_file).unwrap() )
    });
    
    std::fs::remove_file(test_file).ok();
}

fn transcript_bench(c: &mut Criterion) {
    bench_prover_transcript_new(c);
    bench_prover_transcript_write_bytes(c);
    bench_prover_transcript_write_field_elm(c);
    bench_prover_transcript_write_field_vec(c);
    bench_prover_transcript_sample_field_vector(c);
    bench_prover_transcript_sample_usize(c);
    bench_prover_transcript_to_verifier(c);
    bench_verifier_transcript_read_bytes(c);
    bench_verifier_transcript_read_field_elm(c);
    bench_verifier_transcript_read_field_vec(c);
    bench_verifier_transcript_sample_field_vector(c);
    bench_verifier_transcript_sample_usize(c);
    bench_verifier_transcript_save_proof(c);
    bench_verifier_transcript_load_proof(c);
}

criterion_group!(benches, transcript_bench);
criterion_main!(benches);

