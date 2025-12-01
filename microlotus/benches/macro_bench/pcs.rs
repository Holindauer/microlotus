use criterion::{criterion_group, criterion_main, Criterion, BatchSize, black_box, Throughput};

use rand::{SeedableRng, rngs::StdRng};
use microlotus::{
    field::{extension_field::ExtensionField, fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},    
    pcs::{
        fri_binius::{FRIBinius, verify_fri_binius_non_interactive}, 
        ring_switching::{unpack_mle, lift_unpacked_mle_coeffs}, 
        basefold::{Basefold, verify_basefold_non_interactive_proof, check_fri_sumcheck_consistency},
        pcs::PCSProver
    },
    core::{transcript::ProverTranscript, utils::{inner_product, tensor_expand, eq_r_eval}, test_utils::random_mle},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak},
};

type F = FermatPrimeField;
type K = FermatTower<F>;
type MT = MerkleTreeKeccak;

const RFC_SEED: u64 = 0;
const LOG_NS: [usize; 5] = [8, 12, 16, 20, 24];
const INV_LOG_RATE: usize = 1;
const NUM_FRI_QUERIES: usize = 10;

fn bench_fri_binius_log_n(c: &mut Criterion, log_n: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);

    // extension degree parameters
    let kappa = K::LOG_DEGREE;
    let large_field_log_n = log_n - kappa;

    let packed_mle = random_mle(&mut rng, large_field_log_n);

    let eval_point: Vec<K> = (0..log_n).map(|_| K::random(&mut rng)).collect();
    let eval_point_tensor = tensor_expand(&eval_point);
    let lifted_small_field_mle = lift_unpacked_mle_coeffs(&unpack_mle(&packed_mle));

    let eval_claim = inner_product(&eval_point_tensor, &lifted_small_field_mle);

    let encoding_scheme: RandomFoldableCode<K> = RandomFoldableCode::new(INV_LOG_RATE, RFC_SEED);

    let mut pcs = FRIBinius::<F, K, MT>::new(log_n, INV_LOG_RATE, NUM_FRI_QUERIES, None);

    pcs.set_eval_claim(eval_claim);
    pcs.set_eval_point(eval_point);
    pcs.set_mle(packed_mle.clone());

    let mut transcript: ProverTranscript<K> = ProverTranscript::new(0u64);

    let mut group = c.benchmark_group(format!("fri_binius_2^{}", log_n));
    group.throughput(Throughput::Elements(1u64 << log_n));

    group.bench_function("commit", |b| {
        b.iter_batched(
            || (pcs.clone(), transcript.clone()), // not timed
            |(mut pcs, mut transcript)| {         // timed
                let result = pcs.commit(&packed_mle, &encoding_scheme, &mut transcript).unwrap();
                black_box(result);
            },
            BatchSize::LargeInput,
        )
    });

    // commit manually for next benchmark
    pcs.commit(&packed_mle, &encoding_scheme, &mut transcript).unwrap();

    group.bench_function("prove", |b| {
        b.iter_batched(
            || (pcs.clone(), transcript.clone()),
            |(pcs, mut transcript)| {
                let result = pcs.prove(&mut transcript).unwrap();
                black_box(result);
            },
            BatchSize::LargeInput,
        )
    });

    // prove manually for next benchmark
    pcs.prove(&mut transcript).unwrap();

    // Save the proof to a file
    let verifier_transcript = transcript.clone().to_verifier();
    verifier_transcript.save_proof(&format!("fri_binius_2^{}_proof.bin", log_n)).unwrap();

    group.bench_function("verify", |b| {
        b.iter_batched(
            || transcript.clone().to_verifier(), // not timed
            |mut verifier_transcript| {          // timed
                let packed_mle_commit = FRIBinius::<F, K, MT>::read_commitment(&mut verifier_transcript).unwrap();
                let result = verify_fri_binius_non_interactive::<F, K, MT>(
                    packed_mle_commit, &mut verifier_transcript, &encoding_scheme, None, NUM_FRI_QUERIES
                ).unwrap();
                black_box(result);
            },
            BatchSize::LargeInput,
        )
    });

    group.finish();
}

fn bench_basefold_log_n(c: &mut Criterion, log_n: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);

    // inputs
    let mle = random_mle(&mut rng, log_n);
    let eval_point = (0..log_n).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
    let eval_point_tensor = tensor_expand(&eval_point);
    let eval_claim = inner_product(&eval_point_tensor, &mle);

    // setup
    let encoding_scheme: RandomFoldableCode<K> = RandomFoldableCode::new(INV_LOG_RATE, RFC_SEED);
    let mut transcript: ProverTranscript<K> = ProverTranscript::new(0u64);
    let mut pcs = Basefold::<'_, K, MT>::new(log_n, INV_LOG_RATE, NUM_FRI_QUERIES, None);

    let mut group = c.benchmark_group(format!("basefold_2^{}", log_n));
    group.throughput(Throughput::Elements(1u64 << log_n));

    group.bench_function("commit", |b| {
        b.iter_batched(
            || (pcs.clone(), transcript.clone()), // not timed
            |(mut pcs, mut transcript)| {         // timed
                let result = pcs.commit(&mle, &encoding_scheme, &mut transcript).unwrap();
                black_box(result);
            },
            BatchSize::LargeInput,
        )
    });

    // commit manually for next benchmark
    pcs.commit(&mle, &encoding_scheme, &mut transcript).unwrap();
    pcs.setup_sumcheck(eval_claim, mle, eval_point_tensor);

    group.bench_function("prove", |b| {
        b.iter_batched(
            || (pcs.clone(), transcript.clone()),
            |(pcs, mut transcript)| {
                let result = pcs.prove(&mut transcript).unwrap();
                black_box(result);
            },
            BatchSize::LargeInput,
        )
    });
    
    // prove
    pcs.prove(&mut transcript).unwrap();

    // Save the proof to a file
    let verifier_transcript = transcript.clone().to_verifier();
    verifier_transcript.save_proof(&format!("basefold_2^{}_proof.bin", log_n)).unwrap();

    group.bench_function("verify", |b| {
        b.iter_batched(
            || transcript.clone().to_verifier(), // not timed
            |mut verifier_transcript| {          // timed

                let commitment = Basefold::<K, MT>::read_commitment(&mut verifier_transcript).unwrap();
                
                let (fri_final_oracle, sumcheck_final_claim, basefold_challenges) = 
                    verify_basefold_non_interactive_proof(
                        eval_claim, 
                        log_n, 
                        NUM_FRI_QUERIES,
                        None,
                        &encoding_scheme, 
                        &mut verifier_transcript,
                        commitment,
                    );
                
                // fri folds high to low atm so we need to reverse the challenges
                let mut rev_basefold_challenges: Vec<K> = basefold_challenges.to_vec();
                rev_basefold_challenges.reverse();

                // verify sumcheck/fri consistency
                let eq_at_r = eq_r_eval(&eval_point, &rev_basefold_challenges);
                check_fri_sumcheck_consistency(fri_final_oracle, sumcheck_final_claim, eq_at_r);
            },
            BatchSize::LargeInput,
        )
    });

    group.finish();
}

fn bench_fri_binius_all(c: &mut Criterion) {
    for log_n in LOG_NS {
        bench_fri_binius_log_n(c, log_n);
    }
}

fn bench_basefold_all(c: &mut Criterion) {
    for log_n in LOG_NS {
        bench_basefold_log_n(c, log_n);
    }
}

criterion_group!(benches, bench_fri_binius_all, bench_basefold_all);
criterion_main!(benches);