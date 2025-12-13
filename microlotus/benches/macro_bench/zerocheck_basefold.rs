use criterion::{criterion_group, criterion_main, Criterion, BatchSize, black_box};
use rand::{SeedableRng, rngs::StdRng};
use microlotus::{
    field::{fermat::FermatPrimeField, field::Field, fermat_tower::FermatTower},    
    sumcheck::{sumcheck::FoldDirection, zerocheck::{ZerocheckProver, verify_zerocheck_non_interactive_proof}},
    pcs::ring_switching::lift_unpacked_mle_coeffs,
    core::{test_utils::{random_mle}, utils::eq_r_eval},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::MerkleTreeKeccak},
    core::{transcript::ProverTranscript, utils::tensor_expand},
    pcs::{basefold::{Basefold, verify_basefold_non_interactive_proof, check_fri_sumcheck_consistency}, pcs::PCSProver},
};

type F = FermatPrimeField;
type K = FermatTower<F>;
type MT = MerkleTreeKeccak;

const RFC_SEED: u64 = 0;
const NUM_FRI_QUERIES: usize = 10;
const INV_LOG_RATE: usize = 1;
const LOG_NS: [usize; 11] = [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28];
const ORACLE_SKIPPING: usize = 1;

fn bench_zerocheck_basefold_log_n(c: &mut Criterion, log_n: usize, fold_direction: FoldDirection) {
    let mut rng = StdRng::seed_from_u64(0u64);

    let mut group = c.benchmark_group(
        format!("zerocheck_basefold_{:?}_log_n_{}", fold_direction, log_n));

    // a * b - c = 0
    let a = random_mle::<F>(&mut rng, log_n);
    let b = vec![F::ONE; 1 << log_n];
    let c = a.clone();

    let a_lifted: Vec<K> = lift_unpacked_mle_coeffs(&a);
    let b_lifted: Vec<K> = lift_unpacked_mle_coeffs(&b);
    let c_lifted: Vec<K> = lift_unpacked_mle_coeffs(&c);

    // Sum the subfield composition
    let sum_composition = ZerocheckProver::<F, K>::sum_composition(&a, &b, &c);
    assert_eq!(sum_composition, F::ZERO);

    // zerocheck challenges over the extension field
    let zerocheck_challenges = (0..log_n).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
    let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenges);

    // evaluating the composition at a random point will also be 0 if the
    // the composition truly evaluates to the zero polynomial
    let sum_zerocheck_composition = 
        ZerocheckProver::<F, K>::sum_zerocheck_composition(
            &a_lifted, &b_lifted, &c_lifted, &eq_zerocheck_challenge);

    assert_eq!(sum_zerocheck_composition, K::ZERO);

    let mut transcript = ProverTranscript::<K>::new(0u64);
    let encoding_scheme = RandomFoldableCode::new(INV_LOG_RATE, RFC_SEED);

    let zerocheck_prover = ZerocheckProver::new(
        a_lifted.clone(), 
        b_lifted.clone(), 
        c_lifted.clone(), 
        eq_zerocheck_challenge, 
        fold_direction, 
        sum_zerocheck_composition
    );

    group.bench_function("commit", |b| {
        b.iter_batched(
            || (a_lifted.clone(), b_lifted.clone(), c_lifted.clone(), transcript.clone()),  // not timed
            |(a_lifted, b_lifted, c_lifted, mut transcript)| {                              // timed

                let mut basefold_a_prover = Basefold::<K, MT>::new(log_n, INV_LOG_RATE, NUM_FRI_QUERIES, ORACLE_SKIPPING);
                let mut basefold_b_prover = Basefold::<K, MT>::new(log_n, INV_LOG_RATE, NUM_FRI_QUERIES, ORACLE_SKIPPING);
                let mut basefold_c_prover = Basefold::<K, MT>::new(log_n, INV_LOG_RATE, NUM_FRI_QUERIES, ORACLE_SKIPPING);
                basefold_a_prover.commit(&a_lifted, &encoding_scheme, &mut transcript).unwrap();    
                basefold_b_prover.commit(&b_lifted, &encoding_scheme, &mut transcript).unwrap();    
                basefold_c_prover.commit(&c_lifted, &encoding_scheme, &mut transcript).unwrap();
                
                black_box(basefold_a_prover);
                black_box(basefold_b_prover);
                black_box(basefold_c_prover);
            },
            BatchSize::LargeInput,
        )
    });

    // commit manually for next benchmark
    let mut basefold_a_prover = Basefold::<K, MT>::new(log_n, INV_LOG_RATE, NUM_FRI_QUERIES, ORACLE_SKIPPING);
    let mut basefold_b_prover = Basefold::<K, MT>::new(log_n, INV_LOG_RATE, NUM_FRI_QUERIES, ORACLE_SKIPPING);
    let mut basefold_c_prover = Basefold::<K, MT>::new(log_n, INV_LOG_RATE, NUM_FRI_QUERIES, ORACLE_SKIPPING);
    basefold_a_prover.commit(&a_lifted, &encoding_scheme, &mut transcript).unwrap();    
    basefold_b_prover.commit(&b_lifted, &encoding_scheme, &mut transcript).unwrap();    
    basefold_c_prover.commit(&c_lifted, &encoding_scheme, &mut transcript).unwrap();

    group.bench_function("prove", |b| {
        b.iter_batched(
            || (  // not timed
                zerocheck_prover.clone(), 
                basefold_a_prover.clone(), 
                basefold_b_prover.clone(), 
                basefold_c_prover.clone(), 
                a_lifted.clone(),
                b_lifted.clone(),
                c_lifted.clone(),
                transcript.clone()
            ),  
            |(   
                zerocheck_prover, 
                mut basefold_a_prover, mut basefold_b_prover, mut basefold_c_prover, 
                a_lifted, b_lifted, c_lifted, mut transcript 
            )| { // timed

                // prove the zerocheck protocol, reducing to eval claims a(r), b(r), c(r)
                let (final_msg, mut fold_challenges) = zerocheck_prover.prove(&mut transcript).unwrap();

                // because we folded high to low, we need to reverse the challenges
                fold_challenges.reverse();
                let eval_point_tensor = tensor_expand(&fold_challenges);

                // prove openings
                basefold_a_prover.setup_sumcheck(final_msg[0], a_lifted, eval_point_tensor.clone());
                basefold_b_prover.setup_sumcheck(final_msg[1], b_lifted, eval_point_tensor.clone());
                basefold_c_prover.setup_sumcheck(final_msg[2], c_lifted, eval_point_tensor.clone());

                basefold_a_prover.prove(&mut transcript).unwrap();
                basefold_b_prover.prove(&mut transcript).unwrap();
                basefold_c_prover.prove(&mut transcript).unwrap();

            },
            BatchSize::LargeInput,
        )
    });


    // prove manually for next benchmark
    let (final_msg, mut fold_challenges) = zerocheck_prover.prove(&mut transcript).unwrap();

    fold_challenges.reverse();
    let eval_point_tensor = tensor_expand(&fold_challenges);

    basefold_a_prover.setup_sumcheck(final_msg[0], a_lifted, eval_point_tensor.clone());
    basefold_b_prover.setup_sumcheck(final_msg[1], b_lifted, eval_point_tensor.clone());
    basefold_c_prover.setup_sumcheck(final_msg[2], c_lifted, eval_point_tensor.clone());
    basefold_a_prover.prove(&mut transcript).unwrap();
    basefold_b_prover.prove(&mut transcript).unwrap();
    basefold_c_prover.prove(&mut transcript).unwrap();

    let verifier_transcript = transcript.to_verifier();

    group.bench_function("verify", |b| {
        b.iter_batched(
            || (verifier_transcript.clone(), encoding_scheme),  // not timed
            |(mut verifier_transcript, encoding_scheme)| {              // timed

                // read commitments to a,b,c
                let a_commit = Basefold::<K, MT>::read_commitment(&mut verifier_transcript).unwrap();
                let b_commit = Basefold::<K, MT>::read_commitment(&mut verifier_transcript).unwrap();
                let c_commit = Basefold::<K, MT>::read_commitment(&mut verifier_transcript).unwrap();

                // verify the zerocheck protocol
                let (verified_final_msg, mut verified_zerocheck_fold_challenges) = 
                    verify_zerocheck_non_interactive_proof(&mut verifier_transcript, log_n).unwrap();

                // verify each basefold proof of the sumcheck reduction
                let (fri_final_oracle_a, sumcheck_final_claim_a, mut basefold_challenges_a) = 
                    verify_basefold_non_interactive_proof(
                        verified_final_msg[0], log_n, NUM_FRI_QUERIES, ORACLE_SKIPPING, &encoding_scheme, &mut verifier_transcript, a_commit
                    );
                let (fri_final_oracle_b, sumcheck_final_claim_b, mut basefold_challenges_b) = 
                    verify_basefold_non_interactive_proof(
                        verified_final_msg[1], log_n, NUM_FRI_QUERIES, ORACLE_SKIPPING, &encoding_scheme, &mut verifier_transcript, b_commit
                    );
                let (fri_final_oracle_c, sumcheck_final_claim_c, mut basefold_challenges_c) = 
                    verify_basefold_non_interactive_proof(
                        verified_final_msg[2],log_n, NUM_FRI_QUERIES, ORACLE_SKIPPING, &encoding_scheme, &mut verifier_transcript, c_commit
                    );

                // because we folded high to low, we need to reverse the challenges
                verified_zerocheck_fold_challenges.reverse(); 

                // verify basefold a sumcheck/fri consistency
                basefold_challenges_a.reverse();
                check_fri_sumcheck_consistency(
                    fri_final_oracle_a, 
                    sumcheck_final_claim_a, 
                    eq_r_eval(&verified_zerocheck_fold_challenges, &basefold_challenges_a)
                );
                
                // verify basefold b sumcheck/fri consistency
                basefold_challenges_b.reverse();
                check_fri_sumcheck_consistency(
                    fri_final_oracle_b, 
                    sumcheck_final_claim_b, 
                    eq_r_eval(&verified_zerocheck_fold_challenges, &basefold_challenges_b)
                );
                
                // verify basefold c sumcheck/fri consistency    
                basefold_challenges_c.reverse();
                check_fri_sumcheck_consistency(
                    fri_final_oracle_c, 
                    sumcheck_final_claim_c, 
                    eq_r_eval(&verified_zerocheck_fold_challenges, &basefold_challenges_c)
                );
            },
            BatchSize::LargeInput,
        )
    });

    group.finish();
}

fn bench_zerocheck_basefold_all(c: &mut Criterion) {
    for fold_direction in [FoldDirection::HighToLow, FoldDirection::LowToHigh] {
        for log_n in LOG_NS {
            bench_zerocheck_basefold_log_n(c, log_n, fold_direction);
        }
    }
}

fn configure_criterion() -> Criterion {
    Criterion::default()
        .sample_size(10)
        .with_flat_sampling(true)
}

criterion_group! {
    name = benches;
    config = configure_criterion();
    targets = bench_zerocheck_basefold_all
}

criterion_main!(benches);