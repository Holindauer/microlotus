use crate::{core::transcript::VerifierTranscript, field::field::Field};
use rand::Rng;
use std::{
    process,
    time::{SystemTime, UNIX_EPOCH},
};

pub fn random_mle<F: Field>(rng: &mut impl Rng, n_vars: usize) -> Vec<F> {
    (0..(1 << n_vars)).map(|_| F::random(rng)).collect()
}

pub fn random_mles<F: Field>(rng: &mut impl Rng, n_vars: usize, num_mles: usize) -> Vec<Vec<F>> {
    (0..num_mles)
        .map(|_| {
            (0..(1 << n_vars))
                .map(|_| F::random(rng))
                .collect::<Vec<F>>()
        })
        .collect::<Vec<Vec<F>>>()
}

pub fn random_eval_point<F: Field>(rng: &mut impl Rng, n_vars: usize) -> Vec<F> {
    (0..n_vars).map(|_| F::random(rng)).collect::<Vec<F>>()
}

/// Saves a proof to a file, loads it back, checks it is the same and returns the loaded transcript
pub fn check_proof_save_load_consistency<F: Field>(
    transcript: &VerifierTranscript<F>,
) -> VerifierTranscript<F> {
    // unique filename from pid + timestamp in case tests run in parallel
    let proof_filename = format!(
        "test_proof_{}_{}.bin",
        process::id(),
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );

    // get a copy of the raw proof bytees
    let raw_proof_buffer = transcript.proof.clone();

    // save proof
    transcript.save_proof(&proof_filename).unwrap();

    // load the proof
    let loaded_transcript = VerifierTranscript::<F>::load_proof(&proof_filename).unwrap();

    // ensure the raw proof byte buffer is the same loaded vs original in memory
    assert_eq!(raw_proof_buffer, loaded_transcript.proof);

    // remove the temporary proof file
    std::fs::remove_file(&proof_filename).unwrap();

    loaded_transcript
}
