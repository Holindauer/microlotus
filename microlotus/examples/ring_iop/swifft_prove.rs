use microlotus::{
    core::transcript::ProverTranscript,
    field::{extension_field::ExtensionField, fermat::Fp257, odd_prime_tower::OddPrimeTower16},
    iopp::rfc_prebuilt_table::RandomFoldableCode,
    ring_iop::{
        ring_ops::circulant_matrix_ring_mul,
        swifft_sumcheck::{SWIFFTCheck, binary_input, fixed_multipliers},
    },
};
use rand::{SeedableRng, rngs::StdRng};
use std::time::Instant;

const SWIFFT_LOG_N: usize = 6;
const SWIFFT_LOG_M: usize = 4;
const SWIFFT_M: usize = 1 << SWIFFT_LOG_M;

const SWIFFT_LOG_N_PACKED: usize = SWIFFT_LOG_N - K::LOG_DEGREE;

const NUM_FRI_QUERIES: usize = 100;
const ORACLE_SKIP_ARITY: usize = 1;
const INV_LOG_RATE: usize = 1;

type F = Fp257;
type K = OddPrimeTower16<F>;

fn main() {
    let mut rng = StdRng::seed_from_u64(0u64);

    #[cfg(feature = "profile")]
    let _guard = tracing_profile::init_tracing().unwrap();

    let fixed_multipliers = fixed_multipliers(&mut rng);
    let binary_input = binary_input();

    // swifft output
    let mut output = Vec::with_capacity(SWIFFT_M);
    for i in 0..SWIFFT_M {
        output.push(circulant_matrix_ring_mul(
            &binary_input[i],
            &fixed_multipliers[i],
        ));
    }

    let mut transcript = ProverTranscript::<K>::new();
    let encoding_scheme = RandomFoldableCode::new(SWIFFT_LOG_N_PACKED, 1, &mut rng);

    let commit_start = Instant::now();
    let swifft_check = SWIFFTCheck::commit(
        binary_input,
        fixed_multipliers,
        output,
        INV_LOG_RATE,
        NUM_FRI_QUERIES,
        ORACLE_SKIP_ARITY,
        &encoding_scheme,
        &mut transcript,
    );
    let commit_time = commit_start.elapsed();

    let prove_start = Instant::now();
    swifft_check
        .prove(&encoding_scheme, &mut transcript)
        .unwrap();
    let prove_time = prove_start.elapsed();

    let verify_start = Instant::now();
    let mut verifier_transcript = transcript.to_verifier();

    let proof_bytes = verifier_transcript.n_bytes();
    let proof_kib = proof_bytes / 1024;

    SWIFFTCheck::verify(
        &mut verifier_transcript,
        SWIFFT_LOG_N,
        SWIFFT_M,
        &encoding_scheme,
        INV_LOG_RATE,
        ORACLE_SKIP_ARITY,
        NUM_FRI_QUERIES,
    )
    .unwrap();

    let verify_time = verify_start.elapsed();

    println!(
        r#"{{"bench: "prove_swifft", commit":"{:?}","prove":"{:?}","verify":"{:?}","proof_kib":{}}}"#,
        commit_time, prove_time, verify_time, proof_kib,
    );
}
