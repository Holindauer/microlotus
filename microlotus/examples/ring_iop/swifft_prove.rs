

use microlotus::{   
    field::{field::Field, fermat::Fp257, odd_prime_tower::OddPrimeTower16, extension_field::ExtensionField},
    ring_iop::{ring_ops::circulant_matrix_ring_mul, swifft_sumcheck::{SWIFFTCheck, binary_input, fixed_multipliers}},
    core::{transcript::ProverTranscript, utils::{tensor_expand, inner_product},},
    iopp::rfc_prebuilt_table::RandomFoldableCode,
    iopp::merkle_tree::MerkleTreeKeccak,
};
use rand::{rngs::StdRng, SeedableRng};
use std::time::Instant;

const SWIFFT_LOG_N: usize = 6;
const SWIFFT_LOG_M: usize = 4;
const SWIFFT_M: usize = 1 << SWIFFT_LOG_M;
const SWIFFT_N: usize = 1 << SWIFFT_LOG_N;

const SWIFFT_LOG_N_PACKED: usize = SWIFFT_LOG_N - K::LOG_DEGREE;

const NUM_FRI_QUERIES: usize = 100;
const ORACLE_SKIP_ARITY: usize = 1;
const INV_LOG_RATE: usize = 1;

type F = Fp257;
type K = OddPrimeTower16<F>;
type MT = MerkleTreeKeccak;

fn main() {
    let mut rng = StdRng::seed_from_u64(0u64);

    let fixed_multipliers = fixed_multipliers(&mut rng);
    let binary_input = binary_input(&mut rng);

    // swifft output 
    let mut output = Vec::with_capacity(SWIFFT_M);
    for i in 0..SWIFFT_M {
        output.push(
            circulant_matrix_ring_mul(&binary_input[i], &fixed_multipliers[i]));
    }

    let mut transcript = ProverTranscript::<K>::new();
    let encoding_scheme = RandomFoldableCode::new(SWIFFT_LOG_N_PACKED, 1, &mut rng);

    let commit_start = Instant::now();
    let swifft_check = SWIFFTCheck::commit(
        binary_input,
        output,
        fixed_multipliers,
        &mut transcript, 
        &encoding_scheme,
        NUM_FRI_QUERIES,
        ORACLE_SKIP_ARITY,
        INV_LOG_RATE
    );

    let commit_time = commit_start.elapsed();


    let prove_start = Instant::now();

    let (fully_folded_mles, folding_challenges) = 
        swifft_check.prove(&encoding_scheme, &mut transcript).unwrap();

    let prove_time = prove_start.elapsed();

    let mut verifier_transcript = transcript.to_verifier();


    let verify_start = Instant::now();
    SWIFFTCheck::verify(
        SWIFFT_LOG_N, 
        SWIFFT_M, 
        &mut verifier_transcript, 
        &encoding_scheme, 
        INV_LOG_RATE, 
        ORACLE_SKIP_ARITY, 
        NUM_FRI_QUERIES,



        fully_folded_mles, // ! REMOVE // ! This 100% should not be here, but is included for now while I figure out how to open e_A
    ).unwrap();

    let verify_time = verify_start.elapsed();

    println!(
        r#"{{"commit":"{:?}","prove":"{:?}","verify":"{:?}"}}"#, 
        commit_time, prove_time, verify_time,
    );
}