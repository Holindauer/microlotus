use clap::Parser;
use flate2::{Compression, write::GzEncoder};
use microlotus::{
    core::transcript::ProofTranscript,
    falcon::{
        algebraic_check::load_from_test_vectors,
        config::{FalconProofConfig, FalconProofParameterConfig},
        multisig::{FalconMultiSignatureProof, FalconMultiSignatureProver},
    },
    field::{
        FalconOddPrimeTower8, extension_field::ExtensionField, falcon::Fp12289, field::Field,
        tower::odd_prime::OddPrimeTowerExtension,
    },
    iopp::merkle_tree::MerkleTreeKeccak,
};
use std::io::Write;
use std::time::Instant;

#[derive(Parser, Debug)]
struct Args {
    #[arg(short = 'N', long, default_value_t = 16)]
    num_signatures: usize,
}

type F = Fp12289;
type MT = MerkleTreeKeccak;

fn run<K>(num_signatures: usize, tower_label: &str)
where
    K: Field + ExtensionField<F> + OddPrimeTowerExtension<F> + serde::Serialize,
{
    let test_vectors = load_from_test_vectors(num_signatures);

    let ring_degree = test_vectors.ring_degree;
    let num_signatures = test_vectors.num_signers;
    let s0 = test_vectors.s0.into_iter().flatten().collect::<Vec<_>>();
    let s1 = test_vectors.s1.into_iter().flatten().collect::<Vec<_>>();
    let h = test_vectors.h.into_iter().flatten().collect::<Vec<_>>();
    let t = test_vectors.t;

    let config = FalconProofConfig::init_config(ring_degree, num_signatures);

    let preprocess_start = Instant::now();
    let mut pp = FalconMultiSignatureProver::<F, K, MT>::preprocess(&h, &config).unwrap();
    let preprocess_time = preprocess_start.elapsed();

    let witness_start = Instant::now();
    let mut instance =
        FalconMultiSignatureProver::<F, K, MT>::gen_witness(t, s0, s1, &pp, &config).unwrap();
    let witness_time = witness_start.elapsed();

    let commit_start = Instant::now();
    instance
        .commit(&config, &pp.encoding_scheme, &mut pp.transcript)
        .unwrap();
    let commit_time = commit_start.elapsed();

    let prove_start = Instant::now();
    let proof = instance.prove(&config, &mut pp).unwrap();
    let prove_time = prove_start.elapsed();
    let proof_bytes = bincode::serialize(&proof).unwrap();
    let mut encoder = GzEncoder::new(Vec::new(), Compression::best());
    encoder.write_all(&proof_bytes).unwrap();
    let proof_bytes_len = proof_bytes.len();
    let proof_bytes_zipped = encoder.finish().unwrap().len();

    let verify_start = Instant::now();
    let mut transcript = ProofTranscript::<K>::new();
    FalconMultiSignatureProof::<F, K, MT>::verify(&proof, &pp, &config, &mut transcript).unwrap();
    let verify_time = verify_start.elapsed();

    println!(
        r#"{{"bench":"falcon_multisig","threads":"{}","tower":"{}","ring_degree":{},"num_signers":{},"preprocess":"{:?}","witness":"{:?}","commit":"{:?}","prove":"{:?}","verify":"{:?}","proof_bytes":{},"proof_bytes_zipped":{}}}"#,
        if cfg!(feature = "parallel") {
            "multi-threaded"
        } else {
            "single-threaded"
        },
        tower_label,
        ring_degree,
        num_signatures,
        preprocess_time,
        witness_time,
        commit_time,
        prove_time,
        verify_time,
        proof_bytes_len,
        proof_bytes_zipped,
    );
}

fn main() {
    let args = Args::parse();
    assert!(
        args.num_signatures.is_power_of_two(),
        "num_signatures must be a power of two"
    );

    #[cfg(feature = "profile")]
    let _guard = tracing_profile::init_tracing().unwrap();

    run::<FalconOddPrimeTower8>(args.num_signatures, "8");
}
