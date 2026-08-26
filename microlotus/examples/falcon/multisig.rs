use clap::Parser;
use flate2::{Compression, write::GzEncoder};
use microlotus::{
    core::transcript::ProofTranscript,
    falcon::{
        params::{FALCON_RING_DEGREE, FalconParameters},
        proof::FalconProof,
        prover::FalconProver,
        test_vectors::load_from_test_vectors,
    },
    field::{
        FalconOddPrimeTower8, FalconOddPrimeTower16, extension_field::ExtensionField,
        falcon::Fp12289, field::Field, tower::odd_prime::OddPrimeTowerExtension,
    },
    iopp::merkle_tree::MerkleTreeKeccak,
};
use std::io::Write;
use std::time::Instant;

#[derive(Parser, Debug)]
struct Args {
    #[arg(short = 'N', long, default_value_t = 16)]
    num_signatures: usize,
    #[arg(long, default_value = "8")]
    tower: String,
}

type F = Fp12289;
type MT = MerkleTreeKeccak;

fn run<K>(num_signatures: usize, tower_label: &str)
where
    K: Field + ExtensionField<F> + OddPrimeTowerExtension<F> + serde::Serialize,
{
    // load in pre-computed falcon signature test vectors
    let test_vectors = load_from_test_vectors(num_signatures);

    // extract relavant parameters and witness material
    let ring_degree = FALCON_RING_DEGREE;
    let s2 = test_vectors.s1;
    let h = test_vectors.h;
    let t = test_vectors.t;

    // setup falcon proof config
    let config = FalconParameters::new(num_signatures);

    // preprocess witness materials
    let preprocess_start = Instant::now();
    let mut transcript = ProofTranscript::<K>::new();
    let (index, mut workspace) =
        FalconProver::<F>::preprocess::<K, MT>(&h, &config, &mut transcript).unwrap();
    let preprocess_time = preprocess_start.elapsed();

    // generate witness material (GKR, ...)
    let witness_start = Instant::now();
    let instance = FalconProver::<F>::gen_witness(t, &h, s2, &config);
    let statement = instance.statement();
    let witness_time = witness_start.elapsed();

    // prove (+ commit)
    let prove_start = Instant::now();
    let proof = instance
        .prove(&config, &index, &mut workspace, &mut transcript)
        .unwrap();
    let prove_time = prove_start.elapsed();

    // log serialized (its and compressed) proof size
    let proof_bytes = bincode::serialize(&proof).unwrap();
    let mut encoder = GzEncoder::new(Vec::new(), Compression::best());
    encoder.write_all(&proof_bytes).unwrap();
    let proof_bytes_len = proof_bytes.len();
    let proof_bytes_zipped = encoder.finish().unwrap().len();

    // verify
    let verify_start = Instant::now();
    let mut transcript = ProofTranscript::<K>::new();
    FalconProof::<K, MT>::verify(&statement, &proof, &index, &config, &mut transcript);
    let verify_time = verify_start.elapsed();

    // print stats
    println!(
        r#"{{"bench":"falcon_multisig","threads":"{}","tower":"{}","ring_degree":{},"num_signers":{},"preprocess":"{:?}","witness":"{:?}","prove":"{:?}","verify":"{:?}","proof_bytes":{},"proof_bytes_zipped":{}}}"#,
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

    match args.tower.as_str() {
        "8" => run::<FalconOddPrimeTower8>(args.num_signatures, "8"),
        "16" => run::<FalconOddPrimeTower16>(args.num_signatures, "16"),
        other => panic!("unsupported tower {other}; expected 8 or 16"),
    }
}
