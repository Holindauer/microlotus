use clap::Parser;
use microlotus::{
    core::transcript::ProofTranscript,
    falcon::{algebraic_check::load_from_test_vectors, multisig::FalconMultiSignature},
    field::{
        FalconOddPrimeTower8, extension_field::ExtensionField, falcon::Fp12289, field::Field,
        tower::odd_prime::OddPrimeTowerExtension,
    },
    iopp::merkle_tree::MerkleTreeKeccak,
};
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
    K: Field + ExtensionField<F> + OddPrimeTowerExtension<F>,
{
    // load falcon signature test vectors
    let test_vectors = load_from_test_vectors(num_signatures);

    // extract data from test vectors
    let ring_degree = test_vectors.ring_degree;
    let num_signatures = test_vectors.num_signers;
    let s0 = test_vectors.s0.into_iter().flatten().collect::<Vec<_>>();
    let s1 = test_vectors.s1.into_iter().flatten().collect::<Vec<_>>();
    let h = test_vectors.h.into_iter().flatten().collect::<Vec<_>>();
    let t = test_vectors.t;

    let preprocess_start = Instant::now();
    let pp = FalconMultiSignature::<F, K, MT>::preprocess(ring_degree, num_signatures);
    let preprocess_time = preprocess_start.elapsed();

    let witness_start = Instant::now();
    let mut instance = FalconMultiSignature::<F, K, MT>::generate_witness(&s0, &s1, &h, &pp);
    let witness_time = witness_start.elapsed();

    let mut transcript = ProofTranscript::<K>::new();

    let commit_start = Instant::now();
    instance.commit(&s1, &pp, &mut transcript).unwrap();
    let commit_time = commit_start.elapsed();

    let prove_start = Instant::now();
    let proof = instance.prove(&s0, &s1, &t, &pp, &mut transcript).unwrap();
    let prove_time = prove_start.elapsed();

    let verify_start = Instant::now();
    let mut transcript = ProofTranscript::<K>::new();
    FalconMultiSignature::<F, K, MT>::verify(&proof, &pp, &mut transcript).unwrap();
    let verify_time = verify_start.elapsed();

    println!(
        r#"{{"bench":"falcon_multisig","tower":"{}","ring_degree":{},"num_signers":{},"preprocess":"{:?}","witness":"{:?}","commit":"{:?}","prove":"{:?}","verify":"{:?}"}}"#,
        tower_label,
        ring_degree,
        num_signatures,
        preprocess_time,
        witness_time,
        commit_time,
        prove_time,
        verify_time,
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
