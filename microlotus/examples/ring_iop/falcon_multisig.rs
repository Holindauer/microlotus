use clap::Parser;
use microlotus::{
    core::{
        transcript::ProverTranscript,
        utils::{inner_product, tensor_expand},
    },
    field::{falcon::Fp12289, extension_field::ExtensionField, field::Field, FalconOddPrimeTower16},
    iopp::{merkle_tree::MerkleTreeKeccak, rfc_prebuilt_table::RandomFoldableCode},
    ring_iop::{
        falcon_algebraic_check::FalconAlgebraicCheckIOP,
        falcon_witness::{load_from_test_vectors, MAX_NUM_SIGNATURES},
    },
    pcs::ring_switching::{lift_unpacked_mle_coeffs, pack_mle},
};
use rand::{SeedableRng, rngs::StdRng};
use std::time::Instant;

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(short = 'N', long, default_value_t = 128)]
    num_signatures: usize,
    #[arg(short, long, default_value_t = 1)]
    inv_log_rate: usize,
    #[arg(short, long, default_value_t = 10)]
    num_fri_queries: usize,
    #[arg(short, long, default_value_t = 1)]
    oracle_skip_arity: usize,
    #[arg(short, long, default_value_t = 1)]
    seed: u64,
}

type F = Fp12289;
type K = FalconOddPrimeTower16;
type MT = MerkleTreeKeccak;

fn main() {
    let args = Args::parse();
    let mut rng = StdRng::seed_from_u64(args.seed);

    #[cfg(feature = "profile")]
    let _guard = tracing_profile::init_tracing().unwrap();

    assert!(
        args.num_signatures.is_power_of_two(),
        "num_signatures must be a power of two"
    );

    assert!(
        args.num_signatures <= MAX_NUM_SIGNATURES,
        "num_signatures must be at most {MAX_NUM_SIGNATURES}"
    );

    let witness = load_from_test_vectors(args.num_signatures);
    let n = witness.ring_degree;
    let num_signers = witness.num_signers;
    let nu = n.ilog2() as usize;
    let mu = num_signers.ilog2() as usize;

    let s0 = lift_unpacked_mle_coeffs(&witness.s0.into_iter().flatten().collect::<Vec<F>>());
    let s1_flat: Vec<F> = witness.s1.into_iter().flatten().collect();
    let s1_lift = lift_unpacked_mle_coeffs(&s1_flat);
    let s1_c = lift_unpacked_mle_coeffs(&witness.s1_c.into_iter().flatten().collect::<Vec<F>>());
    let h_c = lift_unpacked_mle_coeffs(&witness.h_c.into_iter().flatten().collect::<Vec<F>>());
    let c = lift_unpacked_mle_coeffs(&witness.c);
    let c_inv = lift_unpacked_mle_coeffs(&witness.c_inv);

    let rho0 = (0..mu).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
    let rho1 = (0..nu).map(|_| K::random(&mut rng)).collect::<Vec<K>>();

    let mut eval_point = rho1.clone();
    eval_point.extend(rho0.clone());
    let eq_eval_point = tensor_expand(&eval_point);
    let v0 = inner_product(&eq_eval_point, &s0);
    let v1 = inner_product(&eq_eval_point, &s1_lift);

    let t = witness.t;
    let t_v = t.clone();
    let rho0_v = rho0.clone();
    let rho1_v = rho1.clone();
    let h_c_v = h_c.clone();
    let c_v = c.clone();
    let c_inv_v = c_inv.clone();

    let mut transcript = ProverTranscript::<K>::new();
    let mut iop = FalconAlgebraicCheckIOP::<F, K, MT>::new(n, num_signers, t, rho0, rho1, v0, v1);

    let s1_packed = pack_mle(&s1_flat);
    let unpacked_log_n = s1_packed.len().ilog2() as usize + K::LOG_DEGREE;
    let encoding_scheme =
        RandomFoldableCode::<K>::new(unpacked_log_n, args.inv_log_rate, &mut rng);

    let commit_start = Instant::now();
    iop.commit(
        &s1_packed,
        args.inv_log_rate,
        args.num_fri_queries,
        args.oracle_skip_arity,
        &encoding_scheme,
        &mut transcript,
    )
    .unwrap();
    let commit_time = commit_start.elapsed();

    let prove_start = Instant::now();
    iop.prove(
        &h_c,
        &s1_c,
        &c,
        &c_inv,
        &s1_lift,
        &encoding_scheme,
        &mut transcript,
    )
    .unwrap();
    let prove_time = prove_start.elapsed();

    let mut verifier_transcript = transcript.to_verifier();
    let proof_bytes = verifier_transcript.n_bytes();
    let proof_kib = proof_bytes / 1024;

    let verify_start = Instant::now();
    FalconAlgebraicCheckIOP::<F, K, MT>::verify(
        nu,
        mu,
        &t_v,
        rho0_v,
        rho1_v,
        &h_c_v,
        &c_v,
        &c_inv_v,
        v0,
        v1,
        &encoding_scheme,
        args.oracle_skip_arity,
        args.num_fri_queries,
        &mut verifier_transcript,
    )
    .unwrap();
    let verify_time = verify_start.elapsed();

    println!(
        r#"{{"bench":"falcon_multisig","ring_degree":{},"num_signers":{},"inv_log_rate":{},"num_fri_queries":{},"oracle_skip_arity":{},"commit":"{:?}","prove":"{:?}","verify":"{:?}","proof_bytes":{},"proof_kib":{}}}"#,
        n,
        num_signers,
        args.inv_log_rate,
        args.num_fri_queries,
        args.oracle_skip_arity,
        commit_time,
        prove_time,
        verify_time,
        proof_bytes,
        proof_kib,
    );
}
