use microlotus::{
    field::{field::Field, fermat::Fp257, tower::Tower16, extension_field::ExtensionField},
    ring_iop::{ring_ops::{f_circulant_matrix, circulant_matrix_ring_mul}, ring_mul_sumcheck::RingMulSumcheck},
    core::{transcript::ProverTranscript, utils::{tensor_expand, inner_product},}
};
use rand::{rngs::StdRng, SeedableRng};
use clap::Parser;
use std::time::Instant;


#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    #[arg(long, default_value_t = 64)]
    log_ring_degree: usize,
}

type F = Fp257;
type K = Tower16<F>;

/// This is just a sanity check that the benchmark is working correctly,
/// should not be included in times
fn check_sumcheck_reduction(a: &[F], b: &[F], c: &[F], alpha: &[K], folding_challenges: &[K], final_claim: K) {
    let n = a.len();

    // next check that final claim is consistent w/ the actual eval
    let eq_alpha = tensor_expand(&alpha);
    let eq_folding_challenges = tensor_expand(&folding_challenges);

    // build -1 circulant matrix of a
    let neg_one_circulant_matrix: Vec<Vec<F>> = f_circulant_matrix(&a, -F::ONE);
    
    // e_A = Z_{-1}(a).T * [eq(i, alpha)]_{i \in \{0,1\}^v}
    let mut e_A = vec![K::ZERO; n];
    for row in 0..n {
        for col in 0..n {
            e_A[row] += K::lift(neg_one_circulant_matrix[col][row]) * eq_alpha[col];
        }
    }
        
    // evaluate e_A at folding challenges
    let e_A_at_folding_challenges = inner_product(&e_A, &eq_folding_challenges);

    // evaluate b at folding challenges
    let b_lifted = (0..n).map(|i| K::lift(b[i])).collect::<Vec<K>>();
    let b_at_folding_challenges = inner_product(&b_lifted, &eq_folding_challenges);

    // check that the sumcheck claim is consistent with the actual eval
    assert_eq!(e_A_at_folding_challenges * b_at_folding_challenges, final_claim);
}

#[allow(non_snake_case)]
fn main() {
    let args = Args::parse();
    let mut rng = StdRng::seed_from_u64(0u64);
    
    let log_n = args.log_ring_degree;
    let n = 1 << log_n;

    // two ring elements
    let a = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
    let b = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

    // c = ab
    let c: Vec<F> = circulant_matrix_ring_mul(&a, &b);

    // init prover
    let mut transcript = ProverTranscript::<K>::new();

    // setup
    let setup_start = Instant::now();
    let ring_mul_sumcheck = RingMulSumcheck::new(a.clone(), b.clone(), c.clone(), &mut transcript);
    let setup_time = setup_start.elapsed();

    // prove
    let prove_start = Instant::now();
    let transcript = ring_mul_sumcheck.prove(&mut transcript).unwrap();
    let prove_time = prove_start.elapsed();

    // verify
    let verify_start = Instant::now();
    let mut verifier_transcript = transcript.to_verifier();
    let (claim, alpha, folding_challenges) = 
        RingMulSumcheck::verify(log_n, &mut verifier_transcript).unwrap();
    let verify_time = verify_start.elapsed();

    check_sumcheck_reduction(&a, &b, &c, &alpha, &folding_challenges, claim);

    println!(
        r#"{{"log_ring_degree":{},"setup":"{:?}","prove":"{:?}","verify":"{:?}"}}"#, 
        args.log_ring_degree, setup_time, prove_time, verify_time,
    );
}