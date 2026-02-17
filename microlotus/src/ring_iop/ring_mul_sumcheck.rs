use rand::{rngs::StdRng, SeedableRng};
use crate::{
    field::{field::Field, fermat::Fp257, extension_field::ExtensionField},
    core::{
        utils::{tensor_expand, inner_product, fold_mle_low_to_high, fold_mle_high_to_low, eq_r_eval}, 
        transcript::{ProverTranscript, VerifierTranscript}, utils::Error
    }, 
    ring_iop::ntt::{N, OMEGA_N, OMEGA_2N, matmul},
    ring_iop::ring_ops::ring_mul_negacyclic_ntt,
    sumcheck::{
        sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic, check_round_msg_consistency_deg_generic}, 
        bivariate_mlecheck::BivariateMLECheckProver
    },
};
use std::marker::PhantomData;

type F = Fp257;

/// https://dl.acm.org/doi/epdf/10.1145/3460120.3485379
/// section 3.1 (sepcifically the fast verifier section)
pub struct FFTSumcheck<F: Field, K: ExtensionField<F>> {
    _phantom: PhantomData<(F, K)>,
}

#[allow(non_snake_case)]
impl<F: Field, K: ExtensionField<F>> FFTSumcheck<F, K> {
    /// Assumes v, u were sampled from the transcript prior to this usage
    pub fn prove(
        v: &[K], 
        u: &[K], 
        omega_n: F,
        log_n: usize, 
        transcript: &mut ProverTranscript<K>
    ) -> Result<(), Error> {
        let n = 1 << log_n;

        let mut current_point: Vec<K> = v.to_vec();
        let A_F_full = Self::F_u_x(omega_n, &u, log_n, log_n - 1);
        let eq_v_full = tensor_expand(&current_point);

        // set initial claim to ~F(u, v)
        let mut current_claim = inner_product(&A_F_full, &eq_v_full);

        // GKR-ish sumcheck stages
        for i in (0..log_n).rev() {
            // prover sends claim for this sumcheck stage, verifier will check the transition
            transcript.write_field_elm(current_claim);
            let order = 1 << (i + 1);
            let half  = 1 << i;

            // omega_{2^{i+1}}
            let omega_2_exp_i_plus_1: F= omega_n.power((n / order) as u32); 

            // split formal variables into (x, b)
            let x = &current_point[..i];
            let b = current_point[i];

            // ~beta(x, z)
            let mut eq_x = tensor_expand(x);

            // A_prev = A_F^{(i-1)} on z in {0,1}^i
            let mut A_prev = match i {
                0 => vec![K::ONE],
                _ => Self::F_u_x(omega_n, &u, log_n, i - 1).into_iter().take(half).collect::<Vec<_>>()
            };
            
            // ~omega
            let omega_half = K::lift(omega_2_exp_i_plus_1.power(half as u32));
            let mut omega_factor = Vec::with_capacity(half);
            for z in 0..half {
                let base_z = K::lift(omega_2_exp_i_plus_1.power(z as u32));
                let omega_tilde_z = base_z * ((K::ONE - b) + b * omega_half);
                omega_factor.push((K::ONE - u[log_n - 1 - i]) + u[log_n - 1 - i] * omega_tilde_z);
            }

            // claimed carried over from previous round must match the current tables
            debug_assert_eq!(
                current_claim, 
                (0..half).fold(K::ZERO, |acc, z| acc + A_prev[z] * eq_x[z] * omega_factor[z])
            );

            // claim/challenge vec for this rounds sumcheck layer
            let mut claim = current_claim;
            let mut challenges = Vec::with_capacity(i);

            // GKR-ish sumcheck layer
            for j in 0..i {
                let round_msg = Self::round_msg_deg_3(&A_prev, &eq_x, &omega_factor)?;
                transcript.write_field_vec(&round_msg);

                // sample challenge
                challenges.push(transcript.sample_field_elm());

                claim = check_round_msg_consistency_deg_generic(&round_msg, claim, challenges[j]);

                fold_mle_low_to_high(&mut A_prev, challenges[j]);
                fold_mle_low_to_high(&mut eq_x, challenges[j]);
                fold_mle_low_to_high(&mut omega_factor, challenges[j]);
            }

            // derive next claim by division by eq_x[0] * omega_factor[0]
            let next_claim = claim * (eq_x[0] * omega_factor[0]).invert();

            current_point = challenges;
            current_claim = next_claim;
        }

        // Base case
        debug_assert_eq!(current_claim, K::ONE, "FFT sumcheck base case");

        Ok(())
    }

    /// Assumes u, v were sampled from the transcript prior
    pub fn verify(
        v: &[K], 
        u: &[K], 
        omega_n: F,
        log_n: usize, 
        transcript: &mut VerifierTranscript<K>
    ) -> Result<(), Error> {
        let mut current_point: Vec<K> = v.to_vec();
        let mut carried_claim = K::ZERO; // set by transcript in first iter of i loop
        let mut first_stage = true;

        for i in (0..log_n).rev() {
            let stage_claim = transcript.read_field_elm();
            match first_stage {
                true => { carried_claim = stage_claim; first_stage = false; }
                false => assert_eq!(carried_claim, stage_claim),
            }

            // split formal variables into (x, b)
            let x = &current_point[..i];
            let b = current_point[i];

            // sumcheck for i'th GKR-ish stage
            let mut claim = carried_claim;
            let mut challenges = Vec::with_capacity(i);
            for j in 0..i {
                let round_msg = transcript.read_field_vec();
                challenges.push(transcript.sample_field_elm());
                claim = check_round_msg_consistency_deg_generic(&round_msg, claim, challenges[j]);
            }

            // the verifier derives the next claim on the A_F^{(i-1)}  
            // table mle by dividing out the other transparent terms
            carried_claim = claim * (eq_r_eval(&x, &challenges) * Self::omega_factor_eval(omega_n, &challenges, u, b, log_n, i)).invert();
            
            // the point for the next sumcheck stage are the challenges from this stage
            current_point = challenges;
        }

        // the final claim should be 1
        assert_eq!(carried_claim, K::ONE);

        Ok(())
    }

    // rn this is specific to low to high folding
    pub fn round_msg_deg_3(A_F_i_min_1: &[K], eq_v: &[K], omega_mle: &[K]) -> Result<Vec<K>, Error> {
        let two = K::ONE + K::ONE;
        let three = two + K::ONE;

        let mut round_msg = vec![K::ZERO; 4]; // deg 3

        let half = A_F_i_min_1.len() >> 1;
        for i in 0..half {
            let A_lo = A_F_i_min_1[i << 1];
            let A_hi = A_F_i_min_1[(i << 1) | 1];
            let E_lo = eq_v[i << 1];
            let E_hi = eq_v[(i << 1) | 1];
            let O_lo = omega_mle[i << 1];
            let O_hi = omega_mle[(i << 1) | 1];
    
            let dA = A_hi - A_lo;
            let dE = E_hi - E_lo;
            let dO = O_hi - O_lo;
    
            round_msg[0] += A_lo * E_lo * O_lo;
            round_msg[1] += A_hi * E_hi * O_hi;
            round_msg[2] += (A_lo + two * dA) * (E_lo + two * dE) * (O_lo + two * dO);
            round_msg[3] += (A_lo + three * dA) * (E_lo + three * dE) * (O_lo + three * dO);
        }

        Ok(round_msg)
    }

    // linear time algorithm to compute F(u, x) for all x in {0,1}^logn
    pub fn F_u_x(omega_n: F, u: &[K], log_n: usize, i_stop: usize) -> Vec<K> {
        let n = 1 << log_n;

        let mut A_F = vec![K::ZERO; n];
        A_F[0] = K::ONE;
    
        for i in 0..log_n {
            let exponent = (n / (1 << (i + 1))) as u32;
            let order = 1 << (i + 1);

            // omega_{2^{i+1}}
            let omega_2_exp_i_plus_1 = omega_n.power(exponent);

            // ensure root of unity holds 
            debug_assert_eq!(omega_2_exp_i_plus_1.power(order as u32), F::ONE);
            for k in 1..order { debug_assert_ne!(omega_2_exp_i_plus_1.power(k as u32), F::ONE); }

            for j in (0..order).rev() {
                A_F[j] = 
                    A_F[j % (1 << i)] * (
                        (K::ONE - u[log_n - 1 - i]) + u[log_n - 1 - i] 
                        * K::lift(omega_2_exp_i_plus_1.power(j as u32))
                    );
            }

            if i == i_stop { break; }
        }
    
        A_F
    }

    /// closed form of 
    /// (1 - u_i) + u_i * ~omega^{2^i}(r)
    pub fn omega_factor_eval(omega_n: F, r: &[K], u: &[K], b: K, log_n: usize, i: usize,) -> K {
        let order = 1 << (i + 1);
        let half  = 1 << i;
        let omega_2_exp_i_plus_1: F = omega_n.power(((1 << log_n) / order) as u32);

        // accumulators
        let mut omega_z_eval = K::ONE;
        let mut omega_pow = omega_2_exp_i_plus_1; 
        
        for k in 0..i {
            omega_z_eval *= (K::ONE - r[k]) + r[k] * K::lift(omega_pow);
            omega_pow = omega_pow * omega_pow; 
        }

        (K::ONE - u[log_n - 1 - i]) + u[log_n - 1 - i] * (
            omega_z_eval * 
            ((K::ONE - b) + b * K::lift(omega_2_exp_i_plus_1.power(half as u32)))
        )
    }
}


pub fn omega_n_powers(n: usize, omega_n: F) -> Vec<F> {
    (0..n).map(|i| omega_n.power(i as u32)).collect::<Vec<F>>()
}

pub fn omega_n_inv_powers(n: usize, omega_n: F) -> Vec<F> {
    omega_n_powers(n, omega_n.invert())
}

pub fn ntt_matrix(n: usize, omega_n_powers: &Vec<F>) -> Vec<F> {
    let mut ntt_matrix = vec![vec![F::ZERO; n]; n];
    for i in 0..n {
        for j in 0..n {
            ntt_matrix[i][j] = omega_n_powers[(i * j) % n];
        }
    }
    ntt_matrix.into_iter().flatten().collect::<Vec<F>>()
}

pub fn intt_matrix(n: usize, omega_n_inv_powers: &Vec<F>, n_inv_field_elm: F) -> Vec<F> {
    let mut intt_matrix = vec![vec![F::ZERO; n]; n];
    for i in 0..n {
        for j in 0..n {
            intt_matrix[i][j] = omega_n_inv_powers[(i * j) % n] * n_inv_field_elm;
        }
    }
    intt_matrix.into_iter().flatten().collect::<Vec<F>>()
}

/// Builds an nxn f-circuit matrix for n-d vector a w/ f
pub fn f_circulant_matrix<F: Field>(a: &[F], f: F) -> Vec<Vec<F>> {
    let n = a.len();
    let mut matrix = vec![vec![F::ZERO; n]; n];

    for row in 0..n {
        for col in 0..n {
            // f-circulant matrix row indexing of (row, col) element of a
            let a_idx = match row >= col {
                true => row - col,
                false => n + row - col
            };

            // determine if we are in the f triangle, if so select 
            // -1 for the skew matrix property
            match row >= col {
                true => matrix[row][col] = a[a_idx],
                false => matrix[row][col] = f * a[a_idx],
            };
        }
    }

    matrix
}

/// Computes a ring multiplication via f-circulant matrix-vector product technique
/// Doesnt materialize the full f-circulant matrix
pub fn circulant_matrix_ring_mul<F: Field>(a: &[F], b: &[F]) -> Vec<F> {
    debug_assert_eq!(a.len(), b.len());

    let n = a.len();
    let mut out = vec![F::ZERO; n];

    for row in 0..n {
        let mut acc = F::ZERO;

        for col in 0..n {
            // f-circulant matrix row indexing of (row, col) element of a
            let a_idx = match row >= col {
                true => row - col,
                false => n + row - col
            };

            // determine if we are in the f triangle, if so select 
            // -1 for the skew matrix property
            let sign = if row >= col { F::ONE } else { -F::ONE };

            // acc into the output vector
            acc += sign * a[a_idx] * b[col];
        }

        out[row] = acc;
    }

    out
}

#[cfg(test)]
#[allow(non_snake_case)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        core::{
            transcript::ProverTranscript, 
            utils::{Error, fold_mle_high_to_low, fold_mle_low_to_high, inner_product, tensor_expand}}, 
            field::{OddPrimeTower16, fermat::Fp257, field::Field}, 
            ring_iop::{ntt::{N, OMEGA_2N, OMEGA_N, matmul}, ring_ops::ring_mul_negacyclic_ntt}, 
            sumcheck::{
                bivariate_mlecheck::BivariateMLECheckProver, 
                sumcheck::{FoldDirection, SumcheckProver, check_round_msg_consistency_deg_generic, check_round_msg_consistency_quadratic}
        }
    };

    type K = OddPrimeTower16<Fp257>;

    #[test] 
    fn test_fft_sumcheck() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let F = ntt_matrix(N, &omega_n_powers(N, OMEGA_N));
        let log_n = N.ilog2() as usize;

        let mut transcript = ProverTranscript::<K>::new();

        let v = (0..log_n).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let u = (0..log_n).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
    
        FFTSumcheck::<F, K>::prove(&v, &u, OMEGA_N, log_n, &mut transcript).unwrap();

        let mut verifier_transcript = transcript.to_verifier();
        FFTSumcheck::<F, K>::verify(&v, &u, OMEGA_N, log_n, &mut verifier_transcript).unwrap();
    }

    #[test]
    fn test_product_mle() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let log_n = N.ilog2() as usize;

        let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let c: Vec<F> = circulant_matrix_ring_mul(&a, &b);

        let alpha = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let beta = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // d = eq_alpha * eq_beta (as their lagrange coeff vectors being ring elm coeff vectors)
        let eq_alpha = tensor_expand(&alpha);
        let eq_beta = tensor_expand(&beta);
        let d: Vec<F> = circulant_matrix_ring_mul(&eq_alpha, &eq_beta);

        // d = Z_-1(eq_alpha).T * eq_beta
        let mut d_by_circulant_mat_vec_mul = vec![F::ZERO; N];
        let neg_one_circulant_matrix: Vec<Vec<F>> = f_circulant_matrix(&eq_alpha, -F::ONE);
        for row in 0..N {
            for col in 0..N {
                d_by_circulant_mat_vec_mul[row] += neg_one_circulant_matrix[row][col] * eq_beta[col];
            }
        }

        // check they match
        assert_eq!(d_by_circulant_mat_vec_mul, d);

        // ntt matrices
        let F = ntt_matrix(N, &omega_n_powers(N, OMEGA_N));
        let F_inv = intt_matrix(N, &omega_n_inv_powers(N, OMEGA_N), Fp257(N as u16).invert());
        let eta = (0..N).map(|i| OMEGA_2N.power(i as u32)).collect::<Vec<F>>();
        let eta_inv = eta.iter().map(|x| x.invert()).collect::<Vec<F>>();


        // A_alpha = Z_{-1}(a).T * [eq(i, alpha)]_{i \in \{0,1\}^v}
        let mut A_alpha = vec![F::ZERO; N];
        let neg_one_circulant_matrix: Vec<Vec<F>> = f_circulant_matrix(&eq_alpha, -F::ONE);
        for row in 0..N {
            for col in 0..N {
                A_alpha[row] += neg_one_circulant_matrix[row][col] * eq_beta[col];
            }
        }

        let A_alpha_beta = inner_product(&A_alpha, &eq_beta);
        let e_A = inner_product(&d, &eq_beta);
        assert_eq!(A_alpha_beta, e_A);

        let mut P = vec![F::ZERO; N];
        let mut Q = vec![F::ZERO; N];
        for i in 0..N {
            for z in 0..N {
                P[i] += F[i * N + z] * eta[z] * eq_alpha[z];
                Q[i] += F[i * N + z] * eta[z] * eq_beta[z];
            }
        }

        let mut d_reconstructed = vec![F::ZERO; N];
        for x in 0..N {
            for y in 0..N {
                d_reconstructed[x] += eta_inv[x] * F_inv[x * N + y] * (Q[y] * P[y]);
            }
        }

        assert_eq!(d_reconstructed, d);

        let gamma = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_gamma = tensor_expand(&gamma);

        let d_gamma = inner_product(&d, &eq_gamma);

        let tau = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_tau = tensor_expand(&tau);

        let mut F_inv_gamma = vec![F::ZERO; N];
        for row in 0..N {
            for col in 0..N {
                F_inv_gamma[row] += F_inv[row * N + col] * eq_gamma[col];
            }
        }
        
        let mut Q_fold = Q.clone();
        let mut P_fold = P.clone();
        let mut eta_inv_fold = eta_inv.clone();
        let mut F_inv_gamma_fold = F_inv_gamma.clone();

        for i in 0..log_n {
            fold_mle_low_to_high(&mut Q_fold, tau[i]);
            fold_mle_low_to_high(&mut P_fold, tau[i]);
            fold_mle_low_to_high(&mut eta_inv_fold, tau[i]);
            fold_mle_low_to_high(&mut F_inv_gamma_fold, tau[i]);
        }

        // final sc claim... 
        let c = Q_fold[0] * P_fold[0] * F_inv_gamma_fold[0] * eta_inv_fold[0];  

        let F_inv_gamma_tau = inner_product(&F_inv_gamma, &eq_tau);
        let Q_tau = inner_product(&Q, &eq_tau);
        let P_tau = inner_product(&P, &eq_tau);
        let eta_inv_tau = inner_product(&eta_inv, &eq_tau);

        assert_eq!(c, F_inv_gamma_tau * Q_tau * P_tau * eta_inv_tau);

        let mut F_tau = vec![F::ZERO; N];
        for row in 0..N {
            for col in 0..N {
                F_tau[row] += F[row * N + col] * eq_tau[col];
            }
        }

        let rho = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_rho = tensor_expand(&rho);

        let mut eta_fold = eta.clone();
        let mut F_tau_fold = F_tau.clone();
        let mut eq_alpha_fold = eq_alpha.clone();
        let mut eq_beta_fold = eq_beta.clone();

        for i in 0..log_n {
            fold_mle_low_to_high(&mut F_tau_fold, rho[i]);
            fold_mle_low_to_high(&mut eq_alpha_fold, rho[i]);
            fold_mle_low_to_high(&mut eq_beta_fold, rho[i]);
            fold_mle_low_to_high(&mut eta_fold, rho[i]);
        }

        let q = F_tau_fold[0] * eq_alpha_fold[0] * eta_fold[0];
        let p = F_tau_fold[0] * eq_beta_fold[0] * eta_fold[0];

        let F_tau_rho = inner_product(&F_tau, &eq_rho);
        let eq_alpha_rho = inner_product(&eq_alpha, &eq_rho);
        let eq_beta_rho = inner_product(&eq_beta, &eq_rho);
        let eta_rho = inner_product(&eta, &eq_rho);

        assert_eq!(q, F_tau_rho * eq_alpha_rho * eta_rho);
        assert_eq!(p, F_tau_rho * eq_beta_rho * eta_rho);
    }
    
    #[test]
    fn test_linear_time_fourier_matrix_mle_eval_matches_direct_nlogn_computation() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let log_n = N.ilog2() as usize;

        let F = ntt_matrix(N, &omega_n_powers(N, OMEGA_N));

        let u = (0..log_n).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_u = tensor_expand(&u);

        let mut F_u = vec![K::ZERO; N];
        for row in 0..N {
            for col in 0..N {
                F_u[row] += K::lift(F[row * N + col]) * eq_u[col];
            }
        }

        let A_F = FFTSumcheck::<F, K>::F_u_x(OMEGA_N, &u, log_n, log_n - 1);
        assert_eq!(A_F, F_u);
    }

    #[test]
    fn test_ring_multiplications_match() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // compute c = a*b both ways
        let c_by_ntt = ring_mul_negacyclic_ntt(a.clone(), b.clone());
        let a_times_b = circulant_matrix_ring_mul(&a, &b);

        assert_eq!(a_times_b, c_by_ntt);
    }

    #[test]
    fn test_ntt_intt_matmul_is_identity() {
        // precompute root of unity powers
        let omega_n_powers = omega_n_powers(N, OMEGA_N);
        let omega_n_inv_powers = omega_n_inv_powers(N, OMEGA_N);

        let ntt_matrix_flattened = ntt_matrix(N, &omega_n_powers);
        let intt_matrix_flattened = intt_matrix(N, &omega_n_inv_powers, Fp257(N as u16).invert());

        let I = matmul(&ntt_matrix_flattened, &intt_matrix_flattened, N, N, N);

        // check NTT * INTT = I
        for i in 0..N {
            for j in 0..N {
                if i == j {assert_eq!(I[i * N + j], F::ONE); } 
                else { assert_eq!(I[i * N + j], F::ZERO); }
            }
        }
    }

    #[test]
    fn test_neg_one_circulant_matmul_mle_matches_direct_computation() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let c: Vec<F> = circulant_matrix_ring_mul(&a, &b);

        // omega 2n powers twist vector are the same as (-1)^(i/n) when n = 64
        let eta = (0..N).map(|i| OMEGA_2N.power(i as u32)).collect::<Vec<F>>();
        assert_eq!(OMEGA_2N.power(N as u32), -F::ONE);


        let omega_n_powers = omega_n_powers(N, OMEGA_N);
        let omega_n_inv_powers = omega_n_inv_powers(N, OMEGA_N);

        let ntt_matrix = ntt_matrix(N, &omega_n_powers);
        let intt_matrix = intt_matrix(N, &omega_n_inv_powers, Fp257(N as u16).invert());

        let a_twist = a.iter().enumerate().map(|(i, x)| *x * eta[i]).collect::<Vec<F>>();
        let b_twist = b.iter().enumerate().map(|(i, x)| *x * eta[i]).collect::<Vec<F>>();

        let a_twist_ntt = matmul(&ntt_matrix, &a_twist, N, N, 1);
        let b_twist_ntt = matmul(&ntt_matrix, &b_twist, N, N, 1);

        let a_b_freq_hadamard = (0..N).map(|i| a_twist_ntt[i] * b_twist_ntt[i]).collect::<Vec<F>>();
        let a_b_freq_hadamard_intt = matmul(&intt_matrix, &a_b_freq_hadamard, N, N, 1);

        // untwist
        let a_b_freq_hadamard_intt_untwist = a_b_freq_hadamard_intt.iter().enumerate().map(|(i, x)| *x * eta[i].invert()).collect::<Vec<F>>();
        assert_eq!(a_b_freq_hadamard_intt_untwist, c);
    }
}