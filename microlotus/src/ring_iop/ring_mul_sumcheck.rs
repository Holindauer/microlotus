use rand::{rngs::StdRng, SeedableRng};
use crate::{
    field::{field::Field, fermat::Fp257, extension_field::ExtensionField},
    core::{
        utils::{tensor_expand, inner_product, fold_mle_low_to_high, fold_mle_high_to_low, eq_r_eval}, 
        transcript::{ProverTranscript, VerifierTranscript}, 
        utils::Error
    }, 
    ring_iop::ntt::{N, OMEGA_N, OMEGA_2N, matmul},
    ring_iop::ring_ops::ring_mul_negacyclic_ntt,
    sumcheck::{
        sumcheck::{
            SumcheckProver, 
            FoldDirection, 
            check_round_msg_consistency_quadratic, 
            check_round_msg_consistency_deg_generic, 
            check_round_msg_consistency_quartic
        }, 
        bivariate_mlecheck::BivariateMLECheckProver
    },
};
use std::marker::PhantomData;

type F = Fp257;

pub struct RingMulSumcheck<F: Field, K: ExtensionField<F>> {
    _phantom: PhantomData<(F, K)>,
}

#[allow(non_snake_case)]
impl<F: Field, K: ExtensionField<F>> RingMulSumcheck<F, K> {
    pub fn prove(
        a: &[F],
        b: &[F],
        c: &[F],
        log_n: usize,
        omega_n: F,
        omega_2n: F,
        n_inv_field_elm: F,
        transcript: &mut ProverTranscript<K>
    ) -> Result<(), Error> {
        let n = 1 << log_n;

        let a_lifted = (0..n).map(|i| K::lift(a[i])).collect::<Vec<K>>();
        let b_lifted = (0..n).map(|i| K::lift(b[i])).collect::<Vec<K>>();
        let c_lifted = (0..n).map(|i| K::lift(c[i])).collect::<Vec<K>>();

        // verifier challenge
        let alpha = transcript.sample_field_vector(log_n);
        let eq_alpha = tensor_expand(&alpha);

        // build -1 circulant matrix of a
        let A: Vec<Vec<F>> = f_circulant_matrix(&a, -F::ONE);

        // A_alpha = Z_{-1}(a).T * [eq(i, alpha)]_{i \in \{0,1\}^v}
        let mut A_alpha = vec![K::ZERO; n];
        for row in 0..n {
            for col in 0..n {
                A_alpha[row] += K::lift(A[col][row]) * eq_alpha[col];
            }
        }

        // claim = c(alpha) 
        let claim = inner_product(&c_lifted, &eq_alpha);
        transcript.write_field_elm(claim);

        // init degree 2 sumcheck prover
        let mut ring_mul_sumcheck_prover = BivariateMLECheckProver::new( // can we remove these clones?
            A_alpha.clone(), b_lifted.clone(), claim, FoldDirection::LowToHigh);

        // do sumcheck on ~c(alpha) = \sum_z ~A(alpha, z) ~b(z)
        let mut claim = ring_mul_sumcheck_prover.claim;
        let mut beta = Vec::with_capacity(log_n);
        for round in 0..log_n {
            // round msg
            let g = ring_mul_sumcheck_prover.execute().unwrap();
            transcript.write_field_vec(&g);

            // challenge
            beta.push(transcript.sample_field_elm());

            // next round claim
            claim = check_round_msg_consistency_quadratic(&g, claim, beta[round]);

            // fold
            ring_mul_sumcheck_prover.fold(beta[round]).unwrap();
        }

        // final sumcheck check
        let final_msg = ring_mul_sumcheck_prover.finalize().unwrap();
        let e_A = final_msg[0]; // ~A(alpha, beta)
        let e_b = final_msg[1]; // ~b(beta)
        debug_assert_eq!(e_A * e_b, claim);

        // construct d = Z_{-1}(eq_beta)^T * eq_alpha
        let eq_beta = tensor_expand(&beta);
        let eq_beta_circ_transpose = poly_transpose_circulant(&eq_beta);

        // compute d by ring mul w/ eq_beta_circ_transpose and eq_alpha
        let d = circulant_matrix_ring_mul(&eq_beta_circ_transpose, &eq_alpha);

        // init second degree 2 sumcheck prover
        let mut sumcheck_prover_2 = BivariateMLECheckProver::new( // can we remove these clones?
            a_lifted.clone(), d.clone(), e_A, FoldDirection::LowToHigh);

        // do sumcheck on e_A = \sum_z ~a(z) ~d(z)
        let mut claim = sumcheck_prover_2.claim;
        let mut gamma = Vec::with_capacity(log_n);
        for round in 0..log_n {
            // round msg
            let g = sumcheck_prover_2.execute().unwrap();
            transcript.write_field_vec(&g);

            // challenge
            gamma.push(transcript.sample_field_elm());

            // next round claim
            claim = check_round_msg_consistency_quadratic(&g, claim, gamma[round]);

            // fold
            sumcheck_prover_2.fold(gamma[round]).unwrap();
        }
        
        let final_msg = sumcheck_prover_2.finalize().unwrap();
        let e_a = final_msg[0]; // ~a(gamma)
        let e_d = final_msg[1]; // ~d(gamma)
        debug_assert_eq!(e_a * e_d, claim);

        // ! we should not be instantiating F, F_inv like this...
        // ! the linear time algorithm should be used... 

        // ntt matrices
        let F = ntt_matrix(n, &omega_n_powers(n, omega_n));
        let F_inv = intt_matrix(n, &omega_n_inv_powers(n, omega_n), n_inv_field_elm);
        let eta = (0..n).map(|i| omega_2n.power(i as u32)).collect::<Vec<F>>();
        let eta_inv = eta.iter().map(|x| x.invert()).collect::<Vec<F>>();


        let mut P = vec![K::ZERO; n];
        let mut Q = vec![K::ZERO; n];
        for i in 0..n {
            for z in 0..n {
                P[i] += K::lift(F[i * n + z]) * K::lift(eta[z]) * eq_alpha[z];
                Q[i] += K::lift(F[i * n + z]) * K::lift(eta[z]) * eq_beta_circ_transpose[z];
            }
        }

        let mut d_reconstructed = vec![K::ZERO; n];
        for x in 0..n {
            for y in 0..n {
                d_reconstructed[x] += K::lift(eta_inv[x]) * K::lift(F_inv[x * n + y]) * (Q[y] * P[y]);
            }
        }

        assert_eq!(d_reconstructed, d);

        let eq_gamma = tensor_expand(&gamma);
        let mut eta_inv_lifted = (0..n).map(|i| K::lift(eta_inv[i])).collect::<Vec<K>>();

        // This picks up the scalar ~eta_inv(\gamma)
        let mut F_inv_gamma = vec![K::ZERO; n];
        for y in 0..n {
            for x in 0..n {
                F_inv_gamma[y] += K::lift(F_inv[x * n + y]) * eq_gamma[x] * eta_inv_lifted[x];
            }
        }

        debug_assert_eq!(e_d, (0..n).fold(K::ZERO, |acc, y| acc + F_inv_gamma[y] * Q[y] * P[y]));

        let mut claim = e_d;
        let mut tau = Vec::with_capacity(log_n);
        for round in 0..log_n {
            // round msg
            let g = round_msg_deg_3(&F_inv_gamma, &Q, &P)?;
            transcript.write_field_vec(&g);

            // challenge
            tau.push(transcript.sample_field_elm());

            // next round claim
            claim = check_round_msg_consistency_deg_generic(&g, claim, tau[round]);

            // fold
            fold_mle_low_to_high(&mut F_inv_gamma, tau[round]);
            fold_mle_low_to_high(&mut Q, tau[round]);
            fold_mle_low_to_high(&mut P, tau[round]);
        }

        let F_inv_gamma_tau = F_inv_gamma[0];
        let Q_tau = Q[0];
        let P_tau = P[0];

        debug_assert_eq!(claim, F_inv_gamma_tau * Q_tau * P_tau);


        // !
        let eq_tau = tensor_expand(&tau);

        // This picks up the scalar ~eta_inv(\gamma)
        let mut F_tau = vec![K::ZERO; n];
        for y in 0..n {
            for x in 0..n {
                F_tau[y] += K::lift(F[x * n + y]) * eq_tau[x];
            }
        }
        
        let mut F_tau_fold_1 = F_tau.clone();
        let mut eq_alpha_fold = eq_alpha.clone();
        let mut eta_lifted = (0..n).map(|i| K::lift(eta[i])).collect::<Vec<K>>();
        let mut eta_fold = eta_lifted.clone();

        let mut claim = P_tau;
        let mut rho = Vec::with_capacity(log_n);
        for round in 0..log_n {
            // round msg
            let g = round_msg_deg_3(&F_tau_fold_1, &eq_alpha_fold, &eta_fold)?;
            transcript.write_field_vec(&g);

            // challenge
            rho.push(transcript.sample_field_elm());

            // next round claim
            claim = check_round_msg_consistency_deg_generic(&g, claim, rho[round]);

            // fold
            fold_mle_low_to_high(&mut F_tau_fold_1, rho[round]);
            fold_mle_low_to_high(&mut eq_alpha_fold, rho[round]);
            fold_mle_low_to_high(&mut eta_fold, rho[round]);
        }

        let F_tau_rho = F_tau_fold_1[0];
        let eq_alpha_rho = eq_alpha_fold[0];
        let eta_rho = eta_fold[0];
        debug_assert_eq!(claim, F_tau_rho * eq_alpha_rho * eta_rho);



        // this sumcheck should really be batched w/ the one above
        let mut F_tau_fold_2 = F_tau.clone();
        let mut eq_beta_circ_transpose_fold = eq_beta_circ_transpose.clone();
        let mut eta_fold = eta_lifted.clone();

        let mut claim = Q_tau;
        let mut rho2 = Vec::with_capacity(log_n);
        for round in 0..log_n {
            // round msg
            let g = round_msg_deg_3(&F_tau_fold_2, &eq_beta_circ_transpose_fold, &eta_fold)?;
            transcript.write_field_vec(&g);

            // challenge
            rho2.push(transcript.sample_field_elm());

            // next round claim
            claim = check_round_msg_consistency_deg_generic(&g, claim, rho2[round]);

            // fold
            fold_mle_low_to_high(&mut F_tau_fold_2, rho2[round]);
            fold_mle_low_to_high(&mut eq_beta_circ_transpose_fold, rho2[round]);
            fold_mle_low_to_high(&mut eta_fold, rho2[round]);
        }

        let F_tau_rho2 = F_tau_fold_2[0];
        let eq_beta_circ_transpose_rho2 = eq_beta_circ_transpose_fold[0];
        let eta_rho = eta_fold[0];
        debug_assert_eq!(claim, F_tau_rho2 * eq_beta_circ_transpose_rho2 * eta_rho);



        // prove fft
        FFTSumcheck::prove(&tau, &rho, omega_n, log_n, FourierMode::NTT, None, transcript)?;
        FFTSumcheck::prove(&tau, &rho2, omega_n, log_n, FourierMode::NTT, None, transcript)?; // again this should not exist after batching the two fft sumchecks
        FFTSumcheck::prove(&gamma, &tau, omega_n, log_n, FourierMode::INTT, Some(n_inv_field_elm), transcript)?; 



    

        Ok(())
    }

    /// round msg for a degree 4 product a * b * c * d
    pub fn round_msg_deg_4(F_inv: &[K], q: &[K], p: &[K], eta_inv: &[K]) -> Vec<K>{
        let two   = K::ONE + K::ONE;
        let three = two + K::ONE;
        let four  = three + K::ONE;
    
        let mut round_msg = vec![K::ZERO; 5]; 
    
        let half = F_inv.len() >> 1;
        for i in 0..half {
            let f_lo = F_inv[i << 1];
            let f_hi = F_inv[(i << 1) | 1];
    
            let q_lo = q[i << 1];
            let q_hi = q[(i << 1) | 1];
    
            let p_lo = p[i << 1];
            let p_hi = p[(i << 1) | 1];
    
            let e_lo = eta_inv[i << 1];
            let e_hi = eta_inv[(i << 1) | 1];
    
            let df = f_hi - f_lo;
            let dq = q_hi - q_lo;
            let dp = p_hi - p_lo;
            let de = e_hi - e_lo;
    
            round_msg[0] += f_lo * q_lo * p_lo * e_lo;
            round_msg[1] += f_hi * q_hi * p_hi * e_hi;
    
            // t = 2,3,4
            let f2 = f_lo + two * df;
            let q2 = q_lo + two * dq;
            let p2 = p_lo + two * dp;
            let e2 = e_lo + two * de;
            round_msg[2] += f2 * q2 * p2 * e2;
    
            let f3 = f_lo + three * df;
            let q3 = q_lo + three * dq;
            let p3 = p_lo + three * dp;
            let e3 = e_lo + three * de;
            round_msg[3] += f3 * q3 * p3 * e3;
    
            let f4 = f_lo + four * df;
            let q4 = q_lo + four * dq;
            let p4 = p_lo + four * dp;
            let e4 = e_lo + four * de;
            round_msg[4] += f4 * q4 * p4 * e4;
        }
    
        round_msg
    }
}


/// Forward (NTT) vs inverse (INTT) Fourier mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FourierMode { NTT, INTT }

/// https://dl.acm.org/doi/epdf/10.1145/3460120.3485379
/// section 3.1 (sepcifically the fast verifier section)
pub struct FFTSumcheck<F: Field, K: ExtensionField<F>> {
    _phantom: PhantomData<(F, K)>,
}

#[allow(non_snake_case)]
impl<F: Field, K: ExtensionField<F>> FFTSumcheck<F, K> {
    /// Assumes v, u were sampled from the transcript prior to this usage.
    /// `n_inv` must be `Some` when `mode` is `FourierMode::INTT`.
    pub fn prove(
        v: &[K],
        u: &[K],
        omega_n: F,
        log_n: usize,
        mode: FourierMode,
        n_inv: Option<F>,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        let n = 1 << log_n;
        let omega_eff = match mode {
            FourierMode::NTT => omega_n,
            FourierMode::INTT => omega_n.invert(),
        };

        let mut current_point: Vec<K> = v.to_vec();
        let A_F_full = Self::table_prefix(omega_eff, u, log_n, log_n - 1, mode, n_inv);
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
            let omega_2_exp_i_plus_1: F = omega_eff.power((n / order) as u32);

            // split formal variables into (x, b)
            let x = &current_point[..i];
            let b = current_point[i];

            // ~beta(x, z)
            let mut eq_x = tensor_expand(x);

            // A_prev = A_F^{(i-1)} on z in {0,1}^i (same normalization as A_F_full for INTT)
            let mut A_prev = match i {
                0 => {
                    let base = match mode {
                        FourierMode::NTT => K::ONE,
                        FourierMode::INTT => K::lift(n_inv.expect("n_inv must be provided for INTT mode")),
                    };
                    vec![base]
                }
                _ => Self::table_prefix(omega_eff, u, log_n, i - 1, mode, n_inv)
                    .into_iter()
                    .take(half)
                    .collect::<Vec<_>>(),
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
                let round_msg = round_msg_deg_3(&A_prev, &eq_x, &omega_factor)?;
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

        // Base case: single remaining table entry is 1 for NTT, n_inv for INTT
        let base_value = match mode {
            FourierMode::NTT => K::ONE,
            FourierMode::INTT => K::lift(n_inv.expect("n_inv required for INTT")),
        };
        debug_assert_eq!(current_claim, base_value, "FFT sumcheck base case");

        Ok(())
    }

    /// Assumes u, v were sampled from the transcript prior.
    /// `n_inv` is only required for `FourierMode::INTT` (for API consistency); it is not used in verify.
    pub fn verify(
        v: &[K],
        u: &[K],
        omega_n: F,
        log_n: usize,
        mode: FourierMode,
        n_inv: Option<F>,
        transcript: &mut VerifierTranscript<K>,
    ) -> Result<(), Error> {
        let omega_eff = match mode {
            FourierMode::NTT => omega_n,
            FourierMode::INTT => omega_n.invert(),
        };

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
            carried_claim = claim * (eq_r_eval(&x, &challenges) * Self::omega_factor_eval(omega_eff, &challenges, u, b, log_n, i)).invert();
            
            // the point for the next sumcheck stage are the challenges from this stage
            current_point = challenges;
        }

        // the final claim should be the base value (1 for NTT, n_inv for INTT)
        let base_value = match mode {
            FourierMode::NTT => K::ONE,
            FourierMode::INTT => K::lift(n_inv.expect("n_inv required for INTT")),
        };
        assert_eq!(carried_claim, base_value);

        Ok(())
    }


    /// Fourier table prefix with mode-specific normalization.
    /// Returns F_u_x(omega_eff, u, log_n, i_stop) scaled by n_inv when mode is INTT.
    /// Caller must pass `Some(n_inv)` when mode is INTT.
    fn table_prefix(
        omega_eff: F,
        u: &[K],
        log_n: usize,
        i_stop: usize,
        mode: FourierMode,
        n_inv_opt: Option<F>,
    ) -> Vec<K> {
        let mut t = Self::F_u_x(omega_eff, u, log_n, i_stop);
        if let FourierMode::INTT = mode {
            let n_inv = n_inv_opt.expect("n_inv must be provided for INTT mode");
            let n_inv_lifted = K::lift(n_inv);
            for x in t.iter_mut() {
                *x *= n_inv_lifted;
            }
        }
        t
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

    /// Closed form of (1 - u_i) + u_i * ~omega^{2^i}(r).
    /// `omega_eff` is the effective root of unity (omega_n for NTT, omega_n^{-1} for INTT).
    pub fn omega_factor_eval(omega_eff: F, r: &[K], u: &[K], b: K, log_n: usize, i: usize) -> K {
        let order = 1 << (i + 1);
        let half  = 1 << i;
        let omega_2_exp_i_plus_1: F = omega_eff.power(((1 << log_n) / order) as u32);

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

pub fn omega_n_powers<F: Field>(n: usize, omega_n: F) -> Vec<F> {
    (0..n).map(|i| omega_n.power(i as u32)).collect::<Vec<F>>()
}

pub fn omega_n_inv_powers<F: Field>(n: usize, omega_n: F) -> Vec<F> {
    omega_n_powers(n, omega_n.invert())
}

pub fn ntt_matrix<F: Field>(n: usize, omega_n_powers: &Vec<F>) -> Vec<F> {
    let mut ntt_matrix = vec![vec![F::ZERO; n]; n];
    for i in 0..n {
        for j in 0..n {
            ntt_matrix[i][j] = omega_n_powers[(i * j) % n];
        }
    }
    ntt_matrix.into_iter().flatten().collect::<Vec<F>>()
}

pub fn intt_matrix<F: Field>(n: usize, omega_n_inv_powers: &Vec<F>, n_inv_field_elm: F) -> Vec<F> {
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

/// https://math.stackexchange.com/questions/1613705/a-circulant-matrix-and-its-transpose
pub fn poly_transpose_circulant<F: Field>(v: &[F]) -> Vec<F> {
    let n = v.len();
    let mut out = vec![F::ZERO; n];
    out[0] = v[0];
    for k in 1..n { out[k] = -v[n - k]; }
    out
}

// rn this is specific to low to high folding
pub fn round_msg_deg_3<F: Field>(A_F_i_min_1: &[F], eq_v: &[F], omega_mle: &[F]) -> Result<Vec<F>, Error> {
    let two = F::ONE + F::ONE;
    let three = two + F::ONE;

    let mut round_msg = vec![F::ZERO; 4]; // deg 3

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
    fn test_ring_mul_sumcheck() {
        let mut rng = StdRng::seed_from_u64(0u64);
        let log_n = N.ilog2() as usize;

        let a = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let b = (0..N).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let c: Vec<F> = circulant_matrix_ring_mul(&a, &b);
    
        let n_inv_field_elm = Fp257(N as u16).invert();

        let mut transcript = ProverTranscript::<K>::new();
        RingMulSumcheck::<F, K>::prove(&a, &b, &c, log_n, OMEGA_N, OMEGA_2N, n_inv_field_elm, &mut transcript).unwrap();
    }

    #[test] 
    fn test_fft_sumcheck() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let F = ntt_matrix(N, &omega_n_powers(N, OMEGA_N));
        let log_n = N.ilog2() as usize;

        let mut transcript = ProverTranscript::<K>::new();

        let v = (0..log_n).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let u = (0..log_n).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
    
        FFTSumcheck::<F, K>::prove(&v, &u, OMEGA_N, log_n, FourierMode::NTT, None, &mut transcript).unwrap();

        let mut verifier_transcript = transcript.to_verifier();
        FFTSumcheck::<F, K>::verify(&v, &u, OMEGA_N, log_n, FourierMode::NTT, None, &mut verifier_transcript).unwrap();
    }

    #[test]
    fn test_fft_sumcheck_intt() {
        let mut rng = StdRng::seed_from_u64(0u64);
        let log_n = N.ilog2() as usize;
        let n_inv = Fp257(N as u16).invert();

        let mut transcript = ProverTranscript::<K>::new();
        let v = (0..log_n).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let u = (0..log_n).map(|_| K::random(&mut rng)).collect::<Vec<K>>();

        FFTSumcheck::<F, K>::prove(&v, &u, OMEGA_N, log_n, FourierMode::INTT, Some(n_inv), &mut transcript).unwrap();

        let mut verifier_transcript = transcript.to_verifier();
        FFTSumcheck::<F, K>::verify(&v, &u, OMEGA_N, log_n, FourierMode::INTT, Some(n_inv), &mut verifier_transcript).unwrap();
    }

    /// INTT: explicit matrix-vector MLE (F_inv with ω^{-1} and 1/n) vs linear-time table.
    /// The prover's initial claim is inner_product(table, eq_v); we compare it to the explicit INTT MLE at (u, v).
    #[test]
    fn test_linear_time_intt_mle_matches_explicit() {
        let mut rng = StdRng::seed_from_u64(0u64);
        let log_n = N.ilog2() as usize;
        let n = 1 << log_n;
        let n_inv = Fp257(N as u16).invert();

        let v = (0..log_n).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let u = (0..log_n).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_u = tensor_expand(&u);
        let eq_v = tensor_expand(&v);

        // Explicit INTT table: A[y] = sum_x F_inv[x][y] * eq_u[x] (MLE of INTT row at u)
        let omega_n_inv_powers = omega_n_inv_powers(n, OMEGA_N);
        let f_inv = intt_matrix(n, &omega_n_inv_powers, n_inv);
        let mut a_explicit = vec![K::ZERO; n];
        for y in 0..n {
            for x in 0..n {
                a_explicit[y] += K::lift(f_inv[x * n + y]) * eq_u[x];
            }
        }
        let claim_explicit = inner_product(&a_explicit, &eq_v);

        // Prover's first stage claim (initial current_claim) must match
        let mut transcript = ProverTranscript::<K>::new();
        FFTSumcheck::<F, K>::prove(&v, &u, OMEGA_N, log_n, FourierMode::INTT, Some(n_inv), &mut transcript).unwrap();
        let mut verifier = transcript.to_verifier();
        let first_claim = verifier.read_field_elm();

        assert_eq!(claim_explicit, first_claim, "INTT linear-time table claim must match explicit MLE");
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