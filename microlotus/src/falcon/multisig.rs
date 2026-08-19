use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, eq_r_eval, inner_product, tensor_expand},
    },
    falcon::{
        algebraic_check::FalconAlgebraicCheckProof,
        config::{FalconProofConfig, FalconProofParameterConfig},
        l2normcheck::{L2NormSumcheckProof, base_b_decomp},
        logup_star::{LogUpStarProof, build_weighted_pushforward},
        lookup_table::{
            build_decomp_squared_norm_lookup_tables, build_limb_reads, squared_norm_decomp,
        },
        ring_ops::crt::{crt_matrix, forward_crt, inverse_crt_matrix},
    },
    field::{
        extension_field::ExtensionField,
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    iopp::{
        fri::oracle_skip_by_target_increment, merkle_tree::MerkleTree,
        random_foldable_codes::RandomFoldableCode,
    },
    pcs::{
        basefold::{Basefold, BasefoldProof, verify_basefold_transparent},
        microlotus::{Microlotus, MicrolotusProof, verify_microlotus},
        pcs::PCSProver,
        ring_switching::{lift_unpacked_mle_coeffs, pack_mle},
    },
    profile,
};
use rand::{SeedableRng, rngs::StdRng};

/// Falcon multisignature instance with prover witness material.
#[allow(non_snake_case)]
pub struct FalconMultiSignatureProver<F, K, MT>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    t: Vec<F>,
    s0: Vec<F>,
    s1: Vec<F>,
    a: Vec<Vec<F>>,
    A: Vec<Vec<F>>,
    f: Vec<F>,
    y: Vec<Vec<F>>,
    c: Vec<Vec<F>>,
    s1_pcs: Option<Microlotus<F, K, MT>>,
    f_pcs: Option<Microlotus<F, K, MT>>,
    c_pcs: Option<Microlotus<F, K, MT>>,
}


/// Preprocessed public data
#[allow(non_snake_case)]
pub struct PreProcessed<F: Field, K: ExtensionField<F>, MT: MerkleTree> {
    pub CRT_matrix: Vec<K>,
    pub CRT_matrix_inv: Vec<K>,
    pub T: Vec<Vec<F>>,
    pub encoding_scheme: RandomFoldableCode<K>,
    pub h_CRT: Vec<F>,
    pub h_CRT_pcs: Microlotus<F, K, MT>, // probably dont need to store this here? should be fast to re-init
    pub h_CRT_commit: MT::Digest,
    pub transcript: ProofTranscript<K>, // preloaded w/ pub commitments 
}

#[derive(Clone, serde::Serialize)]
#[serde(bound(serialize = "F: serde::Serialize, K: serde::Serialize, MT::Digest: serde::Serialize"))]
#[allow(non_snake_case)]
pub struct FalconMultiSignatureProof<F: Field, K: Field, MT: MerkleTree> {
    pub t: Vec<F>,

    pub l2_norm: L2NormSumcheckProof<K>,
    pub v0_eval: K,
    pub v1_eval: K,

    pub logup_star: LogUpStarProof<K>,
    pub logup_y_commit: MT::Digest,
    pub logup_y_pcs: BasefoldProof<K, MT>,

    pub logup_star_f: LogUpStarProof<K>,
    pub logup_yf_commit: MT::Digest,
    pub logup_yf_pcs: BasefoldProof<K, MT>,

    pub algebraic_check: FalconAlgebraicCheckProof<K>,

    pub s1_commit: MT::Digest,
    pub f_commit: MT::Digest,
    pub c_commit: MT::Digest,

    pub s1_pcs: MicrolotusProof<K, MT>,
    pub f_pcs: MicrolotusProof<K, MT>,
    pub h_CRT_pcs: MicrolotusProof<K, MT>,
    pub c_pcs: Vec<MicrolotusProof<K, MT>>,
}

#[allow(non_snake_case)]
impl<F, K, MT> FalconMultiSignatureProver<F, K, MT>
where
    F: Field + OddPrimeTowerSubfield,
    K: Field + ExtensionField<F> + OddPrimeTowerExtension<F>,
    MT: MerkleTree,
{
    pub fn preprocess(
        h: &[F],
        config: &FalconProofConfig<F>, 
    ) -> Result<PreProcessed<F, K, MT>, Error> {
        profile!("FalconMultiSignatureProver::preprocess");

        let CRT_matrix = lift_unpacked_mle_coeffs::<F, K>(&crt_matrix(config.ring_degree, config.omega_2n));
        let CRT_matrix_inv = lift_unpacked_mle_coeffs::<F, K>(&inverse_crt_matrix(config.ring_degree, config.omega_2n));

        // squared norm lookup tables
        let T = build_decomp_squared_norm_lookup_tables(config)?;

        // init random foldable code tables 
        let mut rng = StdRng::seed_from_u64(42);
        let packed_h_log_n = (h.len().ilog2() as usize).saturating_sub(K::LOG_DEGREE);
        let max_encode_log_n = packed_h_log_n.max(config.lookup_table_log);
        let encoding_scheme = RandomFoldableCode::new(max_encode_log_n, config.inv_log_rate, &mut rng);

        // packed CRT coeffs of pub key h
        let unpacked_h_log_n = h.len().ilog2() as usize;
        let h_CRT = h
            .chunks(config.ring_degree)
            .flat_map(|row| forward_crt(row, config.omega_2n, config.omega_n))
            .collect::<Vec<_>>();

        // commit to packed CRT coeffs of pub key h (new transcript)
        let mut transcript = ProofTranscript::new();
        let mut h_CRT_pcs = Microlotus::<F, K, MT>::new(
            unpacked_h_log_n, 
            config.inv_log_rate, 
            config.num_fri_queries, 
            config.oracle_skip_arity
        );
        h_CRT_pcs.commit(&pack_mle(&h_CRT), &encoding_scheme, &mut transcript).unwrap();
        let h_CRT_commit = h_CRT_pcs.initial_commitment();

        Ok(PreProcessed {
            CRT_matrix,
            CRT_matrix_inv,
            T,
            encoding_scheme,
            h_CRT,
            h_CRT_pcs,
            h_CRT_commit,
            transcript,
        })
    }


    /// Generate witness data for the L2-norm / LogUp* / algebraic path.
    pub fn gen_witness(
        t: Vec<F>,
        s0: Vec<F>,
        s1: Vec<F>,
        pp: &PreProcessed<F, K, MT>,
        config: &FalconProofConfig<F>,
    ) -> Result<Self, Error> {
        profile!("FalconMultiSignatureProver::gen_witness");

        let num_limbs = config.num_limbs;
        let radix = config.radix as i64;
        let n = config.ring_degree;
        let num_signatures = config.num_signatures;
        let total_coeffs = 2 * n;

        // ã(k, σ, x, i) := T_k[s̃_x(σ, i)]
        let a = build_limb_reads(&s0, &s1, config, &pp.T)?;

        // b_k := digits of β² 
        let mut beta_digits = base_b_decomp(config.beta_squared, config.radix);
        beta_digits.resize(num_limbs, 0);

        // A(k, σ) := Σ_{x,i} ã(k, σ, x, i)
        let mut a_sums = vec![vec![0i64; num_limbs]; num_signatures];
        for (k, reads) in a.iter().enumerate() {
            for sigma in 0..num_signatures {
                let mut sum = 0i64;
                for coeff in 0..total_coeffs {
                    sum = sum
                        .checked_add(reads[sigma * total_coeffs + coeff].to_u64() as i64).unwrap()
                }
                a_sums[sigma][k] = sum;
            }
        }

        // f(σ, z): four squares of the integer slack β² − ||s(σ)||²
        // ỹ(k, σ, z) := T_k[f(σ, z)]
        let mut f = vec![F::ZERO; num_signatures * 4];
        let mut y = vec![vec![F::ZERO; num_signatures * 4]; num_limbs];
        let mut y_sums = vec![vec![0i64; num_limbs]; num_signatures];
        for sigma in 0..num_signatures {
            let mut l2 = 0u128;
            let mut radix_pow = 1u128;
            for k in 0..num_limbs {
                l2 += (a_sums[sigma][k] as u128) * radix_pow;
                radix_pow *= config.radix as u128;
            }
            let slack = config.beta_squared - l2;
            let mut squares = [0u64; 4];
            if slack != 0 {
                let max_a = slack.isqrt() as u64;
                'found: for a in 0..=max_a {
                    let n1 = slack - (a as u128) * (a as u128);
                    let mut m = n1;
                    while m > 0 && m % 4 == 0 {
                        m /= 4;
                    }
                    if m % 8 == 7 {
                        continue;
                    }
                    let max_b = n1.isqrt() as u64;
                    for b in 0..=max_b {
                        let n2 = n1 - (b as u128) * (b as u128);
                        let max_c = n2.isqrt() as u64;
                        for c in 0..=max_c {
                            let n3 = n2 - (c as u128) * (c as u128);
                            let d = n3.isqrt();
                            if d * d == n3 {
                                squares = [a, b, c, d as u64];
                                break 'found;
                            }
                        }
                    }
                }
            }
            for z in 0..4 {
                let fz = F::from_canonical_u64(squares[z]);
                f[sigma * 4 + z] = fz;
                let digits = squared_norm_decomp(fz, config)?;
                for k in 0..num_limbs {
                    y[k][sigma * 4 + z] = digits[k];
                    y_sums[sigma][k] += digits[k].to_u64() as i64;
                }
            }
        }

        // A_k + c_{k-1} = β_k + RADIX · c_k, with c_{-1} = 0 and honest c_{L-1} = 0.
        let mut A = vec![vec![F::ZERO; num_signatures]; num_limbs];
        let mut c = vec![vec![F::ZERO; num_signatures]; num_limbs];
        for sigma in 0..num_signatures {
            let mut c_in = 0i64;
            for k in 0..num_limbs {
                let a_k = a_sums[sigma][k] + y_sums[sigma][k];
                A[k][sigma] = F::from_canonical_u64(a_k as u64);
                let remainder = a_k + c_in - beta_digits[k] as i64;
                let c_out = remainder / radix;
                c[k][sigma] = F::from_canonical_u64(c_out as u64);
                c_in = c_out;
            }
        }

        Ok(FalconMultiSignatureProver {
            t,
            s0,
            s1,
            a,
            A,
            f,
            y,
            c,
            s1_pcs: None,
            f_pcs: None,
            c_pcs: None,
        })
    }

    pub fn commit(
        &mut self,
        config: &FalconProofConfig<F>,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(), Error> {
        profile!("FalconMultiSignatureProver::commit");

        let num_signatures = config.num_signatures;
        let limb_slots = config.num_limbs.next_power_of_two();
        let inv_log_rate = config.inv_log_rate;
        let num_fri_queries = config.num_fri_queries;
        let oracle_skip_arity = config.oracle_skip_arity;

        // helper to commit using Microlotus
        let mut commit_pcs = |unpacked: &[F]| -> Result<Microlotus<F, K, MT>, Error> {
            let mut pcs = Microlotus::<F, K, MT>::new(
                unpacked.len().ilog2() as usize,
                inv_log_rate,
                num_fri_queries,
                oracle_skip_arity,
            );
            pcs.commit(&pack_mle(&unpacked), encoding_scheme, transcript)?;
            Ok(pcs)
        };

        self.s1_pcs = Some(commit_pcs(&self.s1)?);
        self.f_pcs = Some(commit_pcs(&self.f)?);
        let mut c_flat = vec![F::ZERO; limb_slots * num_signatures];
        for (k, row) in self.c.iter().enumerate() {
            c_flat[k * num_signatures..(k + 1) * num_signatures].copy_from_slice(row);
        }
        self.c_pcs = Some(commit_pcs(&c_flat)?);

        Ok(())
    }

    // Assumes commitment has already taken place
    pub fn prove(
        &mut self,
        config: &FalconProofConfig<F>,
        pp: &mut PreProcessed<F, K, MT>,
    ) -> Result<FalconMultiSignatureProof<F, K, MT>, Error> {
        profile!("FalconMultiSignatureProver::prove");

        // extract things from config, pp, and self
        let PreProcessed {
            T,
            encoding_scheme,
            transcript,
            CRT_matrix,
            CRT_matrix_inv,
            h_CRT,
            h_CRT_pcs,
            ..
        } = pp;
        let num_limbs = config.num_limbs;
        let num_signatures = config.num_signatures;
        let n = config.ring_degree;
        let total_coeffs = 2 * n;
        let nu = n.ilog2() as usize;
        let mu = num_signatures.ilog2() as usize;
        let log_limb_slots = num_limbs.next_power_of_two().ilog2() as usize;
        let table_log = config.lookup_table_log;
        let table_len = 1usize << table_log;
        let inv_log_rate = config.inv_log_rate;
        let num_fri_queries = config.num_fri_queries;
        let oracle_skip_arity = config.oracle_skip_arity;
        let s1_commit = self.s1_pcs.as_mut().unwrap().initial_commitment();
        let f_commit = self.f_pcs.as_mut().unwrap().initial_commitment();
        let c_commit = self.c_pcs.as_mut().unwrap().initial_commitment();

        // bind public message hash 
        transcript.absorb_base_field_vec(&self.t);

        // lift polys to ext
        let a_lift = self
            .A
            .iter()
            .map(|row| lift_unpacked_mle_coeffs::<F, K>(row))
            .collect::<Vec<_>>();
        let c_lift = self
            .c
            .iter()
            .map(|row| lift_unpacked_mle_coeffs::<F, K>(row))
            .collect::<Vec<_>>();
        let a_reads = self
            .a
            .iter()
            .map(|row| lift_unpacked_mle_coeffs::<F, K>(row))
            .collect::<Vec<_>>();
        let y_reads = self
            .y
            .iter()
            .map(|row| lift_unpacked_mle_coeffs::<F, K>(row))
            .collect::<Vec<_>>();

        // sample zerocheck challenge for the l2 norm sumcheck
        let alpha = transcript.squeeze_field_vector(mu);

        // prove l2 norm (carry + A composition)
        let (l2_proof, lambda, rho, gamma, gamma_z) = L2NormSumcheckProof::prove(
            config,
            &a_lift,
            &c_lift,
            &a_reads,
            &y_reads,
            &alpha,
            transcript,
        )?;
        let a_eval = l2_proof.a_read_sumcheck.mle_eval_claim;
        let y_eval = l2_proof.y_read_sumcheck.mle_eval_claim;
        let mut lambda_pows = Vec::with_capacity(num_limbs);
        let mut lambda_pow = K::ONE;
        for _ in 0..num_limbs {
            lambda_pows.push(lambda_pow);
            lambda_pow = lambda_pow * lambda;
        }

        // build logup* pushforward
        let mut I_s = Vec::with_capacity(num_signatures * total_coeffs);
        for sigma in 0..num_signatures {
            I_s.extend_from_slice(&self.s0[sigma * n..(sigma + 1) * n]);
            I_s.extend_from_slice(&self.s1[sigma * n..(sigma + 1) * n]);
        }
        let Y_s = build_weighted_pushforward(&I_s, &gamma, &rho, table_len)?;

        // commit to logup* pushforward
        let mut y_basefold = Basefold::<K, MT>::new(
            table_log,
            inv_log_rate,
            num_fri_queries,
            oracle_skip_arity,
        );
        y_basefold.commit(&Y_s, encoding_scheme, transcript)?;
        let logup_y_commit = y_basefold.initial_commitment();

        // prove logup*
        let (logup_star_proof, I_point, Y_logup_point, Y_ip_point) =
            LogUpStarProof::prove(
                &I_s,
                &rho,
                &gamma,
                &lambda_pows,
                a_eval,
                T,
                &Y_s,
                transcript,
            )?;

        // prove batched PCS proof of LogUp* pushforward
        let logup_y_pcs = prove_batched_y_open(
            y_basefold,
            Y_s,
            logup_star_proof.Y_logup_eval,
            logup_star_proof.Y_inner_product_eval,
            &Y_logup_point,
            &Y_ip_point,
            encoding_scheme,
            transcript,
        )?;

        // eval v0, v1
        let mut r = I_point[..nu].to_vec();
        r.extend_from_slice(&I_point[nu + 1..]);
        let eq = tensor_expand(&r);
        let v0_eval = inner_product(&lift_unpacked_mle_coeffs::<F, K>(&self.s0), &eq);
        let v1_eval = inner_product(&lift_unpacked_mle_coeffs::<F, K>(&self.s1), &eq);
        transcript.absorb_field_elm(v0_eval);
        transcript.absorb_field_elm(v1_eval);

        // next, weighted pushforward for f
        let Y_f = build_weighted_pushforward(&self.f, &gamma_z, &rho, table_len)?;

        // commit to weighted pushforward for f
        let mut yf_basefold = Basefold::<K, MT>::new(
            table_log,
            inv_log_rate,
            num_fri_queries,
            oracle_skip_arity,
        );
        yf_basefold.commit(&Y_f, encoding_scheme, transcript)?;
        let logup_yf_commit = yf_basefold.initial_commitment();

        // prove LogUp* for f --> y
        let (logup_star_f, f_point, Yf_logup_point, Yf_ip_point) = LogUpStarProof::prove(
            &self.f,
            &rho,
            &gamma_z,
            &lambda_pows,
            y_eval,
            T,
            &Y_f,
            transcript,
        )?;

        // prove batched PCS proof of LogUp* pushforward for Y_f
        let logup_yf_pcs = prove_batched_y_open(
            yf_basefold,
            Y_f,
            logup_star_f.Y_logup_eval,
            logup_star_f.Y_inner_product_eval,
            &Yf_logup_point,
            &Yf_ip_point,
            encoding_scheme,
            transcript,
        )?;

        // extract rho_0 and rho_1 from I_point
        let (rho_1, rest) = I_point.split_at(nu);
        let rho_0 = &rest[1..];
        let s1_c = lift_unpacked_mle_coeffs::<F, K>(
            &self
                .s1
                .chunks(n)
                .flat_map(|row| forward_crt(row, config.omega_2n, config.omega_n))
                .collect::<Vec<_>>(),
        );

        // run algebraic check proof
        let (algebraic_proof, algebraic_claims) = FalconAlgebraicCheckProof::prove(
            &self.t,
            rho_0,
            rho_1,
            v0_eval,
            v1_eval,
            &lift_unpacked_mle_coeffs::<F, K>(h_CRT),
            &s1_c,
            CRT_matrix,
            CRT_matrix_inv,
            &lift_unpacked_mle_coeffs::<F, K>(&self.s1),
            transcript,
        )?;

        // c pcs proof
        let mut c_prover = Some(self.c_pcs.take().unwrap());
        let mut c_pcs = Vec::with_capacity(num_limbs);
        for k in 0..num_limbs {
            let mut point = rho.clone();
            for b in 0..log_limb_slots {
                point.push(if (k >> b) & 1 == 1 { K::ONE } else { K::ZERO });
            }
            let mut inst = if k + 1 == num_limbs {
                c_prover.take().unwrap()
            } else {
                c_prover.as_ref().unwrap().clone()
            };
            inst.set_eval_point(point);
            inst.set_eval_claim(l2_proof.c_evals[k]);
            c_pcs.push(inst.prove(encoding_scheme, transcript)?);
        }

        // f pcs proof
        let mut f_prover = self.f_pcs.take().unwrap();
        f_prover.set_eval_point(f_point);
        f_prover.set_eval_claim(logup_star_f.I_eval);
        let f_pcs = f_prover.prove(encoding_scheme, transcript)?;

        // s1 pcs proof
        let s_point = &algebraic_claims.s_point;
        let mut algebraic_s1_point = s_point[1 + mu..].to_vec();
        algebraic_s1_point.extend_from_slice(&s_point[1..1 + mu]);
        let mut s1_prover = self.s1_pcs.take().unwrap();
        s1_prover.set_eval_point(algebraic_s1_point);
        s1_prover.set_eval_claim(algebraic_claims.s1_eval);
        let s1_pcs = s1_prover.prove(encoding_scheme, transcript)?;

        // h_CRT pcs proof
        let mut h_CRT_prover = h_CRT_pcs.clone();
        h_CRT_prover.set_eval_point(algebraic_claims.h_c_point.clone());
        h_CRT_prover.set_eval_claim(algebraic_claims.h_c_value);
        let h_CRT_pcs = h_CRT_prover.prove(encoding_scheme, transcript)?;

        Ok(FalconMultiSignatureProof {
            t: self.t.clone(),
            l2_norm: l2_proof,
            v0_eval,
            v1_eval,
            logup_star: logup_star_proof,
            logup_y_commit,
            logup_y_pcs,
            logup_star_f,
            logup_yf_commit,
            logup_yf_pcs,
            algebraic_check: algebraic_proof,
            s1_commit,
            f_commit,
            c_commit,
            s1_pcs,
            f_pcs,
            h_CRT_pcs,
            c_pcs,
        })
    }
}

#[allow(non_snake_case)]
impl<F, K, MT> FalconMultiSignatureProof<F, K, MT>
where
    F: Field + OddPrimeTowerSubfield,
    K: Field + ExtensionField<F> + OddPrimeTowerExtension<F>,
    MT: MerkleTree,
{
    /// Replay L2 then LogUp* from the absorbed witness commitments.
    pub fn verify(
        proof: &Self,
        pp: &PreProcessed<F, K, MT>,
        config: &FalconProofConfig<F>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(), Error> {
        profile!("FalconMultiSignatureProof::verify");

        let num_limbs = config.num_limbs;
        let num_signatures = config.num_signatures;
        let n = config.ring_degree;
        let nu = n.ilog2() as usize;
        let mu = num_signatures.ilog2() as usize;
        let log_limb_slots = num_limbs.next_power_of_two().ilog2() as usize;
        let c_log_n = log_limb_slots + mu;
        let f_log_n = (4 * num_signatures).ilog2() as usize;
        let s1_log_n = (n * num_signatures).ilog2() as usize;
        let table_log = config.lookup_table_log;
        let inv_log_rate = config.inv_log_rate;
        let num_fri_queries = config.num_fri_queries;
        let oracle_skip_arity = config.oracle_skip_arity;
        let oracle_skipping_arities =
            oracle_skip_by_target_increment(table_log, oracle_skip_arity).unwrap();

        // absorb commitments
        for commit in [
            &pp.h_CRT_commit,
            &proof.s1_commit,
            &proof.f_commit,
            &proof.c_commit,
        ] {
            transcript.absorb_bytes(MT::digest_to_bytes(commit).as_slice());
        }

        // bind public message hash 
        transcript.absorb_base_field_vec(&proof.t);

        // squeeze zerocheck challenge for l2 norm sumcheck
        let alpha = transcript.squeeze_field_vector(mu);

        // verify l2 norm sumcheck (carry + A composition)
        let (lambda, rho, gamma, gamma_z) =
            L2NormSumcheckProof::verify(config, &alpha, &proof.l2_norm, transcript);
        let c_evals = &proof.l2_norm.c_evals;

        // powers of lambda for batched LogUp*
        let mut lambda_pows = Vec::with_capacity(num_limbs);
        let mut lambda_pow = K::ONE;
        for _ in 0..num_limbs {
            lambda_pows.push(lambda_pow);
            lambda_pow = lambda_pow * lambda;
        }

        // absorb LogUp* commitment to pushforward Y
        transcript.absorb_bytes(MT::digest_to_bytes(&proof.logup_y_commit).as_slice());
        
        // verify LogUp* proof
        let (I_point, Y_logup_point, Y_ip_point) = LogUpStarProof::verify::<F>(
            &proof.logup_star,
            proof.l2_norm.a_read_sumcheck.mle_eval_claim,
            &pp.T,
            &rho,
            &gamma,
            &lambda_pows,
            table_log,
            transcript,
        );

        let eta = transcript.squeeze_field_elm();
        verify_basefold_transparent::<K, MT>(
            transcript,
            &proof.logup_y_pcs,
            &proof.logup_y_commit,
            proof.logup_star.Y_logup_eval + eta * proof.logup_star.Y_inner_product_eval,
            |r| eq_r_eval(&Y_logup_point, r) + eta * eq_r_eval(&Y_ip_point, r),
            &pp.encoding_scheme,
            table_log,
            inv_log_rate,
            &oracle_skipping_arities,
            num_fri_queries,
            false,
        );

        transcript.absorb_field_elm(proof.v0_eval);
        transcript.absorb_field_elm(proof.v1_eval);
        assert_eq!(
            proof.logup_star.I_eval,
            (K::ONE - I_point[nu]) * proof.v0_eval + I_point[nu] * proof.v1_eval
        );

        transcript.absorb_bytes(MT::digest_to_bytes(&proof.logup_yf_commit).as_slice());
        let (f_point, Yf_logup_point, Yf_ip_point) = LogUpStarProof::verify::<F>(
            &proof.logup_star_f,
            proof.l2_norm.y_read_sumcheck.mle_eval_claim,
            &pp.T,
            &rho,
            &gamma_z,
            &lambda_pows,
            table_log,
            transcript,
        );

        let eta_f = transcript.squeeze_field_elm();
        verify_basefold_transparent::<K, MT>(
            transcript,
            &proof.logup_yf_pcs,
            &proof.logup_yf_commit,
            proof.logup_star_f.Y_logup_eval + eta_f * proof.logup_star_f.Y_inner_product_eval,
            |r| eq_r_eval(&Yf_logup_point, r) + eta_f * eq_r_eval(&Yf_ip_point, r),
            &pp.encoding_scheme,
            table_log,
            inv_log_rate,
            &oracle_skipping_arities,
            num_fri_queries,
            false,
        );

        let (rho_1, rest) = I_point.split_at(nu);
        let rho_0 = &rest[1..];
        let algebraic_claims = FalconAlgebraicCheckProof::verify(
            &proof.t,
            rho_0,
            rho_1,
            proof.v0_eval,
            proof.v1_eval,
            &pp.CRT_matrix,
            &pp.CRT_matrix_inv,
            &proof.algebraic_check,
            transcript,
        )?;

        assert_eq!(proof.c_pcs.len(), num_limbs);
        for (k, c_pcs) in proof.c_pcs.iter().enumerate() {
            let mut point = rho.clone();
            for b in 0..log_limb_slots {
                point.push(if (k >> b) & 1 == 1 { K::ONE } else { K::ZERO });
            }
            verify_microlotus::<F, K, MT>(
                transcript,
                c_pcs,
                &proof.c_commit,
                c_evals[k],
                &point,
                &pp.encoding_scheme,
                c_log_n,
                inv_log_rate,
                oracle_skip_arity,
                num_fri_queries,
                false,
            );
        }

        verify_microlotus::<F, K, MT>(
            transcript,
            &proof.f_pcs,
            &proof.f_commit,
            proof.logup_star_f.I_eval,
            &f_point,
            &pp.encoding_scheme,
            f_log_n,
            inv_log_rate,
            oracle_skip_arity,
            num_fri_queries,
            false,
        );

        let s_point = &algebraic_claims.s_point;
        let mut algebraic_s1_point = s_point[1 + mu..].to_vec();
        algebraic_s1_point.extend_from_slice(&s_point[1..1 + mu]);
        verify_microlotus::<F, K, MT>(
            transcript,
            &proof.s1_pcs,
            &proof.s1_commit,
            algebraic_claims.s1_eval,
            &algebraic_s1_point,
            &pp.encoding_scheme,
            s1_log_n,
            inv_log_rate,
            oracle_skip_arity,
            num_fri_queries,
            false,
        );

        verify_microlotus::<F, K, MT>(
            transcript,
            &proof.h_CRT_pcs,
            &pp.h_CRT_commit,
            algebraic_claims.h_c_value,
            &algebraic_claims.h_c_point,
            &pp.encoding_scheme,
            s1_log_n,
            inv_log_rate,
            oracle_skip_arity,
            num_fri_queries,
            false,
        );

        Ok(())
    }
}

/// Y(p1) + η Y(p2) = ⟨Y, eq(p1) + η eq(p2)⟩
#[allow(non_snake_case)]
fn prove_batched_y_open<K: Field, MT: MerkleTree>(
    mut pcs: Basefold<K, MT>,
    Y: Vec<K>,
    y1: K,
    y2: K,
    p1: &[K],
    p2: &[K],
    encoding_scheme: &RandomFoldableCode<K>,
    transcript: &mut ProofTranscript<K>,
) -> Result<BasefoldProof<K, MT>, Error> {
    let eta = transcript.squeeze_field_elm();
    let mut eq = tensor_expand(p1);
    for (eq_i, eq2_i) in eq.iter_mut().zip(tensor_expand(p2)) {
        *eq_i += eta * eq2_i;
    }
    PCSProver::setup_sumcheck(&mut pcs, y1 + eta * y2, Y, eq);
    PCSProver::prove(pcs, encoding_scheme, transcript)
}

#[allow(non_snake_case)]
#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        falcon::{
            algebraic_check::load_from_test_vectors,
            constants::{NUM_LIMBS, RADIX},
        },
        field::FalconOddPrimeTower8,
        field::falcon::Fp12289,
        iopp::merkle_tree::MerkleTreeKeccak,
    };

    type F = Fp12289;
    type K = FalconOddPrimeTower8;
    type MT = MerkleTreeKeccak;

    const VALID: bool = true;
    const INVALID: bool = false;

    fn run(num_signatures: usize, valid: bool) {

        // load in test vectors
        let test_vectors = load_from_test_vectors(num_signatures);

        // signature components
        let s0 = test_vectors.s0.into_iter().flatten().collect::<Vec<_>>();
        let s1 = test_vectors.s1.into_iter().flatten().collect::<Vec<_>>();
        let h = test_vectors.h.into_iter().flatten().collect::<Vec<_>>();
        let t = test_vectors.t;

        // proof config
        let config = FalconProofConfig::init_config(
            test_vectors.ring_degree, num_signatures);

        // preprocess
        let mut pp = FalconMultiSignatureProver::<F, K, MT>::preprocess(
            &h, &config).unwrap();

        // generate witness materials
        let mut prover = FalconMultiSignatureProver::<F, K, MT>::gen_witness(t, s0, s1, &pp, &config).unwrap();
        if !valid {
            prover.s0[0] += F::ONE;
        }

        prover.commit(
            &config,
            &pp.encoding_scheme,
            &mut pp.transcript,
        ).unwrap();

        let proof = prover.prove(&config, &mut pp).unwrap();

        let mut verifier_transcript = ProofTranscript::new();
        FalconMultiSignatureProof::<F, K, MT>::verify(&proof, &pp, &config, &mut verifier_transcript).unwrap();
    }

    #[test]
    fn test_honest_witness_final_carry_is_zero() {
        assert_eq!(RADIX, 9);
        assert_eq!(NUM_LIMBS, 8);

        let num_signatures = 8;
        let test_vectors = load_from_test_vectors(num_signatures);
        let s0 = test_vectors.s0.into_iter().flatten().collect::<Vec<_>>();
        let s1 = test_vectors.s1.into_iter().flatten().collect::<Vec<_>>();
        let h = test_vectors.h.into_iter().flatten().collect::<Vec<_>>();
        let t = test_vectors.t;
        let config = FalconProofConfig::init_config(test_vectors.ring_degree, num_signatures);
        assert_eq!(config.radix, RADIX);
        assert_eq!(config.num_limbs, NUM_LIMBS);

        let pp = FalconMultiSignatureProver::<F, K, MT>::preprocess(&h, &config).unwrap();
        let prover =
            FalconMultiSignatureProver::<F, K, MT>::gen_witness(t, s0, s1, &pp, &config).unwrap();

        assert_eq!(prover.c.len(), NUM_LIMBS);
        for &carry in &prover.c[NUM_LIMBS - 1] {
            assert_eq!(carry, F::ZERO, "honest final carry c_7 must be 0");
        }
    }

    #[test]
    fn run_valid() {
        run(8, VALID);
    }

    #[test]
    #[should_panic]
    fn run_invalid() {
        run(8, INVALID);
    }
}
