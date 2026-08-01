use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, tensor_expand},
    },
    falcon::{
        algebraic_check::FalconAlgebraicCheckProof,
        config::{FalconProofConfig, init_config},
        constants::NUM_LIMBS,
        l2normcheck::{L2NormSumcheckProof, base_b_decomp},
        logup_star::{FalconLogUpStarProof, build_weighted_pushforward},
        lookup_table::{build_decomp_squared_norm_lookup_tables, build_limb_reads},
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
        basefold::{Basefold, BasefoldProof, verify_basefold},
        microlotus::{Microlotus, MicrolotusProof, verify_microlotus},
        pcs::PCSProver,
        ring_switching::{lift_unpacked_mle_coeffs, pack_mle},
    },
    profile,
};
use rand::{SeedableRng, rngs::StdRng};

/// Falcon multisignature instance with prover witness material.
pub struct FalconMultiSignature<F, K, MT>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    // s1 falcon signature element collection lifted to the ext field
    s1_lift: Vec<K>,
    // CRT-domain public keys (flattened MLE coefficients)
    h_c: Vec<F>,
    // CRT domain falcon public key collection lifted to the ext field
    h_c_lift: Vec<K>,
    // CRT domain s1 falcon signature element collection lifted to the ext field
    s1_c_lift: Vec<K>,
    // Slack digits `w[k][σ]` (base field, for PCS)
    w: Vec<Vec<F>>,
    // Carry digits `c[k][σ]` (signed, wrapped into F; for PCS)
    c: Vec<Vec<F>>,
    // Extension-field lifts used by the L2 sumcheck
    a_lift: Vec<Vec<K>>,
    w_lift: Vec<Vec<K>>,
    c_lift: Vec<Vec<K>>,
    // PCS
    s1_pcs: Option<Microlotus<F, K, MT>>,
    h_c_pcs: Option<Microlotus<F, K, MT>>,
    w_flat_pcs: Option<Microlotus<F, K, MT>>,
    c_flat_pcs: Option<Microlotus<F, K, MT>>,
}

/// The following proof establishes that for a collection of N falcon signatures
/// (s0, s1), public key h, and message hash t, where t is shared across all
/// signatures (ie multiple signers for a single message), that the following
/// relations hold:
///
/// - L2-norm sumcheck: slack/carry relation and batched limb claim
/// - LogUp* proof that limb reads are valid squared-norm decompositions of (s0, s1)
/// - Algebraic Check: s0 + h * s1 = t over the falcon ring
#[derive(Clone)]
pub struct FalconMultiSignatureProof<F: Field, K: Field, MT: MerkleTree> {
    pub t: Vec<F>,

    pub l2_norm: L2NormSumcheckProof<K>,
    pub logup_star: FalconLogUpStarProof<K>,
    pub algebraic_check: FalconAlgebraicCheckProof<K>,

    pub logup_y_commitment: MT::Digest,
    pub logup_y_pcs_logup: BasefoldProof<K, MT>,
    pub logup_y_pcs_ip: BasefoldProof<K, MT>,

    pub w_pcs: Vec<MicrolotusProof<K, MT>>,
    pub c_pcs: Vec<MicrolotusProof<K, MT>>,
    pub algebraic_s1_pcs: MicrolotusProof<K, MT>,
    pub algebraic_h_c_pcs: MicrolotusProof<K, MT>,
}

impl<F, K, MT> FalconMultiSignature<F, K, MT>
where
    F: Field + OddPrimeTowerSubfield,
    K: Field + ExtensionField<F> + OddPrimeTowerExtension<F>,
    MT: MerkleTree,
{
    pub fn preprocess(ring_degree: usize, num_signatures: usize) -> PreProcessed<F, K> {
        Self::preprocess_with_config(init_config::<F>(ring_degree, num_signatures)).unwrap()
    }

    pub fn preprocess_with_config(
        config: FalconProofConfig<F>,
    ) -> Result<PreProcessed<F, K>, Error> {
        profile!("FalconMultiSignature::preprocess");
        let num_signatures = config.num_signatures;
        assert!(num_signatures.is_power_of_two() && num_signatures != 0);

        let ring_degree = config.ring_degree;
        let lookup_tables = build_decomp_squared_norm_lookup_tables(&config)?;

        let omega_2n = config.omega_2n;
        let omega_n = config.omega_n;
        let c = lift_unpacked_mle_coeffs::<F, K>(&crt_matrix(ring_degree, omega_2n));
        let c_inv = lift_unpacked_mle_coeffs::<F, K>(&inverse_crt_matrix(ring_degree, omega_2n));

        let s1_log = (num_signatures * ring_degree).ilog2() as usize;
        let limb_slots = config.num_limbs.next_power_of_two();
        let wc_log = (num_signatures * limb_slots).ilog2() as usize;
        let mut pcs_log_sizes = vec![s1_log, wc_log];
        pcs_log_sizes.sort_unstable();
        pcs_log_sizes.dedup();
        let max_witness_log_n = *pcs_log_sizes.last().unwrap();
        let mut rng = StdRng::seed_from_u64(42);
        let packed_log_n = max_witness_log_n.saturating_sub(K::LOG_DEGREE);
        let encoding_log_n = packed_log_n.max(config.lookup_table_log);
        let logup_encoding_log_n = config.lookup_table_log;

        let inv_log_rate = config.inv_log_rate;
        let num_fri_queries = config.num_fri_queries;
        let target_oracle_skip_arity = config.oracle_skip_arity;

        Ok(PreProcessed {
            config,
            ring_degree,
            num_signatures,
            nu: ring_degree.ilog2() as usize,
            mu: num_signatures.ilog2() as usize,
            omega_2n,
            omega_n,
            c,
            c_inv,
            lookup_tables,
            inv_log_rate,
            num_fri_queries,
            target_oracle_skip_arity,
            max_witness_log_n,
            encoding_scheme: RandomFoldableCode::new(encoding_log_n, inv_log_rate, &mut rng),
            logup_encoding_scheme: RandomFoldableCode::new(
                logup_encoding_log_n,
                inv_log_rate,
                &mut rng,
            ),
        })
    }

    /// Generate witness data for the L2-norm / LogUp* / algebraic path.
    pub fn generate_witness(s0: &[F], s1: &[F], h: &[F], pp: &PreProcessed<F, K>) -> Self {
        profile!("falcon_generate_witness");

        let s1_lift = lift_unpacked_mle_coeffs::<F, K>(s1);

        let h_c: Vec<F> = h
            .chunks(pp.ring_degree)
            .flat_map(|row| forward_crt(row, pp.omega_2n, pp.omega_n))
            .collect();
        let h_c_lift = lift_unpacked_mle_coeffs::<F, K>(&h_c);

        let s1_c_lift = lift_unpacked_mle_coeffs::<F, K>(
            &s1.chunks(pp.ring_degree)
                .flat_map(|row| forward_crt(row, pp.omega_2n, pp.omega_n))
                .collect::<Vec<_>>(),
        );

        let a = build_limb_reads(s0, s1, &pp.config, &pp.lookup_tables).unwrap();
        let num_limbs = NUM_LIMBS;
        let total_coeffs = 2 * pp.config.ring_degree;
        let num_signatures = pp.config.num_signatures;
        let mut a_sums = vec![vec![0u64; num_limbs]; num_signatures];
        for (k, reads) in a.iter().enumerate() {
            for sigma in 0..num_signatures {
                let mut sum = 0u64;
                let base = sigma * total_coeffs;
                for coeff in 0..total_coeffs {
                    sum = sum
                        .checked_add(reads[base + coeff].to_u64())
                        .expect("L2: A_k accumulation overflow");
                }
                a_sums[sigma][k] = sum;
            }
        }
        let mut beta_digits = base_b_decomp(pp.config.beta_squared - 1, pp.config.radix);
        beta_digits.resize(num_limbs, 0);
        let mut w_u64 = vec![vec![0u64; num_signatures]; num_limbs];
        let mut c_i64 = vec![vec![0i64; num_signatures]; num_limbs];
        for sigma in 0..num_signatures {
            let mut c_in = 0i64;
            for limb in 0..num_limbs {
                let beta_limb = beta_digits.get(limb).copied().unwrap_or(0) as i64;
                let a_limb = a_sums[sigma][limb] as i64;
                let x = a_limb + c_in - beta_limb;
                let w_limb = (-x).rem_euclid(pp.config.radix as i64) as u64;
                let c_out = (x + w_limb as i64).div_euclid(pp.config.radix as i64);
                w_u64[limb][sigma] = w_limb;
                c_i64[limb][sigma] = c_out;
                c_in = c_out;
            }
            assert_eq!(c_in, 0, "L2: final carry nonzero for signature {sigma}");
        }

        let w: Vec<Vec<F>> = w_u64
            .iter()
            .map(|limb| limb.iter().map(|&x| F::from_canonical_u64(x)).collect())
            .collect();
        let c: Vec<Vec<F>> = c_i64
            .iter()
            .map(|limb| limb.iter().copied().map(i64_to_field::<F>).collect())
            .collect();

        let a_lift = a
            .iter()
            .map(|r| lift_unpacked_mle_coeffs::<F, K>(r))
            .collect();
        let w_lift = w
            .iter()
            .map(|r| lift_unpacked_mle_coeffs::<F, K>(r))
            .collect();
        let c_lift = c
            .iter()
            .map(|r| lift_unpacked_mle_coeffs::<F, K>(r))
            .collect();

        Self {
            s1_lift,
            h_c,
            h_c_lift,
            s1_c_lift,
            w,
            c,
            a_lift,
            w_lift,
            c_lift,
            s1_pcs: None,
            h_c_pcs: None,
            w_flat_pcs: None,
            c_flat_pcs: None,
        }
    }

    pub fn commit(
        &mut self,
        s1: &[F],
        pp: &PreProcessed<F, K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(), Error> {
        profile!("falcon_commit");

        let mut commit_pcs = |unpacked_mle: &[F]| -> Result<Microlotus<F, K, MT>, Error> {
            let mut unpacked = unpacked_mle.to_vec();
            unpacked.resize(1 << unpacked.len().ilog2() as usize, F::ZERO);
            let packed_mle = pack_mle::<F, K>(&unpacked);
            let small_field_log_n = unpacked.len().ilog2() as usize;
            debug_assert_eq!(unpacked.len(), 1 << small_field_log_n);
            debug_assert_eq!(packed_mle.len(), 1 << (small_field_log_n - K::LOG_DEGREE));
            let mut pcs = Microlotus::<F, K, MT>::new(
                small_field_log_n,
                pp.inv_log_rate,
                pp.num_fri_queries,
                pp.target_oracle_skip_arity,
            );
            pcs.commit(&packed_mle, &pp.encoding_scheme, transcript)?;
            Ok(pcs)
        };

        self.s1_pcs = Some(commit_pcs(s1)?);
        self.h_c_pcs = Some(commit_pcs(&self.h_c)?);

        let limb_slots = NUM_LIMBS.next_power_of_two();
        let mut w_flat = vec![F::ZERO; self.w[0].len() * limb_slots];
        let mut c_flat = vec![F::ZERO; self.c[0].len() * limb_slots];
        for (k, (w_limb, c_limb)) in self.w.iter().zip(self.c.iter()).enumerate() {
            for (sigma, (&w_val, &c_val)) in w_limb.iter().zip(c_limb.iter()).enumerate() {
                w_flat[sigma * limb_slots + k] = w_val;
                c_flat[sigma * limb_slots + k] = c_val;
            }
        }
        self.w_flat_pcs = Some(commit_pcs(&w_flat)?);
        self.c_flat_pcs = Some(commit_pcs(&c_flat)?);

        Ok(())
    }

    // Assumes commitment has already taken place
    pub fn prove(
        &mut self,
        s0: &[F],
        s1: &[F],
        t: &[F],
        pp: &PreProcessed<F, K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<FalconMultiSignatureProof<F, K, MT>, Error> {
        profile!("falcon_prove");

        // sample zerocheck challenge for the l2 norm sumcheck
        let alpha = transcript.squeeze_field_vector(pp.mu);

        // prove the l2 norm sumcheck rounds
        let (l2_proof, lambda, rho, gamma, a_eval) = L2NormSumcheckProof::prove(
            &pp.config,
            &self.a_lift,
            &self.w_lift,
            &self.c_lift,
            &alpha,
            transcript,
        )?;

        // lambda powers from logup*
        let num_limbs = NUM_LIMBS;
        let mut lambda_pows = Vec::with_capacity(num_limbs);
        let mut lambda_pow = K::ONE;
        for _ in 0..num_limbs {
            lambda_pows.push(lambda_pow);
            lambda_pow = lambda_pow * lambda;
        }

        let y = build_weighted_pushforward(&pp.config, s0, s1, &gamma, &rho)?;
        let mut commit_transcript = ProofTranscript::<K>::new();
        let mut y_basefold = Basefold::<K, MT>::new(
            pp.config.lookup_table_log,
            pp.inv_log_rate,
            pp.num_fri_queries,
            pp.target_oracle_skip_arity,
        );
        PCSProver::commit(
            &mut y_basefold,
            &y,
            &pp.logup_encoding_scheme,
            &mut commit_transcript,
        )?;
        let logup_y_commitment = y_basefold.initial_commitment();
        transcript.absorb_bytes(MT::digest_to_bytes(&logup_y_commitment).as_slice());

        let (logup_star_proof, s_point, y_logup_point, y_ip_point) = FalconLogUpStarProof::prove(
            &pp.config,
            s0,
            s1,
            &rho,
            &gamma,
            &lambda_pows,
            a_eval,
            &pp.lookup_tables,
            &y,
            transcript,
        )?;

        // Open the same committed Y at both LogUp* evaluation points.
        let mut y_basefold_ip = y_basefold.clone();
        PCSProver::setup_sumcheck(
            &mut y_basefold,
            logup_star_proof.y_logup_eval,
            y.clone(),
            tensor_expand(&y_logup_point),
        );
        let logup_y_pcs_logup =
            PCSProver::prove(y_basefold, &pp.logup_encoding_scheme, transcript)?;
        PCSProver::setup_sumcheck(
            &mut y_basefold_ip,
            logup_star_proof.y_inner_product_eval,
            y,
            tensor_expand(&y_ip_point),
        );
        let logup_y_pcs_ip =
            PCSProver::prove(y_basefold_ip, &pp.logup_encoding_scheme, transcript)?;

        let (rho_1, rho_0) = s_point.split_at(pp.nu);
        let (algebraic_proof, algebraic_claims) = FalconAlgebraicCheckProof::prove(
            t,
            rho_0,
            rho_1,
            logup_star_proof.v0_eval,
            logup_star_proof.v1_eval,
            &self.h_c_lift,
            &self.s1_c_lift,
            &pp.c,
            &pp.c_inv,
            &self.s1_lift,
            transcript,
        )?;

        // All Microlotus openings at the end (w/c at ρ, then algebraic terminals).
        let mut w_flat_pcs = Some(self.w_flat_pcs.take().unwrap());
        let mut c_flat_pcs = Some(self.c_flat_pcs.take().unwrap());
        let log_limb_slots = num_limbs.next_power_of_two().ilog2() as usize;
        let mut w_pcs = Vec::with_capacity(num_limbs);
        let mut c_pcs = Vec::with_capacity(num_limbs);
        for k in 0..num_limbs {
            let mut point: Vec<K> = (0..log_limb_slots)
                .map(|b| if (k >> b) & 1 == 1 { K::ONE } else { K::ZERO })
                .collect();
            point.extend_from_slice(&rho);
            let w_pcs_inst = if k + 1 == num_limbs {
                w_flat_pcs.take().unwrap()
            } else {
                w_flat_pcs.as_ref().unwrap().clone()
            };
            w_pcs.push(prove_microlotus_opening(
                w_pcs_inst,
                point.clone(),
                l2_proof.w_evals[k],
                &pp.encoding_scheme,
                transcript,
            )?);

            let c_pcs_inst = if k + 1 == num_limbs {
                c_flat_pcs.take().unwrap()
            } else {
                c_flat_pcs.as_ref().unwrap().clone()
            };
            c_pcs.push(prove_microlotus_opening(
                c_pcs_inst,
                point,
                l2_proof.c_evals[k],
                &pp.encoding_scheme,
                transcript,
            )?);
        }

        let s1_pcs = self.s1_pcs.take().unwrap();
        let h_c_pcs = self.h_c_pcs.take().unwrap();

        let s_point = &algebraic_claims.s_point;
        let mut algebraic_sig_point = s_point[1 + pp.mu..].to_vec();
        algebraic_sig_point.extend_from_slice(&s_point[1..1 + pp.mu]);

        let algebraic_s1_pcs = prove_microlotus_opening(
            s1_pcs,
            algebraic_sig_point,
            algebraic_claims.s1_eval,
            &pp.encoding_scheme,
            transcript,
        )?;
        let algebraic_h_c_pcs = prove_microlotus_opening(
            h_c_pcs,
            algebraic_claims.h_c_point.clone(),
            algebraic_claims.h_c_value,
            &pp.encoding_scheme,
            transcript,
        )?;

        Ok(FalconMultiSignatureProof {
            t: t.to_vec(),
            l2_norm: l2_proof,
            logup_star: logup_star_proof,
            logup_y_commitment,
            logup_y_pcs_logup,
            logup_y_pcs_ip,
            algebraic_check: algebraic_proof,
            w_pcs,
            c_pcs,
            algebraic_s1_pcs,
            algebraic_h_c_pcs,
        })
    }

    /// Verify a Falcon multisignature proof.
    ///
    /// Replays the prover transcript from scratch. Oracle Merkle roots are recovered from the
    /// Microlotus opening proofs and absorbed first, then the interactive checks.
    pub fn verify(
        proof: &FalconMultiSignatureProof<F, K, MT>,
        pp: &PreProcessed<F, K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(), Error> {
        profile!("falcon_verify");

        let num_limbs = NUM_LIMBS;
        if proof.w_pcs.len() != num_limbs || proof.c_pcs.len() != num_limbs {
            return Err("Falcon PCS: w/c opening count mismatch".into());
        }
        if proof.w_pcs.is_empty() || proof.c_pcs.is_empty() {
            return Err("Falcon PCS: missing w/c openings".into());
        }

        let s1_root = microlotus_root::<K, MT>(&proof.algebraic_s1_pcs);
        let h_c_root = microlotus_root::<K, MT>(&proof.algebraic_h_c_pcs);
        let w_root = microlotus_root::<K, MT>(&proof.w_pcs[0]);
        let c_root = microlotus_root::<K, MT>(&proof.c_pcs[0]);
        for opening in &proof.w_pcs {
            if microlotus_root::<K, MT>(opening) != w_root {
                return Err("Falcon PCS: w openings disagree on commitment root".into());
            }
        }
        for opening in &proof.c_pcs {
            if microlotus_root::<K, MT>(opening) != c_root {
                return Err("Falcon PCS: c openings disagree on commitment root".into());
            }
        }

        for root in [&s1_root, &h_c_root, &w_root, &c_root] {
            transcript.absorb_bytes(MT::digest_to_bytes(root).as_slice());
        }

        let alpha = transcript.squeeze_field_vector(pp.mu);
        let (lambda, rho, gamma, a_eval, w_evals, c_evals) =
            L2NormSumcheckProof::verify(&pp.config, &alpha, &proof.l2_norm, transcript);

        let mut lambda_pows = Vec::with_capacity(num_limbs);
        let mut lambda_pow = K::ONE;
        for _ in 0..num_limbs {
            lambda_pows.push(lambda_pow);
            lambda_pow = lambda_pow * lambda;
        }

        transcript.absorb_bytes(MT::digest_to_bytes(&proof.logup_y_commitment).as_slice());
        let (s_point, y_logup_point, y_ip_point) = FalconLogUpStarProof::verify(
            &pp.config,
            &proof.logup_star,
            a_eval,
            &pp.lookup_tables,
            &rho,
            &gamma,
            &lambda_pows,
            transcript,
        );
        let oracle_skipping_arities = oracle_skip_by_target_increment(
            pp.config.lookup_table_log,
            pp.target_oracle_skip_arity,
        )
        .ok_or_else(|| "Falcon LogUp*: invalid Basefold oracle skip arities".to_string())?;
        verify_basefold::<K, MT>(
            transcript,
            &proof.logup_y_pcs_logup,
            &proof.logup_y_commitment,
            proof.logup_star.y_logup_eval,
            &y_logup_point,
            &pp.logup_encoding_scheme,
            pp.config.lookup_table_log,
            pp.inv_log_rate,
            &oracle_skipping_arities,
            pp.num_fri_queries,
            false,
        );
        verify_basefold::<K, MT>(
            transcript,
            &proof.logup_y_pcs_ip,
            &proof.logup_y_commitment,
            proof.logup_star.y_inner_product_eval,
            &y_ip_point,
            &pp.logup_encoding_scheme,
            pp.config.lookup_table_log,
            pp.inv_log_rate,
            &oracle_skipping_arities,
            pp.num_fri_queries,
            false,
        );

        let (rho_1, rho_0) = s_point.split_at(pp.nu);
        let algebraic_claims = FalconAlgebraicCheckProof::verify(
            &proof.t,
            rho_0,
            rho_1,
            proof.logup_star.v0_eval,
            proof.logup_star.v1_eval,
            &pp.c,
            &pp.c_inv,
            &proof.algebraic_check,
            transcript,
        )?;

        // All Microlotus openings at the end (w/c at ρ, then algebraic terminals).
        let encoding_scheme = &pp.encoding_scheme;
        let log_limb_slots = num_limbs.next_power_of_two().ilog2() as usize;
        let wc_log_n = log_limb_slots + pp.mu;
        for k in 0..num_limbs {
            let mut point: Vec<K> = (0..log_limb_slots)
                .map(|b| if (k >> b) & 1 == 1 { K::ONE } else { K::ZERO })
                .collect();
            point.extend_from_slice(&rho);
            verify_microlotus::<F, K, MT>(
                transcript,
                &proof.w_pcs[k],
                &w_root,
                w_evals[k],
                &point,
                encoding_scheme,
                wc_log_n,
                pp.inv_log_rate,
                pp.target_oracle_skip_arity,
                pp.num_fri_queries,
                false,
            );
            verify_microlotus::<F, K, MT>(
                transcript,
                &proof.c_pcs[k],
                &c_root,
                c_evals[k],
                &point,
                encoding_scheme,
                wc_log_n,
                pp.inv_log_rate,
                pp.target_oracle_skip_arity,
                pp.num_fri_queries,
                false,
            );
        }

        let s_point = &algebraic_claims.s_point;
        if s_point.len() <= 1 + pp.mu {
            return Err("algebraic s_point too short for sigma/position split".into());
        }
        let mut algebraic_sig_point = s_point[1 + pp.mu..].to_vec();
        algebraic_sig_point.extend_from_slice(&s_point[1..1 + pp.mu]);
        verify_microlotus::<F, K, MT>(
            transcript,
            &proof.algebraic_s1_pcs,
            &s1_root,
            algebraic_claims.s1_eval,
            &algebraic_sig_point,
            encoding_scheme,
            algebraic_sig_point.len(),
            pp.inv_log_rate,
            pp.target_oracle_skip_arity,
            pp.num_fri_queries,
            false,
        );

        verify_microlotus::<F, K, MT>(
            transcript,
            &proof.algebraic_h_c_pcs,
            &h_c_root,
            algebraic_claims.h_c_value,
            &algebraic_claims.h_c_point,
            encoding_scheme,
            algebraic_claims.h_c_point.len(),
            pp.inv_log_rate,
            pp.target_oracle_skip_arity,
            pp.num_fri_queries,
            false,
        );

        Ok(())
    }
}

/// Preprocessed public data
pub struct PreProcessed<F, K: Field> {
    pub config: FalconProofConfig<F>,
    // falcon ring degree (n)
    pub ring_degree: usize,
    // num falcon signatures (N)
    pub num_signatures: usize,
    // log ring degree
    pub nu: usize,
    // log num falcon signatures
    pub mu: usize,
    // primitive n and 2n roots of unity
    pub omega_2n: F,
    pub omega_n: F,
    // CRT and inverse CRT matrices
    pub c: Vec<K>,
    pub c_inv: Vec<K>,
    // limb decomposition lookup tables
    pub lookup_tables: Vec<Vec<F>>,
    pub inv_log_rate: usize,
    pub num_fri_queries: usize,
    pub target_oracle_skip_arity: usize,
    pub max_witness_log_n: usize,
    pub encoding_scheme: RandomFoldableCode<K>,
    /// Encoding sized exactly to the LogUp* padded lookup domain (`2^lookup_table_log`).
    pub logup_encoding_scheme: RandomFoldableCode<K>,
}

fn i64_to_field<F: Field + OddPrimeTowerSubfield>(x: i64) -> F {
    if x >= 0 {
        F::from_canonical_u64(x as u64)
    } else {
        -F::from_canonical_u64((-x) as u64)
    }
}

fn microlotus_root<K: Field, MT: MerkleTree>(proof: &MicrolotusProof<K, MT>) -> MT::Digest {
    proof
        .basefold
        .fri
        .merkle_proofs
        .first()
        .and_then(|p| p.root.clone())
        .unwrap()
}

fn prove_microlotus_opening<F, K, MT>(
    mut pcs: Microlotus<F, K, MT>,
    eval_point: Vec<K>,
    eval_claim: K,
    encoding_scheme: &RandomFoldableCode<K>,
    transcript: &mut ProofTranscript<K>,
) -> Result<MicrolotusProof<K, MT>, Error>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    pcs.set_eval_point(eval_point);
    pcs.set_eval_claim(eval_claim);
    pcs.prove(encoding_scheme, transcript)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        falcon::algebraic_check::load_from_test_vectors,
        field::FalconOddPrimeTower8,
        field::falcon::Fp12289,
        iopp::merkle_tree::MerkleTreeKeccak,
    };

    type F = Fp12289;
    type K = FalconOddPrimeTower8;
    type MT = MerkleTreeKeccak;

    fn setup(
        num_signatures: usize,
    ) -> (
        PreProcessed<F, K>,
        Vec<F>,
        Vec<F>,
        Vec<F>,
        Vec<F>,
        FalconMultiSignature<F, K, MT>,
    ) {
        let test_vectors = load_from_test_vectors(num_signatures);
        let ring_degree = test_vectors.ring_degree;
        let s0 = test_vectors.s0.into_iter().flatten().collect::<Vec<_>>();
        let s1 = test_vectors.s1.into_iter().flatten().collect::<Vec<_>>();
        let h = test_vectors.h.into_iter().flatten().collect::<Vec<_>>();
        let t = test_vectors.t;
        let pp = FalconMultiSignature::<F, K, MT>::preprocess(ring_degree, num_signatures);
        let instance = FalconMultiSignature::<F, K, MT>::generate_witness(&s0, &s1, &h, &pp);
        (pp, s0, s1, h, t, instance)
    }

    fn prove_instance(
        instance: &mut FalconMultiSignature<F, K, MT>,
        s0: &[F],
        s1: &[F],
        t: &[F],
        pp: &PreProcessed<F, K>,
    ) -> FalconMultiSignatureProof<F, K, MT> {
        let mut transcript = ProofTranscript::new();
        instance.commit(s1, pp, &mut transcript).unwrap();
        instance.prove(s0, s1, t, pp, &mut transcript).unwrap()
    }

    fn valid_proof() -> (PreProcessed<F, K>, FalconMultiSignatureProof<F, K, MT>) {
        let (pp, s0, s1, _h, t, mut instance) = setup(8);
        let proof = prove_instance(&mut instance, &s0, &s1, &t, &pp);
        (pp, proof)
    }

    fn assert_verify_fails(proof: &FalconMultiSignatureProof<F, K, MT>, pp: &PreProcessed<F, K>) {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut transcript = ProofTranscript::new();
            FalconMultiSignature::<F, K, MT>::verify(proof, pp, &mut transcript)
        }));
        match result {
            Ok(Ok(())) => panic!("expected Falcon multisig verification to fail"),
            Ok(Err(_)) => {}
            Err(_) => {}
        }
    }

    fn prove_verify_n(num_signatures: usize) {
        let (pp, s0, s1, _h, t, mut instance) = setup(num_signatures);
        let proof = prove_instance(&mut instance, &s0, &s1, &t, &pp);
        let mut transcript = ProofTranscript::new();
        FalconMultiSignature::<F, K, MT>::verify(&proof, &pp, &mut transcript).unwrap();
    }

    #[test]
    fn test_multisig_roundtrip_n8() {
        prove_verify_n(8);
    }

    #[test]
    fn test_multisig_roundtrip_n16() {
        prove_verify_n(16);
    }

    #[test]
    fn test_multisig_roundtrip_n32() {
        prove_verify_n(32);
    }

    #[test]
    fn test_config_radix8_nine_limbs() {
        let pp = FalconMultiSignature::<F, K, MT>::preprocess(512, 8);
        assert_eq!(pp.config.radix, 8);
        assert_eq!(pp.config.num_limbs, 9);
        assert_eq!(pp.lookup_tables.len(), 9);
    }

    #[test]
    fn test_rejects_mutated_l2_round_msg() {
        let (pp, mut proof) = valid_proof();
        proof.l2_norm.sumcheck.round_msgs[0][0] += K::ONE;
        assert_verify_fails(&proof, &pp);
    }

    #[test]
    fn test_rejects_mutated_l2_rho_round_msg() {
        let (pp, mut proof) = valid_proof();
        let rho_round = proof.l2_norm.sumcheck.round_msgs.len() - 1;
        proof.l2_norm.sumcheck.round_msgs[rho_round][0] += K::ONE;
        assert_verify_fails(&proof, &pp);
    }

    #[test]
    fn test_rejects_mutated_w_evals() {
        let (pp, mut proof) = valid_proof();
        proof.l2_norm.w_evals[0] += K::ONE;
        assert_verify_fails(&proof, &pp);
    }

    #[test]
    fn test_rejects_mutated_w_pcs_opening() {
        let (pp, mut proof) = valid_proof();
        if let Some(msg) = proof.w_pcs[0]
            .basefold
            .eval_sumcheck
            .round_msgs
            .first_mut()
        {
            msg[0] += K::ONE;
            assert_verify_fails(&proof, &pp);
        } else {
            panic!("expected w_pcs eval sumcheck round messages");
        }
    }

    #[test]
    fn test_rejects_mutated_logup_star_v0() {
        let (pp, mut proof) = valid_proof();
        proof.logup_star.v0_eval += K::ONE;
        assert_verify_fails(&proof, &pp);
    }

    #[test]
    fn test_rejects_mutated_algebraic_s1_pcs() {
        let (pp, mut proof) = valid_proof();
        if let Some(msg) = proof
            .algebraic_s1_pcs
            .basefold
            .eval_sumcheck
            .round_msgs
            .first_mut()
        {
            msg[0] += K::ONE;
            assert_verify_fails(&proof, &pp);
        } else {
            panic!("expected algebraic_s1_pcs eval sumcheck round messages");
        }
    }
}
