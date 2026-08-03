use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, eq_r_eval, tensor_expand},
    },
    falcon::{
        algebraic_check::FalconAlgebraicCheckProof,
        config::{FalconProofConfig, FalconProofParameterConfig},
        l2normcheck::{L2NormSumcheckProof, base_b_decomp},
        logup_star::{FalconLogUpStarProof, build_weighted_pushforward},
        lookup_table::{build_limb_read, build_squared_norm_lookup_limb},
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
        batched_microlotus::{
            BatchedMicrolotus, BatchedMicrolotusProof, LowerPointClaims,
            verify_batched_microlotus_multi_lower,
        },
        microlotus::{Microlotus, MicrolotusProof, verify_microlotus},
        pcs::{BatchedPCSProver, PCSProver},
        ring_switching::{lift_unpacked_mle_coeffs, pack_mle},
    },
    profile,
};
use rand::{SeedableRng, rngs::StdRng};
use std::time::Instant;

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
    /// Batched commitment to `[W_flat, C_flat]` (index 0 = W, index 1 = C).
    wc_pcs: Option<BatchedMicrolotus<F, K, MT>>,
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
    /// Combined Basefold opening of Y against `eq(y_logup) + eta * eq(y_ip)`.
    pub logup_y_pcs: BasefoldProof<K, MT>,

    /// W/C openings grouped by shared ring-switch upper point.
    pub wc_pcs_groups: Vec<WcOpeningGroupProof<K, MT>>,
    pub algebraic_s1_pcs: MicrolotusProof<K, MT>,
    pub algebraic_h_c_pcs: MicrolotusProof<K, MT>,
}

/// One BatchedMicrolotus multi-lower proof for every limb sharing an upper point.
#[derive(Clone)]
pub struct WcOpeningGroupProof<K: Field, MT: MerkleTree> {
    pub limb_indices: Vec<usize>,
    pub proof: BatchedMicrolotusProof<K, MT>,
}

impl<F, K, MT> FalconMultiSignature<F, K, MT>
where
    F: Field + OddPrimeTowerSubfield,
    K: Field + ExtensionField<F> + OddPrimeTowerExtension<F>,
    MT: MerkleTree,
{
    pub fn preprocess(ring_degree: usize, num_signatures: usize) -> PreProcessed<F, K> {
        Self::preprocess_with_config(FalconProofConfig::init_config(ring_degree, num_signatures))
            .unwrap()
    }

    pub fn preprocess_with_config(
        config: FalconProofConfig<F>,
    ) -> Result<PreProcessed<F, K>, Error> {
        profile!("FalconMultiSignature::preprocess");
        let num_signatures = config.num_signatures;
        assert!(num_signatures.is_power_of_two() && num_signatures != 0);

        let ring_degree = config.ring_degree;
        // Build one limb at a time so peak table RAM is one column, then retain
        // the full table for prove/verify (t_lambda batching).
        let mut lookup_tables = Vec::with_capacity(config.num_limbs);
        for limb_index in 0..config.num_limbs {
            lookup_tables.push(build_squared_norm_lookup_limb(&config, limb_index)?);
        }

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

        let num_limbs = pp.config.num_limbs;
        let total_coeffs = 2 * pp.config.ring_degree;
        let num_signatures = pp.config.num_signatures;
        let mut a_sums = vec![vec![0u64; num_limbs]; num_signatures];
        let mut a_lift = Vec::with_capacity(num_limbs);
        for k in 0..num_limbs {
            let reads = build_limb_read(s0, s1, &pp.config, k).unwrap();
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
            a_lift.push(lift_unpacked_mle_coeffs::<F, K>(&reads));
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
            wc_pcs: None,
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

        let limb_slots = pp.config.num_limbs.next_power_of_two();
        let mut w_flat = vec![F::ZERO; self.w[0].len() * limb_slots];
        let mut c_flat = vec![F::ZERO; self.c[0].len() * limb_slots];
        for (k, (w_limb, c_limb)) in self.w.iter().zip(self.c.iter()).enumerate() {
            for (sigma, (&w_val, &c_val)) in w_limb.iter().zip(c_limb.iter()).enumerate() {
                w_flat[sigma * limb_slots + k] = w_val;
                c_flat[sigma * limb_slots + k] = c_val;
            }
        }
        // Pad both flats to the same power-of-two length, then pack.
        let wc_len = 1usize << (w_flat.len().max(1)).ilog2() as usize;
        w_flat.resize(wc_len, F::ZERO);
        c_flat.resize(wc_len, F::ZERO);
        let packed_w = pack_mle::<F, K>(&w_flat);
        let packed_c = pack_mle::<F, K>(&c_flat);
        let small_field_log_n = wc_len.ilog2() as usize;
        debug_assert_eq!(packed_w.len(), packed_c.len());
        debug_assert_eq!(packed_w.len(), 1 << (small_field_log_n - K::LOG_DEGREE));

        // Index 0 = W_flat, index 1 = C_flat. Commit absorbs W root then C root.
        let packed_mles = vec![packed_w, packed_c];
        let mut wc_pcs = BatchedMicrolotus::<F, K, MT>::new(
            small_field_log_n,
            pp.inv_log_rate,
            pp.num_fri_queries,
            pp.target_oracle_skip_arity,
        );
        wc_pcs.commit(&packed_mles, &pp.encoding_scheme, transcript)?;
        wc_pcs.set_mles(packed_mles);
        self.wc_pcs = Some(wc_pcs);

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
        let prove_start = Instant::now();

        // sample zerocheck challenge for the l2 norm sumcheck
        let alpha = transcript.squeeze_field_vector(pp.mu);

        // prove the l2 norm sumcheck rounds
        let t0 = Instant::now();
        let (l2_proof, lambda, rho, gamma, a_eval) = L2NormSumcheckProof::prove(
            &pp.config,
            &self.a_lift,
            &self.w_lift,
            &self.c_lift,
            &alpha,
            transcript,
        )?;
        eprintln!("falcon prove: l2_norm {:?}", t0.elapsed());

        // lambda powers from logup*
        let num_limbs = pp.config.num_limbs;
        let mut lambda_pows = Vec::with_capacity(num_limbs);
        let mut lambda_pow = K::ONE;
        for _ in 0..num_limbs {
            lambda_pows.push(lambda_pow);
            lambda_pow = lambda_pow * lambda;
        }

        let t0 = Instant::now();
        let y = build_weighted_pushforward(&pp.config, s0, s1, &gamma, &rho)?;
        eprintln!("falcon prove: pushforward {:?}", t0.elapsed());

        let t0 = Instant::now();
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
        eprintln!("falcon prove: logup_y_commit {:?}", t0.elapsed());

        let t0 = Instant::now();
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
        eprintln!("falcon prove: logup_star {:?}", t0.elapsed());

        // Combined Y opening: after LogUp*, y commitment, both points, and both
        // evaluation claims are transcript-fixed. Sample eta and prove once that
        // <Y, eq(y_logup) + eta * eq(y_ip)> = y0 + eta * y1.
        let t0 = Instant::now();
        let eta = transcript.squeeze_field_elm();
        let (combined_y_claim, q_mle) = combine_y_opening_claims(
            logup_star_proof.y_logup_eval,
            logup_star_proof.y_inner_product_eval,
            &y_logup_point,
            &y_ip_point,
            eta,
        );
        PCSProver::setup_sumcheck(&mut y_basefold, combined_y_claim, y, q_mle);
        let logup_y_pcs = PCSProver::prove(y_basefold, &pp.logup_encoding_scheme, transcript)?;
        eprintln!("falcon prove: logup_y_pcs {:?}", t0.elapsed());

        let t0 = Instant::now();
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
        eprintln!("falcon prove: algebraic_check {:?}", t0.elapsed());

        // Batched [W_flat, C_flat] openings grouped by ring-switch upper point.
        let t0 = Instant::now();
        let mut wc_pcs_state = Some(self.wc_pcs.take().unwrap());
        let log_limb_slots = num_limbs.next_power_of_two().ilog2() as usize;
        let groups = group_limb_openings_by_upper_point::<F, K>(
            &rho,
            log_limb_slots,
            num_limbs,
            &l2_proof.w_evals,
            &l2_proof.c_evals,
        );
        let expected_groups = 1usize << log_limb_slots.saturating_sub(K::LOG_DEGREE);
        debug_assert_eq!(groups.len(), expected_groups);
        let num_groups = groups.len();
        let mut wc_pcs_groups = Vec::with_capacity(num_groups);
        for (g_idx, group) in groups.into_iter().enumerate() {
            let pcs_inst = if g_idx + 1 == num_groups {
                wc_pcs_state.take().unwrap()
            } else {
                wc_pcs_state.as_ref().unwrap().clone()
            };
            wc_pcs_groups.push(prove_wc_opening_group(
                pcs_inst,
                group,
                &pp.encoding_scheme,
                transcript,
            )?);
        }
        eprintln!("falcon prove: wc_pcs {:?}", t0.elapsed());

        let s1_pcs = self.s1_pcs.take().unwrap();
        let h_c_pcs = self.h_c_pcs.take().unwrap();

        let s_point = &algebraic_claims.s_point;
        let mut algebraic_sig_point = s_point[1 + pp.mu..].to_vec();
        algebraic_sig_point.extend_from_slice(&s_point[1..1 + pp.mu]);

        let t0 = Instant::now();
        let algebraic_s1_pcs = prove_microlotus_opening(
            s1_pcs,
            algebraic_sig_point,
            algebraic_claims.s1_eval,
            &pp.encoding_scheme,
            transcript,
        )?;
        eprintln!("falcon prove: algebraic_s1_pcs {:?}", t0.elapsed());

        let t0 = Instant::now();
        let algebraic_h_c_pcs = prove_microlotus_opening(
            h_c_pcs,
            algebraic_claims.h_c_point.clone(),
            algebraic_claims.h_c_value,
            &pp.encoding_scheme,
            transcript,
        )?;
        eprintln!("falcon prove: algebraic_h_c_pcs {:?}", t0.elapsed());
        eprintln!("falcon prove: total {:?}", prove_start.elapsed());

        Ok(FalconMultiSignatureProof {
            t: t.to_vec(),
            l2_norm: l2_proof,
            logup_star: logup_star_proof,
            logup_y_commitment,
            logup_y_pcs,
            algebraic_check: algebraic_proof,
            wc_pcs_groups,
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

        let num_limbs = pp.config.num_limbs;
        if proof.wc_pcs_groups.is_empty() {
            return Err("Falcon PCS: missing w/c openings".into());
        }
        let mut seen_limbs = vec![false; num_limbs];
        for group in &proof.wc_pcs_groups {
            if group.limb_indices.is_empty() {
                return Err("Falcon PCS: empty w/c opening group".into());
            }
            for &k in &group.limb_indices {
                if k >= num_limbs || seen_limbs[k] {
                    return Err("Falcon PCS: invalid/duplicate limb index in w/c group".into());
                }
                seen_limbs[k] = true;
            }
        }
        if seen_limbs.iter().any(|seen| !seen) {
            return Err("Falcon PCS: missing limb in w/c opening groups".into());
        }

        let s1_root = microlotus_root::<K, MT>(&proof.algebraic_s1_pcs);
        let h_c_root = microlotus_root::<K, MT>(&proof.algebraic_h_c_pcs);
        let (w_root, c_root) = batched_microlotus_wc_roots::<K, MT>(&proof.wc_pcs_groups[0].proof);
        for group in &proof.wc_pcs_groups {
            let (w_k, c_k) = batched_microlotus_wc_roots::<K, MT>(&group.proof);
            if w_k != w_root || c_k != c_root {
                return Err("Falcon PCS: w/c openings disagree on commitment roots".into());
            }
        }

        // Preserve historical absorb order: s1, h_c, W, C (unaggregated roots).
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
        // Points and both Y claims were bound by LogUp*; sample eta and verify
        // the single combined transparent-functional opening.
        let eta = transcript.squeeze_field_elm();
        let combined_y_claim =
            proof.logup_star.y_logup_eval + eta * proof.logup_star.y_inner_product_eval;
        verify_basefold_transparent::<K, MT>(
            transcript,
            &proof.logup_y_pcs,
            &proof.logup_y_commitment,
            combined_y_claim,
            |r| combined_y_transparent_eval(&y_logup_point, &y_ip_point, eta, r),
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

        // Batched [W_flat, C_flat] multi-lower openings (roots already absorbed).
        let encoding_scheme = &pp.encoding_scheme;
        let log_limb_slots = num_limbs.next_power_of_two().ilog2() as usize;
        let wc_log_n = log_limb_slots + pp.mu;
        let wc_roots = [w_root.clone(), c_root.clone()];
        for group in &proof.wc_pcs_groups {
            verify_wc_opening_group::<F, K, MT>(
                transcript,
                group,
                &rho,
                log_limb_slots,
                &w_evals,
                &c_evals,
                &wc_roots,
                encoding_scheme,
                wc_log_n,
                pp.inv_log_rate,
                pp.target_oracle_skip_arity,
                pp.num_fri_queries,
            )?;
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

/// Unaggregated W/C roots from a batched Microlotus proof (index 0 = W, 1 = C).
fn batched_microlotus_wc_roots<K: Field, MT: MerkleTree>(
    proof: &BatchedMicrolotusProof<K, MT>,
) -> (MT::Digest, MT::Digest) {
    let unagg = &proof
        .batched_basefold
        .batched_fri
        .unaggregated_merkle_proofs;
    assert_eq!(unagg.len(), 2, "expected [W, C] unaggregated openings");
    (unagg[0].root().clone(), unagg[1].root().clone())
}

/// Full evaluation point for limb `k`: `bits(k) || rho` (LSB-first limb bits).
fn build_wc_full_point<K: Field>(k: usize, rho: &[K], log_limb_slots: usize) -> Vec<K> {
    let mut point: Vec<K> = (0..log_limb_slots)
        .map(|b| if (k >> b) & 1 == 1 { K::ONE } else { K::ZERO })
        .collect();
    point.extend_from_slice(rho);
    point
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

struct WcLimbGroup<K: Field> {
    limb_indices: Vec<usize>,
    common_upper: Vec<K>,
    lower_points: Vec<Vec<K>>,
    /// `eval_claims[0][j] = W(limb_j)`, `eval_claims[1][j] = C(limb_j)`.
    eval_claims: Vec<Vec<K>>,
}

fn split_ring_switch_point<K: Field>(point: &[K], kappa: usize) -> (&[K], &[K]) {
    point.split_at(kappa)
}

fn group_limb_openings_by_upper_point<F: Field, K: Field + ExtensionField<F>>(
    rho: &[K],
    log_limb_slots: usize,
    num_limbs: usize,
    w_evals: &[K],
    c_evals: &[K],
) -> Vec<WcLimbGroup<K>> {
    let kappa = K::LOG_DEGREE;
    let mut groups: Vec<WcLimbGroup<K>> = Vec::new();
    for k in 0..num_limbs {
        let full = build_wc_full_point(k, rho, log_limb_slots);
        let (lower, upper) = split_ring_switch_point(&full, kappa);
        if let Some(group) = groups.iter_mut().find(|g| g.common_upper == upper) {
            group.limb_indices.push(k);
            group.lower_points.push(lower.to_vec());
            group.eval_claims[0].push(w_evals[k]);
            group.eval_claims[1].push(c_evals[k]);
        } else {
            groups.push(WcLimbGroup {
                limb_indices: vec![k],
                common_upper: upper.to_vec(),
                lower_points: vec![lower.to_vec()],
                eval_claims: vec![vec![w_evals[k]], vec![c_evals[k]]],
            });
        }
    }
    groups
}

fn prove_wc_opening_group<F, K, MT>(
    mut pcs: BatchedMicrolotus<F, K, MT>,
    group: WcLimbGroup<K>,
    encoding_scheme: &RandomFoldableCode<K>,
    transcript: &mut ProofTranscript<K>,
) -> Result<WcOpeningGroupProof<K, MT>, Error>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    pcs.set_multi_lower_claims(LowerPointClaims {
        common_upper_point: group.common_upper,
        lower_points: group.lower_points,
        eval_claims: group.eval_claims,
    });
    let proof = pcs.prove_multi_lower(encoding_scheme, transcript)?;
    Ok(WcOpeningGroupProof {
        limb_indices: group.limb_indices,
        proof,
    })
}

fn verify_wc_opening_group<F, K, MT>(
    transcript: &mut ProofTranscript<K>,
    group: &WcOpeningGroupProof<K, MT>,
    rho: &[K],
    log_limb_slots: usize,
    w_evals: &[K],
    c_evals: &[K],
    wc_roots: &[MT::Digest],
    encoding_scheme: &RandomFoldableCode<K>,
    wc_log_n: usize,
    inv_log_rate: usize,
    target_oracle_skip_arity: usize,
    num_fri_queries: usize,
) -> Result<(), Error>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    let mut lower_points = Vec::with_capacity(group.limb_indices.len());
    let mut w_claims = Vec::with_capacity(group.limb_indices.len());
    let mut c_claims = Vec::with_capacity(group.limb_indices.len());
    let mut common_upper: Option<Vec<K>> = None;

    for &k in &group.limb_indices {
        let full = build_wc_full_point(k, rho, log_limb_slots);
        let (lower, upper) = split_ring_switch_point(&full, K::LOG_DEGREE);
        match &common_upper {
            None => common_upper = Some(upper.to_vec()),
            Some(u) if u.as_slice() == upper => {}
            Some(_) => return Err("Falcon PCS: limb group upper points disagree".into()),
        }
        lower_points.push(lower.to_vec());
        w_claims.push(w_evals[k]);
        c_claims.push(c_evals[k]);
    }

    let claims = LowerPointClaims {
        common_upper_point: common_upper.unwrap(),
        lower_points,
        eval_claims: vec![w_claims, c_claims],
    };
    verify_batched_microlotus_multi_lower::<F, K, MT>(
        transcript,
        &group.proof,
        &claims,
        wc_roots,
        encoding_scheme,
        wc_log_n,
        inv_log_rate,
        target_oracle_skip_arity,
        num_fri_queries,
    );
    Ok(())
}

/// Combined claim and transparent MLE `Q = eq(p0) + eta * eq(p1)`.
fn combine_y_opening_claims<K: Field>(
    y0: K,
    y1: K,
    y_logup_point: &[K],
    y_ip_point: &[K],
    eta: K,
) -> (K, Vec<K>) {
    let combined_claim = y0 + eta * y1;
    let mut q = tensor_expand(y_logup_point);
    let eq_ip = tensor_expand(y_ip_point);
    debug_assert_eq!(q.len(), eq_ip.len());
    for (qi, &ei) in q.iter_mut().zip(eq_ip.iter()) {
        *qi += eta * ei;
    }
    (combined_claim, q)
}

/// Evaluate `Q(r) = eq(y_logup, r) + eta * eq(y_ip, r)` without materializing `Q`.
fn combined_y_transparent_eval<K: Field>(
    y_logup_point: &[K],
    y_ip_point: &[K],
    eta: K,
    r: &[K],
) -> K {
    eq_r_eval(y_logup_point, r) + eta * eq_r_eval(y_ip_point, r)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        falcon::algebraic_check::load_from_test_vectors, field::FalconOddPrimeTower8,
        field::falcon::Fp12289, iopp::merkle_tree::MerkleTreeKeccak,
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
    fn test_rejects_mutated_wc_pcs_opening() {
        let (pp, mut proof) = valid_proof();
        if let Some(msg) = proof.wc_pcs_groups[0]
            .proof
            .batched_basefold
            .eval_sumcheck
            .round_msgs
            .first_mut()
        {
            msg[0] += K::ONE;
            assert_verify_fails(&proof, &pp);
        } else {
            panic!("expected wc_pcs_groups eval sumcheck round messages");
        }
    }

    #[test]
    fn test_wc_unaggregated_roots_bound_to_order() {
        let (pp, proof) = valid_proof();
        let (w_root, c_root) = batched_microlotus_wc_roots::<K, MT>(&proof.wc_pcs_groups[0].proof);
        assert_ne!(
            MT::digest_to_bytes(&w_root),
            MT::digest_to_bytes(&c_root),
            "W and C roots should differ for nontrivial witness"
        );
        for group in &proof.wc_pcs_groups {
            let (w_k, c_k) = batched_microlotus_wc_roots::<K, MT>(&group.proof);
            assert_eq!(MT::digest_to_bytes(&w_k), MT::digest_to_bytes(&w_root));
            assert_eq!(MT::digest_to_bytes(&c_k), MT::digest_to_bytes(&c_root));
        }
        let mut bad = proof.clone();
        for group in &mut bad.wc_pcs_groups {
            group
                .proof
                .batched_basefold
                .batched_fri
                .unaggregated_merkle_proofs
                .swap(0, 1);
        }
        assert_verify_fails(&bad, &pp);
    }

    #[test]
    fn test_wc_limb_groups_partition_limbs() {
        let (pp, s0, s1, _h, t, mut instance) = setup(8);
        let proof = prove_instance(&mut instance, &s0, &s1, &t, &pp);
        let log_limb_slots = pp.config.num_limbs.next_power_of_two().ilog2() as usize;
        let expected_groups = 1usize << log_limb_slots.saturating_sub(K::LOG_DEGREE);
        assert_eq!(proof.wc_pcs_groups.len(), expected_groups);

        let mut seen = vec![false; pp.config.num_limbs];
        for group in &proof.wc_pcs_groups {
            for &k in &group.limb_indices {
                assert!(!seen[k]);
                seen[k] = true;
            }
        }
        assert!(seen.iter().all(|&s| s));
    }

    #[test]
    fn test_rejects_mutated_logup_star_v0() {
        let (pp, mut proof) = valid_proof();
        proof.logup_star.v0_eval += K::ONE;
        assert_verify_fails(&proof, &pp);
    }

    #[test]
    fn test_rejects_mutated_combined_y_pcs() {
        let (pp, mut proof) = valid_proof();
        if let Some(msg) = proof.logup_y_pcs.eval_sumcheck.round_msgs.first_mut() {
            msg[0] += K::ONE;
            assert_verify_fails(&proof, &pp);
        } else {
            panic!("expected logup_y_pcs eval sumcheck round messages");
        }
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
