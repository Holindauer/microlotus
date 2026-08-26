pub(crate) mod crt_bridge;
pub(crate) mod lookup_reduction;
pub(crate) mod norm_reduction;
pub(crate) mod opening;
pub(crate) mod range;

use crate::{
    core::{transcript::ProofTranscript, utils::Error},
    falcon::{
        algebra::certificate::extend_witness,
        params::{FALCON_RING_DEGREE, FalconParameters, LOG_N, LOOKUP_TABLE_LOG},
        proof::{FalconIndex, FalconProof, FalconStatement},
        prover::opening::OpeningTargets,
        ring_ops::ntt::NttPlan,
    },
    field::{
        extension_field::ExtensionField,
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    iopp::{merkle_tree::MerkleTree, random_foldable_codes::RandomFoldableCode},
    pcs::{microlotus::Microlotus, pcs::PCSProver, ring_switching::pack_mle},
    profile,
};
use rand::{SeedableRng, rngs::StdRng};

/// Prover-only CRT preprocessing: the base-field table and its PCS handle.
pub struct ProverWorkspace<F, K, MT>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    pub h_crt: Vec<F>,
    pub h_crt_pcs: Microlotus<F, K, MT>,
}

/// Falcon multisignature prover.
///
/// Paper `s1` is virtual (`s1 = t − h·s2`) and is stored only as an ephemeral
/// buffer. Paper `s2` is the committed half. `A1, A2, Af, C(s2)` are never
/// stored as prover oracles.
#[allow(non_snake_case)]
pub struct FalconProver<F: Field> {
    t: Vec<F>,
    s1: Vec<F>,
    s2: Vec<F>,
    f: Vec<F>,
    c: Vec<F>,
}

#[allow(non_snake_case)]
impl<F: Field + OddPrimeTowerSubfield> FalconProver<F> {
    pub fn preprocess<K, MT>(
        h: &[F],
        config: &FalconParameters,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(FalconIndex<K, MT>, ProverWorkspace<F, K, MT>), Error>
    where
        K: Field + ExtensionField<F> + OddPrimeTowerExtension<F>,
        MT: MerkleTree,
    {
        profile!("FalconProver::preprocess");

        debug_assert_eq!(h.len(), config.witness_len());

        let mut rng = StdRng::seed_from_u64(42);
        let packed_h_log_n = config.s2_log_n().saturating_sub(K::LOG_DEGREE);
        let max_encode_log_n = packed_h_log_n.max(LOOKUP_TABLE_LOG);
        let encoding_scheme =
            RandomFoldableCode::new(max_encode_log_n, config.pcs.inv_log_rate, &mut rng);

        let unpacked_h_log_n = config.s2_log_n();
        let plan = NttPlan::new(
            FALCON_RING_DEGREE,
            FalconParameters::omega_2n(),
            FalconParameters::omega_n(),
        );
        let h_crt = plan.forward_crt_rows(h);

        let mut h_crt_pcs = Microlotus::<F, K, MT>::new(
            unpacked_h_log_n,
            config.pcs.inv_log_rate,
            config.pcs.num_fri_queries,
            config.pcs.oracle_skip_arity,
        );
        h_crt_pcs.commit(&pack_mle(&h_crt), &encoding_scheme, transcript)?;
        let h_crt_commit = h_crt_pcs.initial_commitment();

        Ok((
            FalconIndex {
                encoding_scheme,
                h_crt_commit,
            },
            ProverWorkspace { h_crt, h_crt_pcs },
        ))
    }

    pub fn gen_witness(t: Vec<F>, h: &[F], s2: Vec<F>, config: &FalconParameters) -> Self {
        profile!("FalconProver::gen_witness");
        let cert = extend_witness(&t, h, &s2, config);
        Self {
            t,
            s1: cert.s1,
            s2,
            f: cert.f,
            c: cert.c,
        }
    }

    pub fn statement(&self) -> FalconStatement<F> {
        FalconStatement::new(self.t.clone())
    }

    pub fn prove<K, MT>(
        &self,
        config: &FalconParameters,
        index: &FalconIndex<K, MT>,
        workspace: &mut ProverWorkspace<F, K, MT>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<FalconProof<K, MT>, Error>
    where
        K: Field + ExtensionField<F> + OddPrimeTowerExtension<F>,
        MT: MerkleTree,
    {
        profile!("FalconProver::prove");

        let mut commit_pcs =
            |unpacked: &[F], log_n: usize| -> Result<Microlotus<F, K, MT>, Error> {
                let mut pcs = Microlotus::<F, K, MT>::new(
                    log_n,
                    config.pcs.inv_log_rate,
                    config.pcs.num_fri_queries,
                    config.pcs.oracle_skip_arity,
                );
                pcs.commit(&pack_mle(unpacked), &index.encoding_scheme, transcript)?;
                Ok(pcs)
            };

        let (mut s2_pcs, mut c_pcs, mut f_pcs) = {
            profile!("FalconProver::commit");
            (
                commit_pcs(&self.s2, config.s2_log_n())?,
                commit_pcs(&self.c, config.carry_log_n())?,
                commit_pcs(&self.f, config.f_log_n())?,
            )
        };
        let s2_commit = s2_pcs.initial_commitment();
        let f_commit = f_pcs.initial_commitment();
        let c_commit = c_pcs.initial_commitment();
        transcript.absorb_base_field_vec(&self.t);

        let norm_out =
            norm_reduction::prove(&self.s1, &self.s2, &self.f, &self.c, config, transcript);

        let (lookup, pair_points, f_points, (y1, y2, yf)) = lookup_reduction::prove::<F, K, MT>(
            &self.s1,
            &self.s2,
            &self.f,
            &norm_out.claims,
            &norm_out.rho,
            &norm_out.t_y,
            &norm_out.eq_rho,
            config,
            &index.encoding_scheme,
            transcript,
        )?;

        let (psi_i, psi_sigma) = pair_points.i.split_at(LOG_N);
        let (crt, s2_point, h_c_point) = crt_bridge::prove(
            &self.t,
            &self.s2,
            &workspace.h_crt,
            psi_sigma,
            psi_i,
            lookup.logup_s1s2.first.I_eval,
            lookup.logup_s1s2.second.I_eval,
            transcript,
        );

        let (range, range_points, yc) = range::prove::<F, K, MT>(
            &self.c,
            &norm_out.rho,
            &norm_out.y,
            norm_out.claims.vc,
            &norm_out.eq_rho,
            config,
            &index.encoding_scheme,
            transcript,
        )?;

        let mut carry_norm_point = norm_out.rho.clone();
        carry_norm_point.extend_from_slice(&norm_out.y);
        let targets = OpeningTargets {
            s2_point: &s2_point,
            v_s2: crt.v_s2,
            h_c_point: &h_c_point,
            v_h: crt.v_h,
            carry_norm_point,
            vc: norm_out.claims.vc,
            range_i: &range_points.i,
            range_i_eval: range.logup.terminals.I_eval,
            f_i: &f_points.i,
            f_i_eval: lookup.logup_f.terminals.I_eval,
            y12_logup: &pair_points.y_logup,
            y12_ip: &pair_points.y_ip,
            y1_logup: lookup.logup_s1s2.first.Y_logup_eval,
            y1_ip: lookup.logup_s1s2.first.Y_inner_product_eval,
            y2_logup: lookup.logup_s1s2.second.Y_logup_eval,
            y2_ip: lookup.logup_s1s2.second.Y_inner_product_eval,
            yf_logup_pt: &f_points.y_logup,
            yf_ip_pt: &f_points.y_ip,
            yf_logup: lookup.logup_f.terminals.Y_logup_eval,
            yf_ip: lookup.logup_f.terminals.Y_inner_product_eval,
            yc_logup_pt: &range_points.y_logup,
            yc_ip_pt: &range_points.y_ip,
            yc_logup: range.logup.terminals.Y_logup_eval,
            yc_ip: range.logup.terminals.Y_inner_product_eval,
        };

        let openings = opening::prove(
            &targets,
            s2_pcs,
            c_pcs,
            f_pcs,
            workspace.h_crt_pcs.clone(),
            y1,
            y2,
            yf,
            yc,
            &index.encoding_scheme,
            config,
            transcript,
        )?;

        Ok(FalconProof {
            s2_commit,
            c_commit,
            f_commit,
            norm: norm_out.claims,
            lookup,
            crt,
            range,
            openings,
        })
    }

    #[cfg(test)]
    pub(crate) fn s2_mut(&mut self) -> &mut [F] {
        &mut self.s2
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{transcript::ProofTranscript, utils::Error},
        falcon::{
            params::FalconParameters,
            proof::{FalconIndex, FalconProof, FalconStatement},
            test_vectors::load_from_test_vectors,
        },
        field::{FalconOddPrimeTower8, falcon::Fp12289, field::Field},
        iopp::merkle_tree::{MerkleTree, MerkleTreeKeccak},
    };

    type F = Fp12289;
    type K = FalconOddPrimeTower8;
    type MT = MerkleTreeKeccak;

    fn prove_valid(
        num_signatures: usize,
    ) -> Result<
        (
            FalconStatement<F>,
            FalconProof<K, MT>,
            FalconIndex<K, MT>,
            FalconParameters,
        ),
        Error,
    > {
        let test_vectors = load_from_test_vectors(num_signatures);
        let s2 = test_vectors.s1;
        let h = test_vectors.h;
        let t = test_vectors.t;
        let config = FalconParameters::new(num_signatures);
        let mut transcript = ProofTranscript::new();
        let (index, mut workspace) = FalconProver::<F>::preprocess(&h, &config, &mut transcript)?;
        let prover = FalconProver::<F>::gen_witness(t, &h, s2, &config);
        let statement = prover.statement();
        let proof = prover.prove(&config, &index, &mut workspace, &mut transcript)?;
        Ok((statement, proof, index, config))
    }

    fn verify_proof(
        statement: &FalconStatement<F>,
        proof: &FalconProof<K, MT>,
        index: &FalconIndex<K, MT>,
        config: &FalconParameters,
    ) {
        let mut transcript = ProofTranscript::new();
        FalconProof::<K, MT>::verify(statement, proof, index, config, &mut transcript);
    }

    fn expect_reject(
        statement: &FalconStatement<F>,
        proof: &FalconProof<K, MT>,
        index: &FalconIndex<K, MT>,
        config: &FalconParameters,
    ) {
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                verify_proof(statement, proof, index, config);
            }))
            .is_err()
        );
    }

    fn run(num_signatures: usize, valid: bool) -> Result<(), Error> {
        let test_vectors = load_from_test_vectors(num_signatures);
        let s2 = test_vectors.s1;
        let h = test_vectors.h;
        let t = test_vectors.t;
        let config = FalconParameters::new(num_signatures);
        let mut transcript = ProofTranscript::new();
        let (index, mut workspace) = FalconProver::<F>::preprocess(&h, &config, &mut transcript)?;
        let mut prover = FalconProver::<F>::gen_witness(t, &h, s2, &config);
        let statement = prover.statement();
        if !valid {
            prover.s2_mut()[0] += F::ONE;
        }
        let proof = prover.prove(&config, &index, &mut workspace, &mut transcript)?;
        verify_proof(&statement, &proof, &index, &config);
        Ok(())
    }

    #[test]
    fn run_valid() {
        run(8, true).unwrap();
    }

    /// Same protocol as `run_valid`. Present only under `--features parallel` so
    /// Rayon kernels run during prove; verify and Fiat-Shamir stay serial.
    #[cfg(feature = "parallel")]
    #[test]
    fn run_valid_with_parallel_feature() {
        run(8, true).unwrap();
    }

    #[test]
    #[should_panic]
    fn run_invalid() {
        let _ = run(8, false);
    }

    #[test]
    fn test_complete_pipeline_n8_and_mutated_openings() {
        let (statement, proof, index, config) = prove_valid(8).unwrap();
        verify_proof(&statement, &proof, &index, &config);

        let mut p = proof.clone();
        p.crt.v_s2 += K::ONE;
        expect_reject(&statement, &p, &index, &config);

        let mut p = proof.clone();
        p.crt.v_h += K::ONE;
        expect_reject(&statement, &p, &index, &config);

        let mut p = proof.clone();
        p.crt.v_crt += K::ONE;
        expect_reject(&statement, &p, &index, &config);

        let mut p = proof.clone();
        p.norm.vc += K::ONE;
        expect_reject(&statement, &p, &index, &config);

        let mut p = proof.clone();
        p.lookup.logup_s1s2.first.Y_logup_eval += K::ONE;
        expect_reject(&statement, &p, &index, &config);

        let mut p = proof.clone();
        p.lookup.logup_s1s2.second.Y_inner_product_eval += K::ONE;
        expect_reject(&statement, &p, &index, &config);

        let mut p = proof.clone();
        p.lookup.logup_s1s2.first.I_eval += K::ONE;
        expect_reject(&statement, &p, &index, &config);

        let mut p = proof.clone();
        std::mem::swap(
            &mut p.lookup.logup_s1s2.first.I_eval,
            &mut p.lookup.logup_s1s2.second.I_eval,
        );
        expect_reject(&statement, &p, &index, &config);

        let mut p = proof.clone();
        p.lookup.logup_s1s2.batched_gkr.local_layers[0].round_msgs[0][0] += K::ONE;
        expect_reject(&statement, &p, &index, &config);

        let mut p = proof.clone();
        p.lookup.logup_f.terminals.I_eval += K::ONE;
        expect_reject(&statement, &p, &index, &config);

        let mut p = proof.clone();
        p.lookup.y1_commit = MT::hash_single(b"corrupt y1");
        expect_reject(&statement, &p, &index, &config);

        let mut p = proof.clone();
        p.lookup.y2_commit = MT::hash_single(b"corrupt y2");
        expect_reject(&statement, &p, &index, &config);

        let mut p = proof.clone();
        std::mem::swap(&mut p.lookup.y1_commit, &mut p.lookup.y2_commit);
        expect_reject(&statement, &p, &index, &config);

        let mut bad_t = statement.t.clone();
        bad_t[0] += F::ONE;
        expect_reject(&FalconStatement::new(bad_t), &proof, &index, &config);
    }

    #[test]
    fn run_valid_n16() {
        run(16, true).unwrap();
    }
}
