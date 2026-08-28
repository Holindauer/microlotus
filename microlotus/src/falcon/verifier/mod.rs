pub(crate) mod crt_bridge;
pub(crate) mod lookup_reduction;
pub(crate) mod norm_reduction;
pub(crate) mod opening;
pub(crate) mod range;

use crate::{
    core::transcript::ProofTranscript,
    falcon::{
        params::{FALCON_RING_DEGREE, FalconParameters, LOG_N},
        proof::{FalconIndex, FalconProof, FalconStatement},
        prover::opening::OpeningTargets,
    },
    field::{
        extension_field::ExtensionField,
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    iopp::merkle_tree::MerkleTree,
    profile,
};

#[allow(non_snake_case)]
impl<K, MT> FalconProof<K, MT>
where
    K: Field,
    MT: MerkleTree,
{
    /// Verifies a proof of Falcon signature aggregation against a public statement `t`.
    pub fn verify<F>(
        statement: &FalconStatement<F>,
        proof: &Self,
        index: &FalconIndex<K, MT>,
        config: &FalconParameters,
        transcript: &mut ProofTranscript<K>,
    ) where
        F: Field + OddPrimeTowerSubfield,
        K: Field + ExtensionField<F> + OddPrimeTowerExtension<F>,
    {
        profile!("FalconProof::verify");

        assert_eq!(statement.t.len(), FALCON_RING_DEGREE);

        for commit in [
            &index.h_crt_commit,
            &proof.s2_commit,
            &proof.c_commit,
            &proof.f_commit,
        ] {
            transcript.absorb_bytes(MT::digest_to_bytes(commit).as_slice());
        }

        transcript.absorb_base_field_vec(&statement.t);

        let (rho, y, t_y) = norm_reduction::verify(&proof.norm, config, transcript);

        let lookup_points =
            lookup_reduction::verify(&proof.lookup, &proof.norm, &rho, &t_y, transcript);

        let (psi_i, psi_sigma) = lookup_points.pair_i.split_at(LOG_N);
        let (s2_point, h_c_point) = crt_bridge::verify(
            &statement.t,
            psi_sigma,
            psi_i,
            proof.lookup.gkr_s1s2.first.I_eval,
            proof.lookup.gkr_s1s2.second.I_eval,
            K::lift(FalconParameters::omega_2n()),
            K::lift(FalconParameters::omega_n()),
            &proof.crt,
            transcript,
        );

        let range_points =
            range::verify::<F, K, MT>(&proof.range, &rho, &y, proof.norm.vc, transcript);

        let targets = OpeningTargets {
            s2_point: &s2_point,
            v_s2: proof.crt.v_s2,
            h_c_point: &h_c_point,
            v_h: proof.crt.v_h,
            range_i: &range_points.i,
            range_i_eval: proof.range.logup.gkr.terminals.I_eval,
            f_i: &lookup_points.f_i,
            f_i_eval: proof.lookup.gkr_f.terminals.I_eval,
            y12_logup: &lookup_points.pair_y_logup,
            y12_ip: &lookup_points.y_ip,
            y1_logup: proof.lookup.gkr_s1s2.first.Y_logup_eval,
            y1_ip: proof.lookup.y1_ip,
            y2_logup: proof.lookup.gkr_s1s2.second.Y_logup_eval,
            y2_ip: proof.lookup.y2_ip,
            yf_logup_pt: &lookup_points.f_y_logup,
            yf_ip_pt: &lookup_points.y_ip,
            yf_logup: proof.lookup.gkr_f.terminals.Y_logup_eval,
            yf_ip: proof.lookup.yf_ip,
            yc_logup_pt: &range_points.y_logup,
            yc_ip_pt: &range_points.y_ip,
            yc_logup: proof.range.logup.gkr.terminals.Y_logup_eval,
            yc_ip: proof.range.logup.Y_inner_product_eval,
        };

        opening::verify::<F, K, MT>(
            &targets,
            &proof.openings,
            &proof.s2_commit,
            &proof.c_commit,
            &proof.f_commit,
            &index.h_crt_commit,
            &proof.lookup.y1_commit,
            &proof.lookup.y2_commit,
            &proof.lookup.yf_commit,
            &proof.range.yc_commit,
            &index.encoding_scheme,
            config,
            transcript,
        );
    }
}
