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

        let (rho, y, t_y, _eq_rho) = norm_reduction::verify(&proof.norm, config, transcript);

        let (pair_points, f_points) =
            lookup_reduction::verify(&proof.lookup, &proof.norm, &rho, &t_y, transcript);

        let (psi_i, psi_sigma) = pair_points.i.split_at(LOG_N);
        let (s2_point, h_c_point) = crt_bridge::verify(
            &statement.t,
            psi_sigma,
            psi_i,
            proof.lookup.logup_s1s2.first.I_eval,
            proof.lookup.logup_s1s2.second.I_eval,
            K::lift(FalconParameters::omega_2n()),
            K::lift(FalconParameters::omega_n()),
            &proof.crt,
            transcript,
        );

        let range_points =
            range::verify::<F, K, MT>(&proof.range, &rho, &y, proof.norm.vc, transcript);

        let mut carry_norm_point = rho.clone();
        carry_norm_point.extend_from_slice(&y);
        let targets = OpeningTargets {
            s2_point: &s2_point,
            v_s2: proof.crt.v_s2,
            h_c_point: &h_c_point,
            v_h: proof.crt.v_h,
            carry_norm_point,
            vc: proof.norm.vc,
            range_i: &range_points.i,
            range_i_eval: proof.range.logup.terminals.I_eval,
            f_i: &f_points.i,
            f_i_eval: proof.lookup.logup_f.terminals.I_eval,
            y12_logup: &pair_points.y_logup,
            y12_ip: &pair_points.y_ip,
            y1_logup: proof.lookup.logup_s1s2.first.Y_logup_eval,
            y1_ip: proof.lookup.logup_s1s2.first.Y_inner_product_eval,
            y2_logup: proof.lookup.logup_s1s2.second.Y_logup_eval,
            y2_ip: proof.lookup.logup_s1s2.second.Y_inner_product_eval,
            yf_logup_pt: &f_points.y_logup,
            yf_ip_pt: &f_points.y_ip,
            yf_logup: proof.lookup.logup_f.terminals.Y_logup_eval,
            yf_ip: proof.lookup.logup_f.terminals.Y_inner_product_eval,
            yc_logup_pt: &range_points.y_logup,
            yc_ip_pt: &range_points.y_ip,
            yc_logup: proof.range.logup.terminals.Y_logup_eval,
            yc_ip: proof.range.logup.terminals.Y_inner_product_eval,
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
