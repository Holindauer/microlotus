use crate::{
    core::transcript::ProofTranscript,
    falcon::{
        algebra::norm::{NormChallenges, compressed_table},
        params::{FalconParameters, LOG_L},
        proof::NormReductionClaims,
    },
    field::{
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    profile,
};

/// Returns `(ρ, y, T_y)` for lookup / range.
pub fn verify<F, K>(
    proof: &NormReductionClaims<K>,
    config: &FalconParameters,
    transcript: &mut ProofTranscript<K>,
) -> (Vec<K>, [K; LOG_L], Vec<K>)
where
    F: OddPrimeTowerSubfield,
    K: Field + OddPrimeTowerExtension<F>,
{
    profile!("norm_reduction::verify");

    let challenges = NormChallenges::derive::<F>(transcript, config.mu());

    transcript.absorb_field_elm(proof.v1);
    transcript.absorb_field_elm(proof.v2);
    transcript.absorb_field_elm(proof.vf);
    transcript.absorb_field_elm(proof.vc);

    challenges.check_eq23::<F>(proof);

    let t_y = compressed_table::<F, K>(challenges.eta, challenges.lambda);

    (challenges.rho, challenges.y, t_y)
}
