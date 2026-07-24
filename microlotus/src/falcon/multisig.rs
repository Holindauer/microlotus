use crate::{
    core::{transcript::ProofTranscript, utils::Error},
    falcon::{
        algebraic_check::FalconAlgebraicCheckProof,
        constants::{BETA_SQUARED, FALCON_OMEGA_2N, FALCON_OMEGA_N, FALCON_Q, RADIX},
        gkr::{FalconGkrLayerProof, FalconGkrParams, FalconGkrProof, FalconGkrWitness},
        logup::{FalconLogUpProof, build_logup_reads},
        lookup_table::build_decomp_squared_norm_lookup_tables,
        ring_ops::crt::{crt_matrix, forward_crt, inverse_crt_matrix},
    },
    field::{
        extension_field::ExtensionField,
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    iopp::merkle_tree::MerkleTree,
    pcs::ring_switching::lift_unpacked_mle_coeffs,
    profile,
};
use std::marker::PhantomData;

/// Preprocessed public data
pub struct PreProcessed<F, K> {
    pub ring_degree: usize,
    pub num_signatures: usize,
    pub nu: usize,
    pub mu: usize,
    pub omega_2n: F,
    pub omega_n: F,
    pub c: Vec<K>,
    pub c_inv: Vec<K>,
    pub t0: Vec<F>,
    pub t1: Vec<F>,
    pub t2: Vec<F>,
    pub gkr_params: FalconGkrParams,
}

/// Witness material derived from the signature instance and preprocessor data
pub struct FalconMultiSignatureWitness<F: Field, K: Field> {
    s1_lift: Vec<K>,
    h_c_lift: Vec<K>,
    s1_c_lift: Vec<K>,
    a0: Vec<F>,
    a1: Vec<F>,
    a2: Vec<F>,
    m: Vec<F>,
    gkr_witness: FalconGkrWitness<F>,
}

#[derive(Clone, Debug)]
pub struct FalconMultiSignatureProof<K: Field> {
    pub logup: FalconLogUpProof<K>,
    pub gkr: FalconGkrProof<K>,
    pub algebraic_check: FalconAlgebraicCheckProof<K>,
}

impl<K: Field> FalconMultiSignatureProof<K> {
    pub fn proof_size_bytes(&self) -> usize {
        let mut count = 0usize;
        for round_msg in &self.logup.round_msgs {
            count += round_msg.len();
        }
        count += 9; // logup terminal claims
        count += 1; // gkr output claim
        for layer in &self.gkr.layer_proofs {
            match layer {
                FalconGkrLayerProof::Add(layer_proof) => {
                    for round_msg in &layer_proof.round_msgs {
                        count += round_msg.len();
                    }
                    count += 1;
                }
                FalconGkrLayerProof::Carry(layer_proof) => {
                    for round_msg in &layer_proof.round_msgs {
                        count += round_msg.len();
                    }
                    count += 2;
                }
            }
        }
        for round_msg in &self.algebraic_check.round_msgs {
            count += round_msg.len();
        }
        count += 2; // algebraic terminal claims
        count * K::N_BYTES
    }
}

pub struct FalconMultiSignature<F, K, MT>
where
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    _phantom: PhantomData<(F, K, MT)>,
}

impl<F, K, MT> FalconMultiSignature<F, K, MT>
where
    F: Field + OddPrimeTowerSubfield,
    K: Field + ExtensionField<F> + OddPrimeTowerExtension<F>,
    MT: MerkleTree,
{
    pub fn preprocess(ring_degree: usize, num_signatures: usize) -> PreProcessed<F, K> {
        profile!("FalconMultiSignature::preprocess");

        // primitive n and 2n roots of unity
        let omega_2n = F::from_bytes(&FALCON_OMEGA_2N.to_bytes());
        let omega_n = F::from_bytes(&FALCON_OMEGA_N.to_bytes());

        // CRT matrix (and inverse)
        let c = lift_unpacked_mle_coeffs::<F, K>(&crt_matrix(ring_degree, omega_2n));
        let c_inv = lift_unpacked_mle_coeffs::<F, K>(&inverse_crt_matrix(ring_degree, omega_2n));

        // squared-norm limb lookup tables (base field)
        let (t0, t1, t2) = build_decomp_squared_norm_lookup_tables::<F>();

        let gkr_params = FalconGkrParams::new(
            FALCON_Q as usize,
            RADIX,
            BETA_SQUARED,
            ring_degree,
            num_signatures,
        );

        PreProcessed {
            ring_degree,
            num_signatures,
            nu: ring_degree.ilog2() as usize,
            mu: num_signatures.ilog2() as usize,
            omega_2n,
            omega_n,
            c,
            c_inv,
            t0,
            t1,
            t2,
            gkr_params,
        }
    }

    pub fn commit() {}

    pub fn generate_witness(
        s0: &[F],
        s1: &[F],
        h: &[F],
        pp: &PreProcessed<F, K>,
    ) -> FalconMultiSignatureWitness<F, K> {
        profile!("FalconMultiSignature::generate_witness");

        // lift s1 to the extension field
        let s1_lift = lift_unpacked_mle_coeffs::<F, K>(s1);

        // h, s1 in the CRT domain, lifted to K
        let h_c_lift = lift_unpacked_mle_coeffs::<F, K>(
            &h.chunks(pp.ring_degree)
                .flat_map(|row| forward_crt(row, pp.omega_2n, pp.omega_n))
                .collect::<Vec<_>>(),
        );
        let s1_c_lift = lift_unpacked_mle_coeffs::<F, K>(
            &s1.chunks(pp.ring_degree)
                .flat_map(|row| forward_crt(row, pp.omega_2n, pp.omega_n))
                .collect::<Vec<_>>(),
        );

        // compute 3-limb radix-B digit decomposition of s = s0 ‖ s1
        let (a0, a1, a2, m) =
            build_logup_reads(s0, s1, pp.ring_degree, &pp.t0, &pp.t1, &pp.t2).unwrap();

        // compute GKR witness
        let gkr_witness = FalconGkrWitness::generate_witness(&pp.gkr_params, &a0, &a1, &a2);

        FalconMultiSignatureWitness {
            s1_lift,
            h_c_lift,
            s1_c_lift,
            a0,
            a1,
            a2,
            m,
            gkr_witness,
        }
    }

    /// (s0, s1) are falcon signature collections, h are public keys, t is the target msg hash
    pub fn prove(
        s0: &[F],
        s1: &[F],
        t: &[F],
        witness: &FalconMultiSignatureWitness<F, K>,
        pp: &PreProcessed<F, K>,
    ) -> FalconMultiSignatureProof<K> {
        profile!("FalconMultiSignature::prove");

        let w = witness;

        // begin proof transcript
        let mut transcript = ProofTranscript::new();

        // prove logup sumcheck
        let (logup_proof, logup_claims) = FalconLogUpProof::prove(
            s0,
            s1,
            pp.ring_degree,
            &w.a0,
            &w.a1,
            &w.a2,
            &w.m,
            &pp.t0,
            &pp.t1,
            &pp.t2,
            &mut transcript,
        )
        .unwrap();

        // TODO this is currently unsound, we probably need to rerandomize the GKR witness evals 
        // and batch into the base layer sumcheck to provide the link between GKR and LogUp

        let gkr_proof =
            FalconGkrProof::prove(&pp.gkr_params, &w.gkr_witness, &mut transcript).unwrap();

        // retrieve the rho0, rho1 fiat shamir challenge points from the logup claims
        // as well as the v0, v1 evaluations claims for s0, s1
        let (rho_1, rho_0) = logup_claims.s_point.split_at(pp.nu);
        let (v0, v1) = (logup_claims.v0_eval, logup_claims.v1_eval);

        // prove algebraic check s0 + s1 * h = t
        let (algebraic_proof, _algebraic_claims) = FalconAlgebraicCheckProof::prove(
            t,
            rho_0,
            rho_1,
            v0,
            v1,
            &w.h_c_lift,
            &w.s1_c_lift,
            &pp.c,
            &pp.c_inv,
            &w.s1_lift,
            &mut transcript,
        )
        .unwrap();

        // TODO prove evaluations claims

        FalconMultiSignatureProof {
            logup: logup_proof,
            gkr: gkr_proof,
            algebraic_check: algebraic_proof,
        }
    }

    pub fn verify(
        t: &[F],
        proof: &FalconMultiSignatureProof<K>,
        pp: &PreProcessed<F, K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(), Error> {
        profile!("FalconMultiSignature::verify");

        let log_witness = (2 * pp.num_signatures * pp.ring_degree).ilog2() as usize;

        // verify the logup sumcheck
        let logup_claims =
            FalconLogUpProof::verify(log_witness, pp.ring_degree, &proof.logup, transcript)?;

        // verify the GKR proof
        FalconGkrProof::verify::<F>(&pp.gkr_params, &proof.gkr, transcript)?;

        // retrieve the rho0, rho1 fiat shamir challenge points from the logup claims
        // as well as the v0, v1 evaluations claims for s0, s1
        let (rho_1, rho_0) = logup_claims.s_point.split_at(pp.nu);
        let (v0, v1) = (logup_claims.v0_eval, logup_claims.v1_eval);
        FalconAlgebraicCheckProof::verify(
            t,
            rho_0,
            rho_1,
            v0,
            v1,
            &pp.c,
            &pp.c_inv,
            &proof.algebraic_check,
            transcript,
        )?;

        // TODO verify evaluation claims
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::transcript::ProofTranscript,
        falcon::algebraic_check::load_from_test_vectors,
        field::FalconOddPrimeTower8,
        field::falcon::Fp12289,
        iopp::merkle_tree::MerkleTreeKeccak,
    };

    type F = Fp12289;
    type K = FalconOddPrimeTower8;
    type MT = MerkleTreeKeccak;

    #[test]
    fn test_multisig() {
        // load falcon signature test vectors
        let test_vectors = load_from_test_vectors(16);

        // extract data from test vectors
        let ring_degree = test_vectors.ring_degree;
        let num_signatures = test_vectors.num_signers;
        let s0 = test_vectors.s0.into_iter().flatten().collect::<Vec<_>>();
        let s1 = test_vectors.s1.into_iter().flatten().collect::<Vec<_>>();
        let h = test_vectors.h.into_iter().flatten().collect::<Vec<_>>();
        let t = test_vectors.t;

        let pp = FalconMultiSignature::<F, K, MT>::preprocess(ring_degree, num_signatures);
        let witness = FalconMultiSignature::<F, K, MT>::generate_witness(&s0, &s1, &h, &pp);

        let proof = FalconMultiSignature::<F, K, MT>::prove(&s0, &s1, &t, &witness, &pp);

        let mut transcript = ProofTranscript::new();
        FalconMultiSignature::<F, K, MT>::verify(&t, &proof, &pp, &mut transcript).unwrap();
    }
}
