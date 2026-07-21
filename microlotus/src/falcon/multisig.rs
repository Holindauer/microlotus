use crate::{
    core::{
        transcript::{ProverTranscript, VerifierTranscript},
        utils::{inner_product, tensor_expand},
    },
    falcon::{
        algebraic_check::FalconAlgebraicCheck,
        constants::{FALCON_OMEGA_2N, FALCON_OMEGA_N},
        crt::{crt_matrix, forward_crt, inverse_crt_matrix},
    },
    field::{extension_field::ExtensionField, field::Field},
    iopp::merkle_tree::MerkleTree,
    pcs::ring_switching::lift_unpacked_mle_coeffs,
};
use rand::{SeedableRng, rngs::StdRng};
use std::marker::PhantomData;

pub struct PreProcessed<F, K> {
    pub ring_degree: usize,
    pub omega_2n: F,
    pub omega_n: F,
    pub c: Vec<K>,
    pub c_inv: Vec<K>,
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
    F: Field,
    K: Field + ExtensionField<F>,
    MT: MerkleTree,
{
    pub fn preprocess(ring_degree: usize) -> PreProcessed<F, K> {

        // primtive n and 2n roots of unity 
        let omega_2n = F::from_bytes(&FALCON_OMEGA_2N.to_bytes());
        let omega_n = F::from_bytes(&FALCON_OMEGA_N.to_bytes());

        // CRT matrix (and inverse)
        let c = lift_unpacked_mle_coeffs::<F, K>(&crt_matrix(ring_degree, omega_2n));
        let c_inv = lift_unpacked_mle_coeffs::<F, K>(&inverse_crt_matrix(ring_degree, omega_2n));

        PreProcessed {
            ring_degree,
            omega_2n,
            omega_n,
            c,
            c_inv,
        }
    }

    pub fn commit() {}

    /// (s0, s1) are falcon signature collections
    /// h are public keys
    /// t is the target msg hash
    pub fn prove(
        num_signatures: usize,
        s0: &[F],
        s1: &[F],
        h: &[F],
        t: &[F],
        pp: &PreProcessed<F, K>,

    ) -> VerifierTranscript<K> {
        let ring_degree = pp.ring_degree;
        let (mu, nu) = (num_signatures.ilog2() as usize, ring_degree.ilog2() as usize);

        // lift s0 and s1 to K
        let s0_lift = lift_unpacked_mle_coeffs::<F, K>(s0);
        let s1_lift = lift_unpacked_mle_coeffs::<F, K>(s1);

        // h, s1 in the CRT domain, lifted to K
        let h_c_lift = lift_unpacked_mle_coeffs::<F, K>(
            &h.chunks(ring_degree)
                .flat_map(|row| {
                    forward_crt(row, pp.omega_2n, pp.omega_n)
                })
                .collect::<Vec<_>>(),
        );
        let s1_c_lift = lift_unpacked_mle_coeffs::<F, K>(
            &s1.chunks(ring_degree)
                .flat_map(|row| {
                    forward_crt(row, pp.omega_2n, pp.omega_n)
                })
                .collect::<Vec<_>>(),
        );

        // TODO temporary scaffolding while we build up the protocol
        let mut rng = StdRng::seed_from_u64(0);
        // TODO these should come from the transcript (within the l2 norm check)
        let rho_0 = (0..mu).map(|_| K::random(&mut rng)).collect::<Vec<_>>();
        let rho_1 = (0..nu).map(|_| K::random(&mut rng)).collect::<Vec<_>>();
        let (v0, v1) = {
            let mut rho_1_rho_0 = rho_1.clone();
            rho_1_rho_0.extend_from_slice(&rho_0);
            let eq = tensor_expand(&rho_1_rho_0);
            (inner_product(&eq, &s0_lift), inner_product(&eq, &s1_lift))
        };

        // begin proof transcript
        let mut transcript = ProverTranscript::new();

        // TODO this needs to be adjsuted
        // write rho0, rho1 to transcript
        transcript.write_field_vec(&rho_0);
        transcript.write_field_vec(&rho_1);
        // write v0, v1 to transcript
        transcript.write_field_elm(v0);
        transcript.write_field_elm(v1);

        // prove algebraic check s0 + s1 * h = t
        let algebraic_check_claims = FalconAlgebraicCheck::prove(
            t,
            &rho_0,
            &rho_1,
            v0,
            v1,
            &h_c_lift,
            &s1_c_lift,
            &pp.c,
            &pp.c_inv,
            &s1_lift,
            &mut transcript,
        )
        .unwrap();

        // TODO prove evaluations claims from algebraic check

        transcript.to_verifier()
    }

    pub fn verify(
        t: &[F],
        transcript: &mut VerifierTranscript<K>,
        pp: &PreProcessed<F, K>,
    ) {
        let rho_0 = transcript.read_field_vec();
        let rho_1 = transcript.read_field_vec();
        let v0 = transcript.read_field_elm();
        let v1 = transcript.read_field_elm();

        let algebraic_check_claims = FalconAlgebraicCheck::verify(
            t,
            &rho_0,
            &rho_1,
            v0,
            v1,
            &pp.c,
            &pp.c_inv,
            transcript,
        )
        .unwrap();
    }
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

        let pp = FalconMultiSignature::<F, K, MT>::preprocess(ring_degree);

        let mut transcript = FalconMultiSignature::<F, K, MT>::prove(
            num_signatures,
            &s0,
            &s1,
            &h,
            &t,
            &pp,
        );

        FalconMultiSignature::<F, K, MT>::verify(&t, &mut transcript, &pp);
    }
}
