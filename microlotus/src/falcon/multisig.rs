use crate::{
    core::transcript::{ProverTranscript, VerifierTranscript},
    falcon::{
        algebraic_check::FalconAlgebraicCheck,
        constants::{FALCON_OMEGA_2N, FALCON_OMEGA_N},
        crt::{crt_matrix, forward_crt, inverse_crt_matrix},
        logup::{FalconLogUp, build_logup_reads},
        lookup_table::build_decomp_squared_norm_lookup_tables,
    },
    field::{
        extension_field::ExtensionField,
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    iopp::merkle_tree::MerkleTree,
    pcs::ring_switching::lift_unpacked_mle_coeffs,
};
use std::marker::PhantomData;

pub struct PreProcessed<F, K> {
    pub ring_degree: usize,
    pub omega_2n: F,
    pub omega_n: F,
    pub c: Vec<K>,
    pub c_inv: Vec<K>,
    pub t0: Vec<F>,
    pub t1: Vec<F>,
    pub t2: Vec<F>,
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
    pub fn preprocess(ring_degree: usize) -> PreProcessed<F, K> {
        // primitive n and 2n roots of unity
        let omega_2n = F::from_bytes(&FALCON_OMEGA_2N.to_bytes());
        let omega_n = F::from_bytes(&FALCON_OMEGA_N.to_bytes());

        // CRT matrix (and inverse)
        let c = lift_unpacked_mle_coeffs::<F, K>(&crt_matrix(ring_degree, omega_2n));
        let c_inv = lift_unpacked_mle_coeffs::<F, K>(&inverse_crt_matrix(ring_degree, omega_2n));

        // squared-norm limb lookup tables (base field)
        let (t0, t1, t2) = build_decomp_squared_norm_lookup_tables::<F>();

        PreProcessed {
            ring_degree,
            omega_2n,
            omega_n,
            c,
            c_inv,
            t0,
            t1,
            t2,
        }
    }

    pub fn commit() {}

    /// (s0, s1) are falcon signature collections, h are public keys, t is the target msg hash
    pub fn prove(
        num_signatures: usize,
        s0: &[F],
        s1: &[F],
        h: &[F],
        t: &[F],
        pp: &PreProcessed<F, K>,
    ) -> VerifierTranscript<K> {
        let ring_degree = pp.ring_degree;
        let nu = ring_degree.ilog2() as usize;

        // lift s1 to K
        let s1_lift = lift_unpacked_mle_coeffs::<F, K>(s1);

        // h, s1 in the CRT domain, lifted to K
        let h_c_lift = lift_unpacked_mle_coeffs::<F, K>(
            &h.chunks(ring_degree)
                .flat_map(|row| forward_crt(row, pp.omega_2n, pp.omega_n))
                .collect::<Vec<_>>(),
        );
        let s1_c_lift = lift_unpacked_mle_coeffs::<F, K>(
            &s1.chunks(ring_degree)
                .flat_map(|row| forward_crt(row, pp.omega_2n, pp.omega_n))
                .collect::<Vec<_>>(),
        );

        // build logup table reads and multiplicity table from virtual s = s0 ‖ s1
        // these are the digit decompositions of s into three F_q limbs of radix B
        let (a0, a1, a2, m) =
            build_logup_reads(s0, s1, ring_degree, &pp.t0, &pp.t1, &pp.t2).unwrap();

        // begin proof transcript
        let mut transcript = ProverTranscript::new();

        // prove logup sumcheck
        let logup_claims = FalconLogUp::prove(
            s0,
            s1,
            ring_degree,
            &a0,
            &a1,
            &a2,
            &m,
            &pp.t0,
            &pp.t1,
            &pp.t2,
            &mut transcript,
        )
        .unwrap();

        // retrieve the rho0, rho1 fiat shamir challenge points from the logup proof
        // as well as the v0, v1 evaluations claims for s0, s1
        let (rho_1, rho_0) = logup_claims.s_point.split_at(nu);
        let (v0, v1) = (logup_claims.v0_eval, logup_claims.v1_eval);

        // prove algebraic check s0 + s1 * h = t
        let algebraic_check_claims = FalconAlgebraicCheck::prove(
            t,
            rho_0,
            rho_1,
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

        // TODO prove evaluations claims

        transcript.to_verifier()
    }

    pub fn verify(
        num_signatures: usize,
        t: &[F],
        transcript: &mut VerifierTranscript<K>,
        pp: &PreProcessed<F, K>,
    ) {
        let ring_degree = pp.ring_degree;
        let nu = ring_degree.ilog2() as usize;
        let log_witness = (2 * num_signatures * ring_degree).ilog2() as usize;

        // verify the logup sumcheck
        let logup_claims = FalconLogUp::verify(log_witness, ring_degree, transcript).unwrap();

        // retrieve the rho0, rho1 fiat shamir challenge points from the logup proof
        // as well as the v0, v1 evaluations claims for s0, s1
        let (rho_1, rho_0) = logup_claims.s_point.split_at(nu);
        let (v0, v1) = (logup_claims.v0_eval, logup_claims.v1_eval);

        let algebraic_check_claims =
            FalconAlgebraicCheck::verify(t, rho_0, rho_1, v0, v1, &pp.c, &pp.c_inv, transcript)
                .unwrap();

        // TODO verify evaluation claims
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

        let mut transcript =
            FalconMultiSignature::<F, K, MT>::prove(num_signatures, &s0, &s1, &h, &t, &pp);

        FalconMultiSignature::<F, K, MT>::verify(num_signatures, &t, &mut transcript, &pp);
    }
}
