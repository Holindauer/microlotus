use crate::{
    core::{
        transcript::{ProverTranscript, VerifierTranscript},
        utils::{Error, fold_mle_high_to_low, fold_mle_low_to_high},
    },
    field::{extension_field::ExtensionField, field::Field},
    profile,
    sumcheck::sumcheck::{FoldDirection, SumcheckProver, check_round_msg_consistency_quadratic},
};
use std::marker::PhantomData;

/// Multilinear Zerocheck over an Extension Field for a(x) * b(x) - c(x)
///
/// It is assumed that if a, b, c are over the subfield, that they have been lifted to
/// the extension field for the zerocheck to ensure a large enough field for challenge
/// security.
#[derive(Clone, Debug)]
pub struct ZerocheckProver<F, K>
where
    F: Field,
    K: ExtensionField<F>,
{
    pub a: Vec<K>,
    pub b: Vec<K>,
    pub c: Vec<K>,
    pub eq_zerocheck_challenge: Vec<K>,
    pub fold_direction: FoldDirection,
    pub claim: K,
    round: usize,
    _phantom: PhantomData<(F, K)>,
}

impl<F, K> ZerocheckProver<F, K>
where
    F: Field,
    K: ExtensionField<F>,
{
    pub fn new(
        a: Vec<K>,
        b: Vec<K>,
        c: Vec<K>,
        eq_zerocheck_challenge: Vec<K>,
        fold_direction: FoldDirection,
        claim: K,
    ) -> Self {
        profile!("ZerocheckProver::new");
        assert_eq!(a.len(), b.len());
        assert_eq!(a.len(), c.len());
        assert_eq!(a.len(), eq_zerocheck_challenge.len());

        Self {
            a,
            b,
            c,
            eq_zerocheck_challenge,
            fold_direction,
            round: 0,
            claim,
            _phantom: PhantomData,
        }
    }

    // sum subfield composition a * b - c
    pub fn sum_composition(a: &[F], b: &[F], c: &[F]) -> F {
        profile!("ZerocheckProver::sum_composition");
        (0..a.len()).fold(F::ZERO, |sum, i| sum + ((a[i] * b[i]) - c[i]))
    }

    // sum extension field zerocheck composition (a * b - c) * eq_r
    // It is assumed that in the zerocheck context, the subfield multilinears
    // are lifted to the extension field for multiplication with challenges
    pub fn sum_zerocheck_composition(a: &[K], b: &[K], c: &[K], eq_zerocheck_challenge: &[K]) -> K {
        profile!("ZerocheckProver::sum_zerocheck_composition");
        (0..a.len()).fold(K::ZERO, |sum, i| {
            sum + ((a[i] * b[i]) - c[i]) * eq_zerocheck_challenge[i]
        })
    }

    /// Assumes polynomials are committed to prior to this call
    /// Returns (final_message, fold_challenges)
    pub fn prove(
        mut self,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(Vec<K>, Vec<K>), Error> {
        profile!("ZerocheckProver::prove");

        let log_n = self.eq_zerocheck_challenge.len().ilog2() as usize;
        let mut fold_challenges = Vec::new();

        let mut claim = self.claim; // Start with the initial claim, not F::ZERO
        for _ in 0..log_n {
            let round_msg = self.execute().unwrap();

            transcript.write_field_vec(&round_msg);

            let challenge = transcript.sample_field_elm();
            fold_challenges.push(challenge);

            let next_claim = check_round_msg_consistency_quadratic(&round_msg, claim, challenge);

            self.fold(challenge).unwrap();

            claim = next_claim;
        }

        let final_msg = self.finalize().unwrap();

        // write final msg to transcript
        transcript.write_field_vec(&final_msg);

        // Verify the final claim is zero (this is the zerocheck property)
        let final_claim = ((final_msg[0] * final_msg[1]) - final_msg[2]) * final_msg[3];
        assert_eq!(final_claim, K::ZERO);

        Ok((final_msg, fold_challenges))
    }
}

impl<F, K> SumcheckProver<K> for ZerocheckProver<F, K>
where
    F: Field,
    K: ExtensionField<F>,
{
    /// The sumcheck composition a(x) * b(x) - c(x) results in a <= 2 degree
    /// round message, requiring 3 evaluations for the round message
    fn execute(&mut self) -> Result<Vec<K>, Error> {
        profile!("ZerocheckProver::execute");

        let cur_len = self.a.len();
        let n_half = cur_len >> 1;

        let (mut g_at_0, mut g_at_1, mut g_at_2) = (K::ZERO, K::ZERO, K::ZERO);
        let two = K::ONE + K::ONE;

        match self.fold_direction {
            FoldDirection::HighToLow => {
                for i in 0..n_half {
                    let a_lo = self.a[i];
                    let b_lo = self.b[i];
                    let c_lo = self.c[i];
                    let eq_zerocheck_challenge_lo = self.eq_zerocheck_challenge[i];

                    let a_hi = self.a[n_half + i];
                    let b_hi = self.b[n_half + i];
                    let c_hi = self.c[n_half + i];
                    let eq_zerocheck_challenge_hi = self.eq_zerocheck_challenge[n_half + i];

                    let da = a_hi - a_lo;
                    let db = b_hi - b_lo;
                    let dc = c_hi - c_lo;
                    let deq = eq_zerocheck_challenge_hi - eq_zerocheck_challenge_lo;

                    g_at_0 += (a_lo * b_lo - c_lo) * eq_zerocheck_challenge_lo;
                    g_at_1 += (a_hi * b_hi - c_hi) * eq_zerocheck_challenge_hi;

                    let a_two = a_lo + two * da;
                    let b_two = b_lo + two * db;
                    let c_two = c_lo + two * dc;
                    let eq_two = eq_zerocheck_challenge_lo + two * deq;

                    g_at_2 += (a_two * b_two - c_two) * eq_two;
                }
            }
            FoldDirection::LowToHigh => {
                for i in 0..n_half {
                    let a_lo = self.a[i << 1];
                    let b_lo = self.b[i << 1];
                    let c_lo = self.c[i << 1];
                    let eq_zerocheck_challenge_lo = self.eq_zerocheck_challenge[i << 1];

                    let a_hi = self.a[(i << 1) | 1];
                    let b_hi = self.b[(i << 1) | 1];
                    let c_hi = self.c[(i << 1) | 1];
                    let eq_zerocheck_challenge_hi = self.eq_zerocheck_challenge[(i << 1) | 1];

                    let da = a_hi - a_lo;
                    let db = b_hi - b_lo;
                    let dc = c_hi - c_lo;
                    let deq = eq_zerocheck_challenge_hi - eq_zerocheck_challenge_lo;

                    g_at_0 += (a_lo * b_lo - c_lo) * eq_zerocheck_challenge_lo;
                    g_at_1 += (a_hi * b_hi - c_hi) * eq_zerocheck_challenge_hi;

                    let a_two = a_lo + two * da;
                    let b_two = b_lo + two * db;
                    let c_two = c_lo + two * dc;
                    let eq_two = eq_zerocheck_challenge_lo + two * deq;

                    g_at_2 += (a_two * b_two - c_two) * eq_two;
                }
            }
        }

        Ok(vec![g_at_0, g_at_1, g_at_2])
    }

    fn fold(&mut self, challenge: K) -> Result<(), Error> {
        profile!("ZerocheckProver::fold");

        match self.fold_direction {
            FoldDirection::HighToLow => {
                fold_mle_high_to_low(&mut self.a, challenge);
                fold_mle_high_to_low(&mut self.b, challenge);
                fold_mle_high_to_low(&mut self.c, challenge);
                fold_mle_high_to_low(&mut self.eq_zerocheck_challenge, challenge);
            }
            FoldDirection::LowToHigh => {
                fold_mle_low_to_high(&mut self.a, challenge);
                fold_mle_low_to_high(&mut self.b, challenge);
                fold_mle_low_to_high(&mut self.c, challenge);
                fold_mle_low_to_high(&mut self.eq_zerocheck_challenge, challenge);
            }
        }

        self.round += 1;
        Ok(())
    }

    fn finalize(self) -> Result<Vec<K>, Error> {
        profile!("ZerocheckProver::finalize");

        assert_eq!(self.a.len(), 1);
        assert_eq!(self.b.len(), 1);
        assert_eq!(self.c.len(), 1);
        assert_eq!(self.eq_zerocheck_challenge.len(), 1);

        Ok(vec![
            self.a[0],
            self.b[0],
            self.c[0],
            self.eq_zerocheck_challenge[0],
        ])
    }
}

pub fn verify_zerocheck_non_interactive_proof<F, K>(
    transcript: &mut VerifierTranscript<K>,
    num_vars: usize,
) -> Result<(Vec<K>, Vec<K>), Error>
where
    F: Field,
    K: ExtensionField<F>,
{
    profile!("ZerocheckProver::verify_non_interactive_proof");

    let mut claim = K::ZERO;
    let mut fold_challenges = Vec::new();

    // Read round messages and challenges from transcript
    for _ in 0..num_vars {
        let round_msg = transcript.read_field_vec();
        let challenge = transcript.sample_field_elm();
        fold_challenges.push(challenge);

        let next_claim = check_round_msg_consistency_quadratic(&round_msg, claim, challenge);
        claim = next_claim;
    }

    // Read final message
    let final_msg = transcript.read_field_vec();

    // Verify final claim is zero
    let final_claim = ((final_msg[0] * final_msg[1]) - final_msg[2]) * final_msg[3];
    assert_eq!(
        final_claim,
        K::ZERO,
        "Invalid proof: final claim is not zero"
    );

    Ok((final_msg, fold_challenges))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            test_utils::random_mle,
            utils::{inner_product, tensor_expand},
        },
        field::{fermat::Fp257, trinomial_tower::TrinomialTower16},
        pcs::ring_switching::lift_unpacked_mle_coeffs,
    };
    use rand::{SeedableRng, rngs::StdRng};

    type F = Fp257;
    type K = TrinomialTower16<F>;

    const N_VARS: usize = 8;

    // drives the sumcheck interactive protocol, returning the final round message
    fn drive_sumcheck_interactive(
        prover: ZerocheckProver<F, K>,
        n_vars: usize,
        challenges: &[K],
    ) -> K {
        let mut claim = prover.claim;
        let mut prover = prover;

        for round in 0..n_vars {
            let g = prover.execute().unwrap();
            let next_claim = check_round_msg_consistency_quadratic(&g, claim, challenges[round]);
            prover.fold(challenges[round]).unwrap();
            claim = next_claim;
        }

        // final sumcheck check
        let final_msg = prover.finalize().unwrap();
        let final_claim = ((final_msg[0] * final_msg[1]) - final_msg[2]) * final_msg[3];
        assert_eq!(final_claim, claim, "final product check failed");

        final_claim
    }

    fn setup_zerocheck_valid(fold_direction: FoldDirection) -> (ZerocheckProver<F, K>, Vec<K>) {
        let mut rng = StdRng::seed_from_u64(0);

        // subfield polynomials
        let a = vec![F::ONE; 1 << N_VARS];
        let b = vec![F::ONE; 1 << N_VARS];
        let c = vec![F::ONE; 1 << N_VARS];

        // check that the subfield composition evaluates to 0
        let sum_composition = ZerocheckProver::<F, K>::sum_composition(&a, &b, &c);
        assert_eq!(sum_composition, F::ZERO);

        // lift coefficients to the extension field for the zerocheck
        let a_lifted = lift_unpacked_mle_coeffs(&a);
        let b_lifted = lift_unpacked_mle_coeffs(&b);
        let c_lifted = lift_unpacked_mle_coeffs(&c);

        let zerocheck_challenges = (0..N_VARS).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenges);

        // evaluating the zerocheck composition at a random point will also be 0 if the
        // the composition truly evaluates to the zero polynomial
        let sum_zerocheck_composition = ZerocheckProver::<F, K>::sum_zerocheck_composition(
            &a_lifted,
            &b_lifted,
            &c_lifted,
            &eq_zerocheck_challenge,
        );

        assert_eq!(sum_zerocheck_composition, K::ZERO);

        let fold_challenges = (0..N_VARS).map(|_| K::random(&mut rng)).collect::<Vec<K>>();

        let prover = ZerocheckProver::new(
            a_lifted,
            b_lifted,
            c_lifted,
            eq_zerocheck_challenge,
            fold_direction,
            sum_zerocheck_composition,
        );

        (prover, fold_challenges)
    }

    fn setup_zerocheck_invalid(fold_direction: FoldDirection) -> (ZerocheckProver<F, K>, Vec<K>) {
        let mut rng = StdRng::seed_from_u64(0);

        // subfield polynomials
        // forms an invalid zerocheck claim:
        let a = random_mle::<F>(&mut rng, N_VARS);
        let b = vec![F::ONE; 1 << N_VARS];
        let c = vec![F::ONE; 1 << N_VARS];

        let sum_composition = ZerocheckProver::<F, K>::sum_composition(&a, &b, &c);
        assert_ne!(sum_composition, F::ZERO);

        // lift coefficients to the extension field for the zerocheck
        let a_lifted = lift_unpacked_mle_coeffs(&a);
        let b_lifted = lift_unpacked_mle_coeffs(&b);
        let c_lifted = lift_unpacked_mle_coeffs(&c);

        let zerocheck_challenges = (0..N_VARS).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenges);

        // evaluating the composition at a random point will also be 0 if the
        // the composition truly evaluates to the zero polynomial
        let sum_zerocheck_composition = ZerocheckProver::<F, K>::sum_zerocheck_composition(
            &a_lifted,
            &b_lifted,
            &c_lifted,
            &eq_zerocheck_challenge,
        );

        let fold_challenges = (0..N_VARS).map(|_| K::random(&mut rng)).collect::<Vec<K>>();

        let prover = ZerocheckProver::new(
            a_lifted,
            b_lifted,
            c_lifted,
            eq_zerocheck_challenge,
            fold_direction,
            sum_zerocheck_composition,
        );

        (prover, fold_challenges)
    }

    // manually evaluate the evaluation of the composition at the random point
    fn manual_sum_evaluation(
        a: &[K],
        b: &[K],
        c: &[K],
        eq_zerocheck_challenge: &[K],
        challenges: &[K],
        fold_direction: FoldDirection,
    ) -> K {
        let challenges_for_eq: Vec<K> = match fold_direction {
            // if we're folding high to low, we need to reverse the challenge order
            FoldDirection::HighToLow => challenges.iter().cloned().rev().collect(),
            FoldDirection::LowToHigh => challenges.iter().cloned().collect(),
        };
        let eq_r = tensor_expand(&challenges_for_eq);

        // Compute A(r) and B(r) separately, then multiply
        let a_r = inner_product(&eq_r, &a);
        let b_r = inner_product(&eq_r, &b);
        let c_r = inner_product(&eq_r, &c);
        let eq_r = inner_product(&eq_r, &eq_zerocheck_challenge);
        (a_r * b_r - c_r) * eq_r
    }

    #[test]
    fn test_zerocheck_high_to_low_valid() {
        let (prover, challenges) = setup_zerocheck_valid(FoldDirection::HighToLow);

        let final_claim = drive_sumcheck_interactive(prover.clone(), N_VARS, &challenges);

        let manual_eval = manual_sum_evaluation(
            &prover.a,
            &prover.b,
            &prover.c,
            &prover.eq_zerocheck_challenge,
            &challenges,
            FoldDirection::HighToLow,
        );

        // sum check reduction matches eval
        assert_eq!(final_claim, manual_eval);

        // A valid zerocheck claim has final claim 0
        assert_eq!(final_claim, K::ZERO);
    }

    #[test]
    fn test_zerocheck_high_to_low_non_interactive_valid() {
        let (prover, _challenges) = setup_zerocheck_valid(FoldDirection::HighToLow);

        let mut transcript = ProverTranscript::<K>::new();
        let (final_msg, fold_challenges) = prover.prove(&mut transcript).unwrap();

        // Verify the proof
        let mut verifier_transcript = transcript.to_verifier();
        let (verified_final_msg, verified_fold_challenges) =
            verify_zerocheck_non_interactive_proof(&mut verifier_transcript, N_VARS).unwrap();

        // Verify that the verifier extracted the same values as the prover
        assert_eq!(final_msg, verified_final_msg);
        assert_eq!(fold_challenges, verified_fold_challenges);
    }

    #[test]
    fn test_zerocheck_low_to_high_valid() {
        let (prover, challenges) = setup_zerocheck_valid(FoldDirection::LowToHigh);

        let final_claim = drive_sumcheck_interactive(prover.clone(), N_VARS, &challenges);

        let manual_eval = manual_sum_evaluation(
            &prover.a,
            &prover.b,
            &prover.c,
            &prover.eq_zerocheck_challenge,
            &challenges,
            FoldDirection::LowToHigh,
        );

        // sum check reduction matches eval
        assert_eq!(final_claim, manual_eval);

        // A valid zerocheck claim has final claim 0
        assert_eq!(final_claim, K::ZERO);
    }

    #[test]
    fn test_zerocheck_high_to_low_non_zero_mle_with_zero_sum_exposed() {
        let (prover, challenges) = setup_zerocheck_invalid(FoldDirection::HighToLow);

        let final_claim = drive_sumcheck_interactive(prover.clone(), N_VARS, &challenges);

        let manual_eval = manual_sum_evaluation(
            &prover.a,
            &prover.b,
            &prover.c,
            &prover.eq_zerocheck_challenge,
            &challenges,
            FoldDirection::HighToLow,
        );

        // sum check reduction matches eval
        assert_eq!(final_claim, manual_eval);

        // An invalid zerocheck claim does not have final claim 0
        assert_ne!(final_claim, K::ZERO);
    }

    #[test]
    fn test_zerocheck_low_to_high_non_zero_mle_with_zero_sum_exposed() {
        let (prover, challenges) = setup_zerocheck_invalid(FoldDirection::LowToHigh);

        let final_claim = drive_sumcheck_interactive(prover.clone(), N_VARS, &challenges);

        let manual_eval = manual_sum_evaluation(
            &prover.a,
            &prover.b,
            &prover.c,
            &prover.eq_zerocheck_challenge,
            &challenges,
            FoldDirection::LowToHigh,
        );

        // sum check reduction matches eval
        assert_eq!(final_claim, manual_eval);

        // An invalid zerocheck claim does not have final claim 0
        assert_ne!(final_claim, K::ZERO);
    }
}
