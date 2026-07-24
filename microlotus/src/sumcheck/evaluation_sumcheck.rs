use crate::{
    core::{
        proof::{
            Proof, ProofEncodingField, ProofSizeComponent, field_elements_breakdown,
            sumcheck_round_msgs_breakdown,
        },
        proof_bytes::{ProofBytes, ProofReader, write_field},
        transcript::ProofTranscript,
        utils::{Error, fold_mle_high_to_low, fold_mle_low_to_high},
    },
    field::field::Field,
    profile,
    sumcheck::sumcheck::{
        FoldDirection, SumcheckProver, check_round_msg_quadratic, round_msg_deg_2,
    },
};

/// Evaluation sumcheck prover for the inner prod <A, B>
#[derive(Clone, Debug)]
pub struct EvalSumcheckProver<F: Field> {
    pub n_vars: usize,
    pub mle: Vec<F>,
    pub transparent_mle: Vec<F>,
    pub fold_direction: FoldDirection,
    pub claim: F,
}

/// Stateful prover for the evaluation sumcheck
impl<F: Field> EvalSumcheckProver<F> {
    pub fn new(
        mle: Vec<F>,
        transparent_mle: Vec<F>,
        claim: F,
        fold_direction: FoldDirection,
    ) -> Self {
        debug_assert_eq!(mle.len(), transparent_mle.len());

        Self {
            n_vars: mle.len().ilog2() as usize,
            mle,
            transparent_mle,
            fold_direction,
            claim,
        }
    }

    pub fn sum_claim(mle: &[F], transparent_mle: &[F]) -> F {
        profile!("EvalSumcheckProver::sum_composition");
        (0..mle.len()).fold(F::ZERO, |sum, i| sum + mle[i] * transparent_mle[i])
    }
}

impl<F: Field> SumcheckProver<F> for EvalSumcheckProver<F> {
    fn round_msg(&mut self) -> Result<Vec<F>, Error> {
        round_msg_deg_2(&self.mle, &self.transparent_mle, self.fold_direction)
    }

    fn bind_variable(&mut self, challenge: F) -> Result<(), Error> {
        profile!("EvalSumcheckProver::fold");

        match self.fold_direction {
            FoldDirection::HighToLow => {
                fold_mle_high_to_low(&mut self.mle, challenge);
                fold_mle_high_to_low(&mut self.transparent_mle, challenge);
            }
            FoldDirection::LowToHigh => {
                fold_mle_low_to_high(&mut self.mle, challenge);
                fold_mle_low_to_high(&mut self.transparent_mle, challenge);
            }
        }

        Ok(())
    }

    fn eval_claims(&mut self) -> Result<Vec<F>, Error> {
        Ok(vec![self.transparent_mle[0], self.mle[0]])
    }
}

/// drives the sumcheck rounds for an EvalSumcheck
/// assumes commitment has already happened
/// returns the sum claim and the proof
pub fn prove_eval_sumcheck_rounds<F: Field>(
    prover: EvalSumcheckProver<F>,
    n_vars: usize,
    transcript: &mut ProofTranscript<F>,
) -> (F, EvalSumcheckProof<F>) {
    let mut running_claim = prover.claim;
    let mut prover = prover;
    let mut challenges = Vec::with_capacity(n_vars);
    let mut round_msgs = Vec::with_capacity(n_vars);

    for round in 0..n_vars {
        // compute round msg
        round_msgs.push(prover.round_msg().unwrap());

        // absorb round msg
        transcript.absorb_field_vec(&round_msgs[round]);

        // squeeze challenge
        challenges.push(transcript.squeeze_field_elm());

        // compute next round claim
        running_claim =
            check_round_msg_quadratic(&round_msgs[round], running_claim, challenges[round]);

        // bind variable
        prover.bind_variable(challenges[round]).unwrap();
    }

    // extract final eval claims
    let eval_claims = prover.eval_claims().unwrap();
    transcript.absorb_field_vec(&eval_claims);

    debug_assert_eq!(
        eval_claims[0] * eval_claims[1],
        running_claim,
        "eval claims inconsistent with terminal claim"
    );

    (
        prover.claim,
        EvalSumcheckProof {
            round_msgs,
            eq_eval_claim: eval_claims[0],
            mle_eval_claim: eval_claims[1],
        },
    )
}

/// Verifies sumcheck rounds for an EvalSumcheck. Returns the fiat-shamir derived challenge
/// point, and the two poly eval claims that must be proven against commitments
pub fn verify_eval_sumcheck_rounds<F: Field>(
    sum_claim: F,
    proof: EvalSumcheckProof<F>,
    n_vars: usize,
    fold_direction: FoldDirection,
    transcript: &mut ProofTranscript<F>,
) -> Result<(Vec<F>, F, F), Error> {
    // check initial sum claim is consistent w/ first round msg
    assert_eq!(sum_claim, proof.round_msgs[0][0] + proof.round_msgs[0][1]);

    // check there are exactly n_vars round msgs
    assert_eq!(proof.round_msgs.len(), n_vars);

    let mut running_claim = sum_claim;
    let mut challenges = Vec::with_capacity(proof.round_msgs.len());

    for round in 0..proof.round_msgs.len() {
        transcript.absorb_field_vec(&proof.round_msgs[round]);
        challenges.push(transcript.squeeze_field_elm());
        running_claim =
            check_round_msg_quadratic(&proof.round_msgs[round], running_claim, challenges[round]);
    }

    let eq_eval_claim = proof.eq_eval_claim;
    let mle_eval_claim = proof.mle_eval_claim;

    // if folding is done high-to-low, challenges are appended to the vec
    // in reverse order, so for the eval, we need to reverse them (w/ tensor expand)
    if fold_direction == FoldDirection::HighToLow {
        challenges.reverse();
    }

    // extract final eval claims
    assert_eq!(
        eq_eval_claim * mle_eval_claim,
        running_claim,
        "eval claims inconsistent with terminal claim"
    );

    // return verified challenges and poly eval claims
    Ok((challenges, eq_eval_claim, mle_eval_claim))
}

/// The sumcheck proof for f(x) = sum_x eq(x, y) f(y)
/// Stores the round messages and final evaluation claims
/// The challenge point recoverable from the transcript,
/// and is not stored in the proof.
#[derive(Clone)]
pub struct EvalSumcheckProof<F: Field> {
    pub round_msgs: Vec<Vec<F>>,
    pub eq_eval_claim: F,
    pub mle_eval_claim: F,
}

impl<F: Field> ProofBytes for EvalSumcheckProof<F> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        crate::core::proof_bytes::write_field_matrix(out, &self.round_msgs);
        write_field(out, self.eq_eval_claim);
        write_field(out, self.mle_eval_claim);
    }
}

impl<F: Field + ProofEncodingField> Proof for EvalSumcheckProof<F> {
    crate::impl_proof_field_encoding!(F);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        Ok(Self {
            round_msgs: reader.read_field_matrix()?,
            eq_eval_claim: reader.read_field()?,
            mle_eval_claim: reader.read_field()?,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        vec![
            sumcheck_round_msgs_breakdown::<F>("eval_sumcheck rounds", &self.round_msgs),
            field_elements_breakdown::<F>("terminal eval claims (eq, mle)", 2),
        ]
    }
}

impl<F: Field> EvalSumcheckProof<F> {
    pub fn proof_size_bytes(&self) -> usize {
        ProofBytes::proof_size_bytes(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            test_utils::{random_mle, random_point},
            utils::{inner_product, tensor_expand},
        },
        field::baby_bear::BabyBearField,
    };
    use rand::{SeedableRng, rngs::StdRng};

    type F = BabyBearField;
    const N_VARS: usize = 8;

    fn test_eval_sc_rounds(valid_claim: bool, fold_direction: FoldDirection) {
        let mut rng = StdRng::seed_from_u64(0);

        // input eval point
        let point: Vec<F> = random_point(&mut rng, N_VARS);

        // mle and eq at the input eval point
        let mle = random_mle(&mut rng, N_VARS);
        let eq_point = tensor_expand(&point);

        // initial sum claim
        let claim = match valid_claim {
            true => inner_product(&eq_point, &mle),
            false => F::random(&mut rng),
        };

        // sc prover
        let prover = EvalSumcheckProver::new(mle.clone(), eq_point.clone(), claim, fold_direction);

        // prove sc rounds
        let mut prover_transcript = ProofTranscript::new();
        let (sum_claim, sc_proof) =
            prove_eval_sumcheck_rounds(prover, N_VARS, &mut prover_transcript);

        // verify sc rounds
        let mut verifier_transcript = ProofTranscript::new();
        let (sc_challenge, eq_eval_claim, mle_eval_claim) = verify_eval_sumcheck_rounds(
            sum_claim,
            sc_proof,
            N_VARS,
            fold_direction,
            &mut verifier_transcript,
        )
        .unwrap();

        // compute the actual evaluations at the challenge point
        let eq_sc_challenge = tensor_expand(&sc_challenge);
        let eq_eval = inner_product(&eq_sc_challenge, &eq_point);
        let mle_eval = inner_product(&eq_sc_challenge, &mle);

        // check that the evals are consistent w/ the claimed evals
        assert_eq!(eq_eval_claim, eq_eval);
        assert_eq!(mle_eval_claim, mle_eval);
    }

    #[test]
    fn test_mlecheck_high_to_low_valid() {
        test_eval_sc_rounds(true, FoldDirection::HighToLow);
    }

    #[test]
    #[should_panic]
    fn test_mlecheck_high_to_low_invalid() {
        test_eval_sc_rounds(false, FoldDirection::HighToLow);
    }

    #[test]
    fn test_mlecheck_low_to_high_valid() {
        test_eval_sc_rounds(true, FoldDirection::LowToHigh);
    }

    #[test]
    #[should_panic]
    fn test_mlecheck_low_to_high_invalid() {
        test_eval_sc_rounds(false, FoldDirection::LowToHigh);
    }
}
