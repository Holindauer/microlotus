use crate::{
    core::{
        transcript::{ProverTranscript, VerifierTranscript},
        utils::Error,
    },
    field::field::Field,
    iopp::{
        merkle_tree::{KeccakDigest, MerkleTree},
        rfc_prebuilt_table::RandomFoldableCode,
    },
};

pub trait PCSProver<F, MT>
where
    F: Field,
    MT: MerkleTree,
{
    /// Commit to the provided mle
    fn commit(
        &mut self,
        mle: &Vec<F>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;

    fn accept_commitment(
        &mut self,
        commitment: (Vec<u8>, Vec<F>, MT),
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;

    // For modularity, the eval claim, mle, and eval point can be set up independently, or all at
    // once if an inner product argument is being made (for example: basefold).
    fn set_eval_claim(&mut self, eval_claim: F);
    fn set_mle(&mut self, mle: Vec<F>);
    fn set_eval_point(&mut self, eval_point: Vec<F>);
    fn setup_sumcheck(&mut self, eval_claim: F, mle: Vec<F>, transparent_mle: Vec<F>);

    fn read_commitment(transcript: &mut VerifierTranscript<F>) -> Result<KeccakDigest, Error> {
        Ok(KeccakDigest(transcript.read_bytes().try_into().unwrap()))
    }

    fn prove(
        self,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;
}

pub trait BatchedPCSProver<F, MT>
where
    F: Field,
    MT: MerkleTree,
{
    /// Commit to the provided mle
    fn commit(
        &mut self,
        mles: &Vec<Vec<F>>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;

    fn accept_commitments(
        &mut self,
        polynomials: &Vec<Vec<F>>,
        commitments: Vec<(Vec<u8>, Vec<F>, MT)>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;

    // For modularity, the eval claim, mle, and eval point can be set up independently, or all at
    // once if an inner product argument is being made (for example: basefold).
    fn set_eval_claims(&mut self, eval_claims: Vec<F>);
    fn set_mles(&mut self, mles: Vec<Vec<F>>);
    fn set_eval_point(&mut self, eval_point: Vec<F>);
    fn setup_sumcheck(&mut self, eval_claims: Vec<F>, mles: Vec<Vec<F>>, transparent_mle: Vec<F>);

    fn read_aggregate_commitment(
        num_polynomials: usize,
        transcript: &mut VerifierTranscript<F>,
    ) -> Result<(Vec<KeccakDigest>, KeccakDigest, Vec<F>), Error> {
        // read unaggregated polynomial commitments
        let mut unaggregated_poly_commitments = Vec::with_capacity(num_polynomials);
        for _ in 0..num_polynomials {
            unaggregated_poly_commitments
                .push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
        }

        let lambda = transcript.sample_field_elm();
        let lambda_powers = (0..num_polynomials).fold(vec![lambda], |mut acc, i| {
            acc.push(acc[i] * lambda);
            acc
        });

        let initial_aggregate_commitment =
            KeccakDigest(transcript.read_bytes().try_into().unwrap());

        Ok((
            unaggregated_poly_commitments,
            initial_aggregate_commitment,
            lambda_powers,
        ))
    }

    fn prove(
        self,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;
}
