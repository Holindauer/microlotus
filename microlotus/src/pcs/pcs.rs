use crate::{
    core::{transcript::ProofTranscript, utils::Error},
    field::field::Field,
    iopp::{merkle_tree::MerkleTree, random_foldable_codes::RandomFoldableCode},
};

pub trait PCSProver<F, MT>
where
    F: Field,
    MT: MerkleTree,
{
    type Proof;

    fn commit(
        &mut self,
        mle: &Vec<F>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error>;

    fn accept_commitment(
        &mut self,
        commitment: (Vec<u8>, Vec<F>, MT),
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error>;

    fn set_eval_claim(&mut self, eval_claim: F);
    fn set_mle(&mut self, mle: Vec<F>);
    fn set_eval_point(&mut self, eval_point: Vec<F>);
    fn setup_sumcheck(&mut self, eval_claim: F, mle: Vec<F>, transparent_mle: Vec<F>);

    fn prove(
        self,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<Self::Proof, Error>;
}

/// PCS provers that expose their initial Merkle commitment for statement binding.
pub trait WitnessCommitmentPCS<MT: MerkleTree> {
    fn initial_digest(&self) -> MT::Digest;
}

pub trait BatchedPCSProver<F, MT>
where
    F: Field,
    MT: MerkleTree,
{
    type Proof;

    fn commit(
        &mut self,
        mles: &Vec<Vec<F>>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error>;

    fn accept_commitments(
        &mut self,
        polynomials: &Vec<Vec<F>>,
        commitments: Vec<(Vec<u8>, Vec<F>, MT)>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error>;

    fn set_eval_claims(&mut self, eval_claims: Vec<F>);
    fn set_mles(&mut self, mles: Vec<Vec<F>>);
    fn set_eval_point(&mut self, eval_point: Vec<F>);
    fn setup_sumcheck(&mut self, eval_claims: Vec<F>, mles: Vec<Vec<F>>, transparent_mle: Vec<F>);

    fn prove(
        self,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<Self::Proof, Error>;
}
