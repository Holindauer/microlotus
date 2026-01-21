use crate::{
    field::field::Field, 
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::Error},
    iopp::{rfc_prebuilt_table::RandomFoldableCode, merkle_tree::{MerkleTree, KeccakDigest}},
};

pub trait PCSProver<F, MT>
where
    F: Field,
    MT: MerkleTree,
{
    /// Commit to the provided mle
    fn commit(&mut self,
        mle: &Vec<F>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;

    fn accept_commitment(&mut self, commitment: (Vec<u8>, Vec<F>, MT), transcript: &mut ProverTranscript<F>) -> Result<(), Error>;
    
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
        transcript: &mut ProverTranscript<F>
    ) -> Result<(), Error>;
}