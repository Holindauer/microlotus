use crate::{
    field::field::Field, 
    transcript::{ProverTranscript, VerifierTranscript},
    utils::Error,
    random_foldable_code::RandomFoldableCode,
    merkle_tree::KeccakDigest,
};

pub trait PCSProver<'a, F: Field> {

    /// Commit to the provided mle
    fn commit(
        &mut self,
        mle: &Vec<F>,
        encoding_scheme: &'a RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;
    
    /// Set the eval claim of the mle. The mle should match the one that was committed to 
    /// The transparent mle is the tensor expansion/equality indicator of the evaluation point.
    /// For protocol composability, the eval claim is able to be set after the commitment is made,
    /// but not before.
    fn set_eval_claim(
        &mut self, 
        eval_claim: F, 
        mle: Vec<F>, 
        transparent_mle: Vec<F>
    );

    fn read_commitment(transcript: &mut VerifierTranscript<F>) -> Result<KeccakDigest, Error> {
        Ok(KeccakDigest(transcript.read_bytes().try_into().unwrap()))
    }
    // fn prove_non_interactive(self, transcript: &mut ProverTranscript<F>) -> Result<(), Error>;
    // fn verify_non_interactive(self, transcript: &mut VerifierTranscript<F>) -> Result<(), Error>;
}