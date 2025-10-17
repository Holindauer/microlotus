use crate::{
    field::field::Field, 
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::Error},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::{MerkleTree, KeccakDigest}},
};

pub trait PCSProver<'a, F, MT>
where
    F: Field,
    MT: MerkleTree,
{
    /// Commit to the provided mle
    fn commit(
        &mut self,
        mle: &Vec<F>,
        encoding_scheme: &'a RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;

    /// Initialize the pcs prover with a commitment made by a trusted party/preprocessor
    // TODO fn accept_commitment() -> Self;
    
    /// Set the eval claim the pcs is proving. The mle should match the one that was committed to 
    /// The transparent mle is the tensor expansion/equality indicator of the evaluation point.
    /// For protocol composability, the eval claim is able to be set after the commitment is made,
    /// but not before.
    /// 
    



    // For modularity, the eval point can be set by the direct point, its tensor expansion, or both.
    fn set_eval_claim(&mut self, eval_claim: F);
    fn set_mle(&mut self, mle: Vec<F>);
    fn set_eval_point(&mut self, eval_point: Vec<F>);
    fn setup_sumcheck(&mut self, eval_claim: F, mle: Vec<F>, transparent_mle: Vec<F>);


    fn read_commitment(transcript: &mut VerifierTranscript<F>) -> Result<KeccakDigest, Error> {
        Ok(KeccakDigest(transcript.read_bytes().try_into().unwrap()))
    }


    



    fn prove_non_interactive(self, transcript: &mut ProverTranscript<F>) -> Result<(), Error>;

    // fn verify_non_interactive(
    //     eval_claim: F,
    //     log_n: usize,
    //     num_fri_queries: usize,
    //     encoding_scheme: &RandomFoldableCode<F>,
    //     transcript: &mut VerifierTranscript<F>,
    //     initial_fri_commitment: KeccakDigest
    // ) -> Result<(), Error>;
}