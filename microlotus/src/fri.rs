use crate::{
    field::field::Field,
    random_foldable_code::RandomFoldableCode,
    utils::{interpolate2, fold_codeword_high_to_low, serialize_field_elements, Error},
    profile,
    merkle_tree::{MerkleTree, InclusionProof, KeccakDigest, MerkleTreeKeccak},
    transcript::{ProverTranscript, VerifierTranscript}
};
use std::marker::PhantomData;

pub trait FRIProver<F: Field, MT: MerkleTree> {
    fn commit(&mut self, polynomial: &[F], transcript: &mut ProverTranscript<F>) -> Result<(), Error>;
    fn fold(&mut self, challenge: F, transcript: &mut ProverTranscript<F>) -> Result<(), Error>;
    fn prove_queries(&mut self, num_queries: usize, transcript: &mut ProverTranscript<F>) -> Result<(), Error>;
    fn finalize(&self, transcript: &mut ProverTranscript<F>) -> Result<F, Error>;
}

/// FRI prover for polynomials over a field F
#[derive(Clone, Debug)]
pub struct FRI<'a, F: Field, MT: MerkleTree> {
    pub log_n: usize,
    pub inv_log_rate: usize,
    pub encoding_scheme: &'a RandomFoldableCode<F>,
    pub round_codewords: Vec<Vec<F>>,
    pub merkle_trees: Vec<MT>,
    pub round: usize,
    pub fold_challenges: Vec<F>,
    _phantom: PhantomData<MT>,
}

impl<'a, F: Field, MT: MerkleTree> FRI<'a, F, MT> {
    pub fn new(
        log_n: usize,  
        inv_log_rate: usize,  
        encoding_scheme: &'a RandomFoldableCode<F>
    ) -> Self {
        profile!("FRI::new");

        Self {
            log_n,
            inv_log_rate,
            encoding_scheme,
            round_codewords: Vec::new(),
            merkle_trees: Vec::new(),
            round: 0,
            fold_challenges: Vec::new(),
            _phantom: PhantomData,
        }
    }
}

// Make a merkle commitment to a codeword. Independent of round.
fn commit_codeword<F: Field, MT: MerkleTree>(
    codeword: &[F], 
    transcript: &mut ProverTranscript<F>,
    merkle_tree: &mut MT
) -> Result<(), Error> {
    profile!("commit_codeword");

    let serialized_codeword = serialize_field_elements(codeword);
    let merkle_input: Vec<&[u8]> = serialized_codeword.iter().map(|x| x.as_slice()).collect();

    merkle_tree.ingest_data(&merkle_input);

    let root = merkle_tree.compute_root();
    let root_bytes = merkle_tree.digest_to_bytes(&root);

    transcript.write_bytes(&root_bytes);

    Ok(())
}

impl<'a, F: Field, MT: MerkleTree> FRIProver<F, MT> for FRI<'a, F, MT> 
{
    fn commit(&mut self, polynomial: &[F], transcript: &mut ProverTranscript<F>) -> Result<(), Error> {
        profile!("FRI::commit");

        // encode polynomial, save for later folding
        assert!(polynomial.len() == 1 << self.log_n);
        let round_codeword = self.encoding_scheme.encode(polynomial);

        // commit to initial codeword 
        let mut merkle_tree = MT::new();
        commit_codeword(&round_codeword, transcript, &mut merkle_tree)?;
        self.merkle_trees.push(merkle_tree);

        // save round codeword for later query proving
        self.round_codewords.push(round_codeword);

        Ok(())
    }

    fn fold(&mut self, challenge: F, transcript: &mut ProverTranscript<F>) -> Result<(), Error> {
        profile!("FRI::fold");

        self.fold_challenges.push(challenge);

        // fold challenge into codeword
        let mut round_codeword = self.round_codewords.last().expect("codeword not found").to_vec();
        fold_codeword_high_to_low(&mut round_codeword, challenge, &self.encoding_scheme, self.round);
        self.round += 1;

        // commit to round codeword 
        let mut merkle_tree = MT::new();
        commit_codeword(&round_codeword, transcript, &mut merkle_tree)?;
        self.merkle_trees.push(merkle_tree);

        // save round codeword for query phase
        self.round_codewords.push(round_codeword);

        Ok(())
    }

    fn prove_queries(&mut self, num_queries: usize, transcript: &mut ProverTranscript<F>) -> Result<(), Error> { 
        profile!("FRI::prove_queries");

        for _ in 0..num_queries {
            profile!("proving single fri query");

            // Sample challenge index from transcript
            let mut challenge_idx = transcript.sample_usize() % (self.round_codewords[0].len() >> 1);

            for round_idx in 0..self.round_codewords.len() - 1{
                let challenge = self.fold_challenges[round_idx];
                let n_curr = self.round_codewords[round_idx].len();
                let n_next = n_curr >> 1;
                
                // random foldable code level
                let stage_idx = self.encoding_scheme.log_rate + (self.encoding_scheme.max_log_h - 1 - round_idx);
                let level = self.encoding_scheme.get_level(stage_idx);

                // high to low fold pair
                let (low_idx, high_idx) = (challenge_idx, challenge_idx + n_next);
                let (low, high) = (self.round_codewords[round_idx][low_idx], self.round_codewords[round_idx][high_idx]);

                // write low and high values to the transcript
                transcript.write_field_elm(low);
                transcript.write_field_elm(high);

                // write merkle inclusion proofs to the transcript
                transcript.write_bytes(
                    &self.merkle_trees[round_idx].inclusion_proof(&low.to_bytes()).to_bytes());
                transcript.write_bytes(
                    &self.merkle_trees[round_idx].inclusion_proof(&high.to_bytes()).to_bytes());

                // fold
                let expected_folded = interpolate2(
                    &[(level[low_idx], low), (-level[low_idx], high)],
                    challenge,
                );
                
                // Sanity check that folded value matches the next round's codeword
                assert_eq!(expected_folded, self.round_codewords[round_idx + 1][challenge_idx]);

                // The challenge index always defines the low index for the fold pair, therefore it must 
                // always be <= half the length of the next round codeword.
                challenge_idx = challenge_idx % (n_next >> 1);
            }
        }

        Ok(())
    }

    fn finalize(&self, transcript: &mut ProverTranscript<F>) -> Result<F, Error> {
        profile!("FRI::finalize");

        let final_fri_oracle = self.round_codewords.last().expect("codeword not found");

        // sanity checks
        assert!(final_fri_oracle.len() == 1 << self.inv_log_rate);
        assert!(final_fri_oracle.iter().all(|&x| x == final_fri_oracle[0]));

        // write final FRI oracle to transcript
        transcript.write_field_elm(final_fri_oracle[0]);

        Ok(final_fri_oracle[0])
    }
}

// Verifies FRI queries read from the transcript
pub fn verify_fri_queries<F: Field>(
    transcript: &mut VerifierTranscript<F>,
    commitment_digests: &[KeccakDigest],
    fold_challenges: &[F],
    num_queries: usize,
    log_n: usize,
    encoding_scheme: &RandomFoldableCode<F>,
) {
    profile!("verify_fri_queries");

    let initial_codeword_len = 1 << (log_n + encoding_scheme.log_rate);

    for _ in 0..num_queries {
        // Sample challenge index from transcript
        let mut challenge_idx = transcript.sample_usize() % (initial_codeword_len >> 1);

        // First gather all low/high pairs from the transcript, verifying their inclusion proofs
        let mut fold_pairs = Vec::new();
        for round_idx in 0..log_n {
            // read low and high values from the transcript
            let (low, high) = (transcript.read_field_elm(), transcript.read_field_elm());
            fold_pairs.push((low, high));

            // read inclusion proofs for folding pair from the transcript
            let low_inclusion_proof = InclusionProof::from_bytes(&transcript.read_bytes());
            let high_inclusion_proof = InclusionProof::from_bytes(&transcript.read_bytes());
            
            // verify inclusion proofs
            MerkleTreeKeccak::verify_inclusion_proof(&low.to_bytes(), &low_inclusion_proof, &commitment_digests[round_idx]);
            MerkleTreeKeccak::verify_inclusion_proof(&high.to_bytes(), &high_inclusion_proof, &commitment_digests[round_idx]);   
        }

        // high contains the folded result from the previous round. This is because within
        // a particular round, folding high to low will place the result in the low index, 
        // however, the challenge index will be divided by 2 after each round, so the next
        // codewords high index will contain the folded result.

        // tmp vars for folding
        let (mut prev_low, mut prev_high) = fold_pairs[0];
        let mut curr_len = initial_codeword_len;

        // fold across rounds for the given challenge index
        for (round_idx, (low, high)) in fold_pairs.iter().enumerate().skip(1) {
            let prev_round = round_idx - 1;

            // previous round level
            let stage_idx_prev = encoding_scheme.log_rate + (encoding_scheme.max_log_h - 1 - prev_round);
            let level_prev = encoding_scheme.get_level(stage_idx_prev);
            
            // fold the pair from the previous round
            let expected_folded = interpolate2(
                &[(level_prev[challenge_idx], prev_low), (-level_prev[challenge_idx], prev_high)],
                fold_challenges[prev_round],
            );

            // In the next round, the child at path j is low if j < next_half, else high
            let next_len  = curr_len >> 1;
            let next_half = next_len >> 1;
            let committed_fold = if challenge_idx < next_half { *low } else { *high };

            // check folding is correct
            assert_eq!(expected_folded, committed_fold);

            // propagate challenge index to next round codeword
            challenge_idx = challenge_idx % next_half;

            prev_low = *low;
            prev_high = *high;
            curr_len >>= 1;
        }
    }
}

pub fn verify_fri_non_interactive<F: Field>(
    transcript: &mut VerifierTranscript<F>, 
    fri: &FRI<F, MerkleTreeKeccak>,
    num_queries: usize,
) {
    profile!("verify_fri_non_interactive");

    // read overall merkle commitment to the overall codeword
    let initial_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());

    // Read round codeword commitments and the challenges for their folding
    let mut commitment_digests = vec![initial_commit];
    let mut fold_challenges = Vec::new();
    for _ in 0..fri.round_codewords.len() - 1 {
        fold_challenges.push(transcript.sample_field_vector(1)[0]);
        commitment_digests.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
    }

    // read final FRI oracle from transcript
    let _final_fri_oracle = transcript.read_field_elm();

    // verify FRI queries read from transcript
    verify_fri_queries(
        transcript, 
        &commitment_digests, 
        &fold_challenges, 
        num_queries, 
        fri.log_n,
        &fri.encoding_scheme,
    );
}

pub fn manual_encoded_fri_eval<F: Field>(
    mle: &[F],
    challenges: &[F],
    log_n: usize,
    inv_log_rate: usize,
    rng: &mut impl rand::Rng,
) -> F {
    let scheme = RandomFoldableCode::new(log_n, inv_log_rate, rng);
    let mut cw = scheme.encode(mle);

    for (rnd, &r) in challenges.iter().enumerate() {
        let stage_idx = inv_log_rate + (log_n - 1 - rnd);
        let level = scheme.get_level(stage_idx);
        let half = cw.len() / 2;
        assert_eq!(level.len(), half);

        let mut new_cw = Vec::with_capacity(half);
        for i in 0..half {
            let interp = interpolate2(&[(level[i], cw[i]), (-level[i], cw[i + half])], r);
            new_cw.push(interp);
        }
        cw = new_cw;
    }

    assert_eq!(cw.len(), 1 << inv_log_rate);
    assert!(cw.iter().all(|&x| x == cw[0]));
    cw[0]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{field::baby_bear::BabyBearField, merkle_tree::MerkleTreeKeccak};
    use rand::{rngs::StdRng, SeedableRng};

    type F = BabyBearField;
    type MT = MerkleTreeKeccak;
    const NUM_QUERIES: usize = 20;

    #[test]
    #[should_panic]
    fn test_fri_proof_with_incorrect_commitment_fails() {
        let mut rng = StdRng::seed_from_u64(0);
        let log_n = 5;
        let inv_log_rate = 2;
        let n = 1 << log_n;

        // setup input and challenges
        let correct_polynomial = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let challenges = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // setup protocol
        let encoding_scheme = RandomFoldableCode::new(log_n, inv_log_rate, &mut rng);
        let mut fri = FRI::<F, MT>::new(log_n, inv_log_rate, &encoding_scheme);
        let mut transcript = ProverTranscript::new(0);

        // Run a valid FRI proof for the correct polynomial
        fri.commit(&correct_polynomial, &mut transcript).unwrap();
        for _ in challenges.clone() {
            let challenge = transcript.sample_field_vector(1)[0];
            fri.fold(challenge, &mut transcript).unwrap();
        }
        let _output = fri.finalize(&mut transcript).unwrap();
        fri.prove_queries(NUM_QUERIES, &mut transcript).unwrap();

        // Create a merkle commitment for a different, incorrect poylnomial
        let incorrect_polynomial = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let incorrect_polynomial_codeword = encoding_scheme.encode(&incorrect_polynomial);
        let serialized_incorrect_codeword = serialize_field_elements(&incorrect_polynomial_codeword);
        let merkle_input: Vec<&[u8]> = serialized_incorrect_codeword.iter().map(|x| x.as_slice()).collect();
        let mut merkle_tree = MT::new();
        merkle_tree.ingest_data(&merkle_input);
        let invalid_commitment = merkle_tree.compute_root();
    
        // read the correct initial commitment from the transcript
        let mut verifier_transcript = transcript.to_verifier();
        let true_initial_commitment = KeccakDigest(verifier_transcript.read_bytes().try_into().unwrap());

        assert_ne!(true_initial_commitment, invalid_commitment);

        // Read round codeword commitments and the challenges for their folding

        // However, during verification, pass in the invalid commitment instead of the correct 
        // one. This should fail the FRI query verification.
        let mut commitment_digests = vec![invalid_commitment];
        let mut fold_challenges = Vec::new();
        for _ in 0..fri.round_codewords.len() - 1 {
            fold_challenges.push(verifier_transcript.sample_field_vector(1)[0]);
            commitment_digests.push(KeccakDigest(verifier_transcript.read_bytes().try_into().unwrap()));
        }

        // read final FRI oracle from transcript
        let _final_fri_oracle = verifier_transcript.read_field_elm();

        // verify FRI queries read from transcript
        verify_fri_queries(
            &mut verifier_transcript, 
            &commitment_digests, 
            &fold_challenges, 
            NUM_QUERIES, 
            fri.log_n,
            &fri.encoding_scheme,
        );
    }

    #[test]
    fn test_fri_composable() {
        let mut rng = StdRng::seed_from_u64(0);
        let log_n = 5;
        let inv_log_rate = 2;
        let n = 1 << log_n;

        // setup input and challenges
        let polynomial = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let challenges = (0..log_n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // setup protocol
        let encoding_scheme = RandomFoldableCode::new(log_n, inv_log_rate, &mut rng);
        let mut fri = FRI::<F, MT>::new(log_n, inv_log_rate, &encoding_scheme);
        let mut transcript = ProverTranscript::new(0);

        // FRI commit phase
        fri.commit(&polynomial, &mut transcript).unwrap();
        for _ in challenges.clone() {

            let challenge = transcript.sample_field_vector(1)[0];
            fri.fold(challenge, &mut transcript).unwrap();
        }
        let _output = fri.finalize(&mut transcript).unwrap();

        fri.prove_queries(NUM_QUERIES, &mut transcript).unwrap();

        //  FRI query phase
        let mut verifier_transcript = transcript.to_verifier();

        verify_fri_non_interactive(&mut verifier_transcript, &fri, NUM_QUERIES);
    }

    #[test]
    fn test_fri_output_is_mle_evaluation() {
        let mut rng = StdRng::seed_from_u64(0);
        let log_n = 5;
        let inv_log_rate = 2;
        let n = 1 << log_n;

        let mle = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // init FRI prover
        let encoding_scheme = RandomFoldableCode::new(log_n, inv_log_rate, &mut rng);
        let mut fri = FRI::<F, MT>::new(log_n, inv_log_rate, &encoding_scheme);

        let mut transcript = ProverTranscript::new(0);
        
        // run FRI protocol
        fri.commit(&mle, &mut transcript).unwrap();
        for _ in 0..log_n {
            let challenge = transcript.sample_field_vector(1)[0];
            fri.fold(challenge, &mut transcript).unwrap();
        }
        let final_fri_oracle = fri.finalize(&mut transcript).unwrap();

        // Manual evaluation
        let mle_evaluation =
            manual_encoded_fri_eval(&mle, &fri.fold_challenges, log_n, inv_log_rate, &mut rng);

        // Check that the folded MLE is the same as the FRI output
        assert_eq!(final_fri_oracle, mle_evaluation);
    }
}
