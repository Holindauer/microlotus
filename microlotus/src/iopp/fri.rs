use crate::{
    field::field::Field,
    core::{utils::{interpolate2, fold_codeword_high_to_low, serialize_field_elements, Error}, transcript::{ProverTranscript, VerifierTranscript}},
    iopp::{random_foldable_code::RandomFoldableCode, merkle_tree::{MerkleTree, InclusionProof, KeccakDigest, MerkleTreeKeccak}},
    profile,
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
    pub folding_arities: Vec<usize>,
    pub next_commit_at: usize, 
    pub arity_cursor: usize,
    _phantom: PhantomData<MT>,
}

impl<'a, F: Field, MT: MerkleTree> FRI<'a, F, MT> {
    /// If no foldingn arities are provided, it is assumed the default arity is 1 across rounds
    pub fn new(
        log_n: usize,  
        inv_log_rate: usize,  
        folding_arities: Option<Vec<usize>>,
        encoding_scheme: &'a RandomFoldableCode<F>
    ) -> Self {
        profile!("FRI::new");

        let folding_arities = folding_arities.unwrap_or(vec![1; log_n]);

        let sum_arities = folding_arities.iter().sum::<usize>();
        debug_assert!(sum_arities == log_n);

        let next_commit_at = folding_arities.get(0).copied().unwrap_or(0);
        let arity_cursor = 0;

        Self {
            log_n,
            inv_log_rate,
            encoding_scheme,
            round_codewords: Vec::new(),
            merkle_trees: Vec::new(),
            round: 0,
            fold_challenges: Vec::new(),
            folding_arities,
            next_commit_at,
            arity_cursor,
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
        fold_codeword_high_to_low(&mut round_codeword, challenge, &self.encoding_scheme, self.round, self.log_n);
        self.round += 1;

        // Determine if this round reqires a merkle commitment based on the folding arities
        let mut is_commit_round = false;
        if self.round == self.next_commit_at {
            is_commit_round = true;
            self.arity_cursor += 1;
            if let Some(&next_a) = self.folding_arities.get(self.arity_cursor) {
                self.next_commit_at += next_a;
            }
        }

        // commit to round codeword if this is a commit round
        if is_commit_round {
            let mut merkle_tree = MT::new();
            commit_codeword(&round_codeword, transcript, &mut merkle_tree)?;
            self.merkle_trees.push(merkle_tree);
        }

        // save round codeword for query phase
        self.round_codewords.push(round_codeword);

        Ok(())
    }

    fn prove_queries(&mut self, num_queries: usize, transcript: &mut ProverTranscript<F>) -> Result<(), Error> { 
        profile!("FRI::prove_queries");

        for _ in 0..num_queries {
            profile!("proving single fri query");

            let initial_folding_arity = *self.folding_arities.get(0).unwrap_or(&1);

            // Sample challenge index from transcript
            let mut challenge_idx = transcript.sample_usize() % (self.round_codewords[0].len() >> initial_folding_arity);

            let mut codeword_idx = 0; 
            let mut round_idx = 0;
            let mut commit_round = 0;
            
            for &arity_i in self.folding_arities.iter() {

                // retrieve current and next codeword
                let codeword_curr = &self.round_codewords[codeword_idx];
                let codeword_next = &self.round_codewords[codeword_idx + arity_i];

                let codeword_curr_len = codeword_curr.len();

                // Update challenge index to new round
                challenge_idx = challenge_idx % (codeword_curr_len >> arity_i);

                // determine all indices/points necessary for the current arity
                // the verifier will need to read and fold these points and verify that after 
                // arity_i folds, the interpolated value matches the inclusion proof
                let interp_indices = determine_interp_indices(challenge_idx, codeword_curr_len, arity_i);
                let mut interp_vals = Vec::with_capacity(interp_indices.len());
                for &k in &interp_indices { 
                    interp_vals.push(codeword_curr[k]); 
                }

                // write vals need for interpolation on verifier side 
                transcript.write_field_vec(&interp_vals);

                // write Merkle proofs (per index; replace with batched coset proof if available)
                // merkle_trees[commit_round] is the commitment for the codeword at codeword_idx
                for &k in &interp_indices {
                    transcript.write_bytes(&self.merkle_trees[commit_round].inclusion_proof_by_index(k).to_bytes());
                }

                // fold those points
                let challenges_i = &self.fold_challenges[round_idx .. round_idx + arity_i];
                let interpolated_val = interp_from_challenge_points(
                    interp_vals,
                    &interp_indices,
                    arity_i,
                    round_idx,
                    self.log_n,
                    self.encoding_scheme.log_rate,
                    self.encoding_scheme,
                    challenges_i,
                );

                // retrieve the actual value at the challenge idx which should match the interpolated value
                let v_next = codeword_next[challenge_idx];
                transcript.write_field_elm(v_next);
                transcript.write_bytes(&self.merkle_trees[commit_round + 1].inclusion_proof_by_index(challenge_idx).to_bytes());
                debug_assert_eq!(interpolated_val, v_next);

                // advance indices to next round
                codeword_idx += arity_i;
                round_idx += arity_i;
                commit_round += 1;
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
    folding_arities: &[usize],
    encoding_scheme: &RandomFoldableCode<F>,
) {
    profile!("verify_fri_queries");

    let initial_codeword_len = 1 << (log_n + encoding_scheme.log_rate);

    for _ in 0..num_queries {
        let initial_folding_arity = *folding_arities.get(0).unwrap_or(&1);
        
        // Sample challenge index from transcript
        let mut challenge_idx = transcript.sample_usize() % (initial_codeword_len >> initial_folding_arity);

        let mut round_idx = 0;
        let mut commit_round = 0;
        
        for &arity_i in folding_arities.iter() {
            let codeword_curr_len = initial_codeword_len >> round_idx;

            // Update challenge index to new round
            challenge_idx = challenge_idx % (codeword_curr_len >> arity_i);

            // determine all indices/points necessary for the current arity
            // the verifier will need to read and fold these points and verify that after 
            // arity_i folds, the interpolated value matches the inclusion proof
            let interp_indices = determine_interp_indices(challenge_idx, codeword_curr_len, arity_i);
            let interp_vals = transcript.read_field_vec();
            debug_assert_eq!(interp_vals.len(), 1usize << arity_i);

            // verify inclusion proofs for each index under commitment_digests[commit_round]
            // (commitment_digests[0] is initial, commitment_digests[i] is after commit round i-1)
            for j in 0..interp_indices.len() {
                let proof = InclusionProof::from_bytes(&transcript.read_bytes());
                assert!(MerkleTreeKeccak::verify_inclusion_proof(
                    &interp_vals[j].to_bytes(),
                    &proof,
                    &commitment_digests[commit_round],
                ));
            }

            // fold those points
            let challenges_i = &fold_challenges[round_idx .. round_idx + arity_i];
            let interpolated_val = interp_from_challenge_points(
                interp_vals,
                &interp_indices,
                arity_i,
                round_idx,
                log_n,
                encoding_scheme.log_rate,
                encoding_scheme,
                challenges_i,
            );

            // retrieve the actual value at the challenge idx which should match the interpolated value
            let v_next = transcript.read_field_elm();
            let next_proof = InclusionProof::from_bytes(&transcript.read_bytes());
            assert!(MerkleTreeKeccak::verify_inclusion_proof(
                &v_next.to_bytes(),
                &next_proof,
                &commitment_digests[commit_round + 1],
            ));
            assert_eq!(interpolated_val, v_next);

            // advance indices to next round
            round_idx += arity_i;
            commit_round += 1;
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
    // We have one commitment per commit round (initial + one per folding_arity entry)
    // The prover writes: initial commit, then for each folding_arity: a_i challenges, then 1 commitment
    let mut commitment_digests = vec![initial_commit];
    let mut fold_challenges = Vec::new();
    
    // Read challenges and commitments in the same order as the prover writes them
    // For each folding_arity, read a_i challenges, then read the commitment for that commit round
    for &a_i in &fri.folding_arities {
        // Read a_i challenges for this commit round
        for _ in 0..a_i {
            fold_challenges.push(transcript.sample_field_elm());
        }
        // Read the commitment for this commit round (written after the last fold of the round)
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
        &fri.folding_arities,
        &fri.encoding_scheme,
    );
}

fn determine_interp_indices(idx: usize, n_i: usize, arity_i: usize) -> Vec<usize> {
    profile!("determine_interp_indices");

    let m = 1usize << arity_i;
    let mut out = Vec::with_capacity(m);
    for mask in 0..m {
        let mut off = 0usize;
        for t in 0..arity_i {
            let bit = (mask >> t) & 1;
            off += bit * (n_i >> (t + 1));
        }
        let computed_idx = idx + off;
        debug_assert!(computed_idx < n_i);
        out.push(computed_idx);
    }
    out
}

fn interp_from_challenge_points<F: Field>(
    mut vals: Vec<F>,
    block_idxs: &[usize],
    arity_i: usize,
    round_idx_start: usize,
    log_n: usize,
    log_rate: usize,
    encoding_scheme: &RandomFoldableCode<F>,
    challenges_over_arity_rounds: &[F],
) -> F {
    debug_assert_eq!(vals.len(), 1usize << arity_i);
    debug_assert_eq!(block_idxs.len(), vals.len());
    debug_assert_eq!(challenges_over_arity_rounds.len(), arity_i);

    for t in 0..arity_i {
        let r = round_idx_start + t;
        let stage_idx = log_rate + (log_n - 1 - r);

        for mask in 0..(1usize << arity_i) {
            if ((mask >> t) & 1) == 0 {
                let lo_pos = mask;
                let hi_pos = mask | (1usize << t);

                let lo_idx = block_idxs[lo_pos];
                let rfc = encoding_scheme.get_level_elm(stage_idx, lo_idx);

                let lo = vals[lo_pos];
                let hi = vals[hi_pos];
                vals[lo_pos] = interpolate2(&[(rfc, lo), (-rfc, hi)], challenges_over_arity_rounds[t]);
            }
        }
    }
    vals[0]
}

pub fn manual_encoded_fri_eval<F: Field>(
    mle: &[F],
    challenges: &[F],
    log_n: usize,
    inv_log_rate: usize,
    rfc_seed: u64,
) -> F {
    let scheme = RandomFoldableCode::new(log_n, inv_log_rate, rfc_seed);
    let mut cw = scheme.encode(mle);

    for (rnd, &r) in challenges.iter().enumerate() {
        let stage_idx = inv_log_rate + (log_n - 1 - rnd);
        let level = scheme.get_full_level(stage_idx);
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
    use crate::{field::baby_bear::BabyBearField, iopp::merkle_tree::MerkleTreeKeccak};
    use rand::{rngs::StdRng, SeedableRng};

    type F = BabyBearField;
    type MT = MerkleTreeKeccak;
    const NUM_QUERIES: usize = 20;
    const RFC_SEED: u64 = 0;

    fn run_fri_composable(log_n: usize, folding_arities: Vec<usize>) {
        let mut rng = StdRng::seed_from_u64(0);
        let inv_log_rate = 2;
        let n = 1 << log_n;

        // setup input and challenges
        let polynomial = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // setup protocol
        let encoding_scheme = RandomFoldableCode::new(log_n, inv_log_rate, RFC_SEED);
        let mut fri = FRI::<F, MT>::new(log_n, inv_log_rate, Some(folding_arities.clone()), &encoding_scheme);
        let mut transcript = ProverTranscript::new(0);

        // FRI commit phase
        fri.commit(&polynomial, &mut transcript).unwrap();

        // Fold according to folding_arities pattern
        // The fold function internally determines commit rounds based on folding_arities
        for &a_i in &folding_arities {
            for _arity_idx in 0..a_i {
            let challenge = transcript.sample_field_elm();
            fri.fold(challenge, &mut transcript).unwrap();
            }
        }
        let _output = fri.finalize(&mut transcript).unwrap();

        fri.prove_queries(NUM_QUERIES, &mut transcript).unwrap();

        //  FRI query phase
        let mut verifier_transcript = transcript.to_verifier();

        verify_fri_non_interactive(&mut verifier_transcript, &fri, NUM_QUERIES);
    }

    #[test]
    fn test_fri_composable_arity_all_ones() {
        let (log_n, folding_arities) = (5, vec![1, 1, 1, 1, 1]);
        run_fri_composable(log_n, folding_arities);
    }

    #[test]
    fn test_fri_composable_arity_2_2_1() {
        let (log_n, folding_arities) = (5, vec![2, 2, 1]);
        run_fri_composable(log_n, folding_arities);
    }

    #[test]
    fn test_fri_composable_arity_2_1_2() {
        let (log_n, folding_arities) = (5, vec![2, 1, 2]);
        run_fri_composable(log_n, folding_arities);
    }

    #[test]
    fn test_fri_composable_arity_1_4() {
        let (log_n, folding_arities) = (5, vec![1, 4]);
        run_fri_composable(log_n, folding_arities);
    }

    #[test]
    fn test_fri_output_is_mle_evaluation() {
        let mut rng = StdRng::seed_from_u64(0);
        let log_n = 5;
        let inv_log_rate = 2;
        let n = 1 << log_n;

        let folding_arities = vec![1, 1, 1, 1, 1];

        let mle = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // init FRI prover
        let encoding_scheme = RandomFoldableCode::new(log_n, inv_log_rate, RFC_SEED);
        let mut fri = FRI::<F, MT>::new(log_n, inv_log_rate, Some(folding_arities.clone()), &encoding_scheme);

        let mut transcript = ProverTranscript::new(0);
        
        // run FRI protocol
        fri.commit(&mle, &mut transcript).unwrap();
        
        // Fold according to folding_arities pattern
        // The fold function internally determines commit rounds based on folding_arities
        for &a_i in &folding_arities {
            for _arity_idx in 0..a_i {
            let challenge = transcript.sample_field_elm();
            fri.fold(challenge, &mut transcript).unwrap();
            }
        }
        let final_fri_oracle = fri.finalize(&mut transcript).unwrap();

        // Manual evaluation
        let mle_evaluation =
            manual_encoded_fri_eval(&mle, &fri.fold_challenges, log_n, inv_log_rate, RFC_SEED);

        // Check that the folded MLE is the same as the FRI output
        assert_eq!(final_fri_oracle, mle_evaluation);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_incorrect_commitment_fails() {
        let mut rng = StdRng::seed_from_u64(0);
        let log_n = 5;
        let inv_log_rate = 2;
        let n = 1 << log_n;

        let folding_arities = vec![1, 1, 1, 1, 1];

        // setup input and challenges
        let correct_polynomial = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // setup protocol
        let encoding_scheme = RandomFoldableCode::new(log_n, inv_log_rate, RFC_SEED);
        let mut fri = FRI::<F, MT>::new(log_n, inv_log_rate, Some(folding_arities.clone()), &encoding_scheme);
        let mut transcript = ProverTranscript::new(0);

        // Run a valid FRI proof for the correct polynomial
        fri.commit(&correct_polynomial, &mut transcript).unwrap();
        
        // Fold according to folding_arities pattern
        // The fold function internally determines commit rounds based on folding_arities
        for &a_i in &folding_arities {
            for _arity_idx in 0..a_i {
            let challenge = transcript.sample_field_elm();
            fri.fold(challenge, &mut transcript).unwrap();
            }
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
        
        // Read challenges and commitments in the same order as the prover writes them
        // For each folding_arity, read a_i challenges, then read the commitment for that commit round
        for &a_i in &fri.folding_arities {
            // Read a_i challenges for this commit round
            for _ in 0..a_i {
            fold_challenges.push(verifier_transcript.sample_field_elm());
            }
            // Read the commitment for this commit round (written after the last fold of the round)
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
            &fri.folding_arities,
            &fri.encoding_scheme,
        );
    }
}
