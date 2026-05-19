use crate::{
    core::{
        transcript::{ProverTranscript, VerifierTranscript},
        utils::{Error, serialize_field_elements},
    },
    field::field::Field,
    iopp::{
        merkle_tree::{KeccakDigest, MerkleTree, MerkleTreeKeccak, MultiInclusionProof},
        rfc_prebuilt_table::{RandomFoldableCode, interpolate2_with_weight},
    },
    profile,
};

pub const DEFAULT_ORACLE_SKIP: usize = 1;

pub trait FRIProver<F: Field, MT: MerkleTree> {
    fn commit(
        &mut self,
        polynomial: &[F],
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;

    fn accept_commitment(
        &mut self,
        commitment: (Vec<u8>, Vec<F>, MT),
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;

    fn fold(
        &mut self,
        challenge: F,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;

    fn prove_queries(
        &mut self,
        num_queries: usize,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error>;

    fn finalize(&self, transcript: &mut ProverTranscript<F>) -> Result<F, Error>;
}

/// FRI prover for polynomials over a field F
#[derive(Clone, Debug)]
pub struct FRI<F: Field, MT: MerkleTree> {
    pub log_n: usize,
    pub inv_log_rate: usize,
    pub round_codewords: Vec<Vec<F>>,
    pub merkle_trees: Vec<MT>,
    pub round: usize,
    pub fold_challenges: Vec<F>,
    pub oracle_skipping_arities: Vec<usize>,
    pub next_commit_at: usize,
    pub arity_cursor: usize,
}

impl<F: Field, MT: MerkleTree> FRI<F, MT> {
    pub fn new(log_n: usize, inv_log_rate: usize, target_oracle_skip_arity: usize) -> Self {
        profile!("FRI::new");

        let oracle_skipping_arities =
            oracle_skip_by_target_increment(log_n, target_oracle_skip_arity).unwrap();

        let sum_arities = oracle_skipping_arities.iter().sum::<usize>();
        debug_assert!(sum_arities == log_n);

        let next_commit_at = oracle_skipping_arities.get(0).copied().unwrap_or(0);
        let arity_cursor = 0;

        Self {
            log_n,
            inv_log_rate,
            round_codewords: Vec::new(),
            merkle_trees: Vec::new(),
            round: 0,
            fold_challenges: Vec::new(),
            oracle_skipping_arities,
            next_commit_at,
            arity_cursor,
        }
    }
}

#[inline(always)]
pub fn compute_merkle_commitment<F: Field, MT: MerkleTree>(
    codeword: &[F],
    merkle_tree: &mut MT,
) -> Result<Vec<u8>, Error> {
    profile!("FRI::compute_merkle_commitment");

    let serialized_codeword = serialize_field_elements(codeword);
    let merkle_input: Vec<&[u8]> = serialized_codeword.iter().map(|x| x.as_slice()).collect();

    merkle_tree.ingest_data(&merkle_input);

    let root = merkle_tree.compute_root();
    let root_bytes = merkle_tree.digest_to_bytes(&root);

    Ok(root_bytes)
}

// Make a merkle commitment to one codeword. Independent of round.
pub fn commit_codeword<F: Field, MT: MerkleTree>(
    codeword: &[F],
    transcript: &mut ProverTranscript<F>,
    merkle_tree: &mut MT,
) -> Result<(), Error> {
    profile!("commit_codeword");

    transcript.write_bytes(&compute_merkle_commitment(codeword, merkle_tree)?);
    Ok(())
}

impl<'a, F: Field, MT: MerkleTree> FRIProver<F, MT> for FRI<F, MT> {
    fn commit(
        &mut self,
        polynomial: &[F],
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error> {
        profile!("FRI::commit");

        // encode polynomial, save for later folding
        assert!(polynomial.len() == 1 << self.log_n);
        let round_codeword = encoding_scheme.encode(polynomial);

        // commit to initial codeword
        let mut merkle_tree = MT::new();
        commit_codeword(&round_codeword, transcript, &mut merkle_tree)?;
        self.merkle_trees.push(merkle_tree);

        // save round codeword for later query proving
        self.round_codewords.push(round_codeword);

        Ok(())
    }

    fn accept_commitment(
        &mut self,
        commitment: (Vec<u8>, Vec<F>, MT),
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error> {
        let (root_bytes, codeword, merkle_tree) = commitment;

        transcript.write_bytes(&root_bytes);
        self.merkle_trees.push(merkle_tree);
        self.round_codewords.push(codeword);

        Ok(())
    }

    fn fold(
        &mut self,
        challenge: F,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error> {
        profile!("FRI::fold");

        self.fold_challenges.push(challenge);

        // fold challenge into codeword
        let mut round_codeword = self
            .round_codewords
            .last()
            .expect("codeword not found")
            .to_vec();
        fold_codeword_high_to_low(
            &mut round_codeword,
            challenge,
            encoding_scheme,
            self.round,
            self.log_n,
        );
        self.round += 1;

        // Determine if this round reqires a merkle commitment based on the oracle skipping arities
        let mut is_commit_round = false;
        if self.round == self.next_commit_at {
            is_commit_round = true;
            self.arity_cursor += 1;
            if let Some(&next_a) = self.oracle_skipping_arities.get(self.arity_cursor) {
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

    fn prove_queries(
        &mut self,
        num_queries: usize,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
    ) -> Result<(), Error> {
        profile!("FRI::prove_queries");

        // initialize multi inclusion proofs for each codeword
        let mut multi_inclusion_proofs = (0..self.round_codewords.len())
            .map(|_| MultiInclusionProof::<MT>::new())
            .collect::<Vec<_>>();

        for _ in 0..num_queries {
            profile!("proving single fri query");

            // Sample challenge index from transcript
            let mut challenge_idx = transcript.sample_usize();

            let mut codeword_idx = 0;
            let mut round_idx = 0;
            let mut commit_round = 0;

            for &arity_i in self.oracle_skipping_arities.iter() {
                // retrieve current and next codeword
                let codeword_curr = &self.round_codewords[codeword_idx];
                let codeword_next = &self.round_codewords[codeword_idx + arity_i];

                let codeword_curr_len = codeword_curr.len();

                // Update challenge index to new round
                challenge_idx = challenge_idx % (codeword_curr_len >> arity_i);

                // determine all indices/points necessary for the current arity
                // the verifier will need to read and fold these points and verify that after
                // arity_i folds, the interpolated value matches the inclusion proof
                let interp_indices =
                    determine_interp_indices(challenge_idx, codeword_curr_len, arity_i);
                let mut interp_vals = Vec::with_capacity(interp_indices.len());
                for &k in &interp_indices {
                    interp_vals.push(codeword_curr[k]);
                }

                // write vals need for interpolation on verifier side
                transcript.write_field_vec(&interp_vals);

                // write Merkle proofs (per index; replace with batched coset proof if available)
                // merkle_trees[commit_round] is the commitment for the codeword at codeword_idx
                for &k in &interp_indices {
                    multi_inclusion_proofs[commit_round].append_proof_by_index(
                        &mut self.merkle_trees[commit_round],
                        k,
                        transcript,
                    );
                }

                // fold those points
                let challenges_i = &self.fold_challenges[round_idx..round_idx + arity_i];
                let interpolated_val = interp_from_challenge_points(
                    interp_vals,
                    &interp_indices,
                    arity_i,
                    round_idx,
                    self.log_n,
                    encoding_scheme.log_rate,
                    encoding_scheme,
                    challenges_i,
                    codeword_curr_len,
                );

                // retrieve the actual value at the challenge idx which should match the interpolated value
                let v_next = codeword_next[challenge_idx];
                transcript.write_field_elm(v_next);
                multi_inclusion_proofs[commit_round + 1].append_proof_by_index(
                    &mut self.merkle_trees[commit_round + 1],
                    challenge_idx,
                    transcript,
                );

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
    oracle_skipping_arities: &[usize],
    encoding_scheme: &RandomFoldableCode<F>,
) {
    profile!("verify_fri_queries");

    let initial_codeword_len = 1 << (log_n + encoding_scheme.log_rate);

    // init multi inclusion proofs for each round codeword
    let mut multi_inclusion_proofs: Vec<MultiInclusionProof<MerkleTreeKeccak>> = (0
        ..commitment_digests.len())
        .map(|_| MultiInclusionProof::<MerkleTreeKeccak>::new())
        .collect::<Vec<_>>();

    // Collect data and indices for each commit round for verification
    let mut leaf_data_by_round: Vec<Vec<Vec<u8>>> = vec![Vec::new(); commitment_digests.len()];
    let mut leaf_idx_by_round: Vec<Vec<usize>> = vec![Vec::new(); commitment_digests.len()];

    for _ in 0..num_queries {
        // Sample challenge index from transcript
        let mut challenge_idx = transcript.sample_usize();

        let mut round_idx = 0;
        let mut commit_round = 0;

        for &arity_i in oracle_skipping_arities.iter() {
            let codeword_curr_len = initial_codeword_len >> round_idx;

            // Update challenge index to new round
            challenge_idx = challenge_idx % (codeword_curr_len >> arity_i);

            // determine all indices/points necessary for the current arity
            // the verifier will need to read and fold these points and verify that after
            // arity_i folds, the interpolated value matches the inclusion proof
            let interp_indices =
                determine_interp_indices(challenge_idx, codeword_curr_len, arity_i);
            let interp_vals = transcript.read_field_vec();
            debug_assert_eq!(interp_vals.len(), 1usize << arity_i);

            // verify inclusion proofs for each index under commitment_digests[commit_round]
            // (commitment_digests[0] is initial, commitment_digests[i] is after commit round i-1)
            for j in 0..interp_indices.len() {
                // Read the multi-proof data from transcript
                multi_inclusion_proofs[commit_round].read_next(interp_indices[j], transcript);

                // Collect data and indices for later verification
                leaf_data_by_round[commit_round].push(interp_vals[j].to_bytes());
                leaf_idx_by_round[commit_round].push(interp_indices[j]);
            }

            // fold those points
            let challenges_i = &fold_challenges[round_idx..round_idx + arity_i];
            let interpolated_val = interp_from_challenge_points(
                interp_vals,
                &interp_indices,
                arity_i,
                round_idx,
                log_n,
                encoding_scheme.log_rate,
                encoding_scheme,
                challenges_i,
                codeword_curr_len,
            );

            // retrieve the actual value at the challenge idx which should match the interpolated value
            let v_next = transcript.read_field_elm();
            // Read the multi-proof data from transcript
            multi_inclusion_proofs[commit_round + 1].read_next(challenge_idx, transcript);

            // Collect data and indices for later verification
            leaf_data_by_round[commit_round + 1].push(v_next.to_bytes());
            leaf_idx_by_round[commit_round + 1].push(challenge_idx);

            assert_eq!(interpolated_val, v_next);

            // advance indices to next round
            round_idx += arity_i;
            commit_round += 1;
        }
    }

    // Verify all multi inclusion proofs for each commit round
    for commit_round in 0..commitment_digests.len() {
        if !leaf_data_by_round[commit_round].is_empty() {
            MultiInclusionProof::<MerkleTreeKeccak>::verify_proof(
                &multi_inclusion_proofs[commit_round],
                &commitment_digests[commit_round],
                &leaf_data_by_round[commit_round],
                &leaf_idx_by_round[commit_round],
            );
        }
    }
}

pub fn verify_fri_non_interactive<F: Field>(
    transcript: &mut VerifierTranscript<F>,
    fri: &FRI<F, MerkleTreeKeccak>,
    encoding_scheme: &RandomFoldableCode<F>,
    num_queries: usize,
) {
    profile!("verify_fri_non_interactive");

    // read overall merkle commitment to the overall codeword
    let initial_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());

    // Read round codeword commitments and the challenges for their folding
    // We have one commitment per commit round (initial + one per oracle skipping arity entry)
    // The prover writes: initial commit, then for each oracle skipping arity: a_i challenges, then 1 commitment
    let mut commitment_digests = vec![initial_commit];
    let mut fold_challenges = Vec::new();

    // Read challenges and commitments in the same order as the prover writes them
    // For each oracle skipping arity, read a_i challenges, then read the commitment for that commit round
    for &a_i in &fri.oracle_skipping_arities {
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
        &fri.oracle_skipping_arities,
        &encoding_scheme,
    );
}

pub fn determine_interp_indices(idx: usize, n_i: usize, arity_i: usize) -> Vec<usize> {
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

pub fn interp_from_challenge_points<F: Field>(
    mut vals: Vec<F>,
    block_idxs: &[usize],
    arity_i: usize,
    round_idx_start: usize,
    log_n: usize,
    log_rate: usize,
    encoding_scheme: &RandomFoldableCode<F>,
    challenges_over_arity_rounds: &[F],
    codeword_curr_len: usize,
) -> F {
    debug_assert_eq!(vals.len(), 1usize << arity_i);
    debug_assert_eq!(block_idxs.len(), vals.len());
    debug_assert_eq!(challenges_over_arity_rounds.len(), arity_i);

    for t in 0..arity_i {
        let r = round_idx_start + t;
        let stage_idx = log_rate + (log_n - 1 - r);

        // Compute the current round's low-half size
        let curr_half = codeword_curr_len >> (t + 1);

        for mask in 0..(1usize << arity_i) {
            if ((mask >> t) & 1) == 0 {
                let lo_pos = mask;
                let hi_pos = mask | (1usize << t);

                // Project to the current round's low-half index
                let i = block_idxs[lo_pos] % curr_half;
                let (r, w) = encoding_scheme.get_level(stage_idx)[i];

                let lo = vals[lo_pos];
                let hi = vals[hi_pos];
                vals[lo_pos] = interpolate2_with_weight(
                    &[(r, lo), (-r, hi)],
                    challenges_over_arity_rounds[t],
                    w,
                );
            }
        }
    }
    vals[0]
}

#[inline(always)]
pub fn fold_codeword_high_to_low<F: Field>(
    values: &mut Vec<F>,
    challenge: F,
    encoding_scheme: &RandomFoldableCode<F>,
    round: usize,
    preimage_log_n: usize, // log n of thepre image of the unfolded codeword
) {
    profile!("FRI::fold_codeword_high_to_low_seq");

    let stage_idx = encoding_scheme.log_rate + (preimage_log_n - 1 - round);

    let level = encoding_scheme.get_level(stage_idx);

    let half = values.len() / 2;

    let (low_half, high_half) = values.split_at_mut(half);

    for i in 0..half {
        let (r, w) = level[i];
        let low_i = low_half[i];
        let high_i = high_half[i];
        low_half[i] = interpolate2_with_weight(&[(r, low_i), (-r, high_i)], challenge, w);
    }

    // Deallocate the upper half
    values.truncate(half);
}

pub fn manual_encoded_fri_eval<F: Field>(
    mle: &[F],
    challenges: &[F],
    log_n: usize,
    inv_log_rate: usize,
    encoding_scheme: &RandomFoldableCode<F>,
) -> F {
    // let scheme = RandomFoldableCode::new(inv_log_rate, rfc_seed);
    let mut cw = encoding_scheme.encode(mle);

    for (rnd, &r) in challenges.iter().enumerate() {
        let stage_idx = inv_log_rate + (log_n - 1 - rnd);

        let level = encoding_scheme.get_level(stage_idx);

        let half = cw.len() / 2;
        assert_eq!(level.len(), half);

        let mut new_cw = Vec::with_capacity(half);
        for i in 0..half {
            let (r_level, w) = level[i];
            let interp =
                interpolate2_with_weight(&[(r_level, cw[i]), (-r_level, cw[i + half])], r, w);
            new_cw.push(interp);
        }
        cw = new_cw;
    }

    assert_eq!(cw.len(), 1 << inv_log_rate);
    assert!(cw.iter().all(|&x| x == cw[0]));
    cw[0]
}

/// returns a vector of usize that sums to target_sum, incremented by target_increment
/// until additional increments would overflow target_sum. In the case of an overflow,
/// the remainder target_sum is added to the last element of the vector to reach the
/// target sum.
pub fn oracle_skip_by_target_increment(
    target_sum: usize,
    target_increment: usize,
) -> Option<Vec<usize>> {
    debug_assert!(target_increment >= 1);

    // no rounds
    if target_sum == 0 {
        return Some(vec![]);
    }

    debug_assert!(target_increment <= target_sum);

    let remainder = target_sum % target_increment;
    let quotient = target_sum / target_increment;

    let mut result = vec![];
    for _ in 0..quotient {
        result.push(target_increment);
    }
    if remainder > 0 {
        result.push(remainder);
    }

    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{field::baby_bear::BabyBearField, iopp::merkle_tree::MerkleTreeKeccak};
    use rand::{SeedableRng, rngs::StdRng};

    type F = BabyBearField;
    type MT = MerkleTreeKeccak;
    const NUM_QUERIES: usize = 20;
    const LOG_N: usize = 5;

    fn run_fri_composable(log_n: usize, target_oracle_skip_arity: usize) {
        let mut rng = StdRng::seed_from_u64(0);
        let inv_log_rate = 2;
        let n = 1 << log_n;

        // setup input and challenges
        let polynomial = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // setup protocol
        let encoding_scheme = RandomFoldableCode::new(log_n, inv_log_rate, &mut rng);

        let mut fri = FRI::<F, MT>::new(log_n, inv_log_rate, target_oracle_skip_arity);

        let oracle_skipping_arities = fri.oracle_skipping_arities.clone();
        let mut transcript = ProverTranscript::new();

        // FRI commit phase
        fri.commit(&polynomial, &encoding_scheme, &mut transcript)
            .unwrap();

        // Fold according to oracle_skipping_arities pattern
        // The fold function internally determines commit rounds based on oracle_skipping_arities
        for &a_i in &oracle_skipping_arities {
            for _arity_idx in 0..a_i {
                let challenge = transcript.sample_field_elm();
                fri.fold(challenge, &encoding_scheme, &mut transcript)
                    .unwrap();
            }
        }
        let _output = fri.finalize(&mut transcript).unwrap();

        fri.prove_queries(NUM_QUERIES, &encoding_scheme, &mut transcript)
            .unwrap();

        //  FRI query phase
        let mut verifier_transcript = transcript.to_verifier();

        verify_fri_non_interactive(
            &mut verifier_transcript,
            &fri,
            &encoding_scheme,
            NUM_QUERIES,
        );
    }

    #[test]
    fn test_fri_composable_oracle_skip_arity_default() {
        run_fri_composable(LOG_N, DEFAULT_ORACLE_SKIP);
    }

    #[test]
    fn test_fri_composable_oracle_skip_arity_1() {
        run_fri_composable(LOG_N, 1);
    }

    #[test]
    fn test_fri_composable_oracle_skip_arity_2() {
        run_fri_composable(LOG_N, 2);
    }

    #[test]
    fn test_fri_composable_oracle_skip_arity_3() {
        run_fri_composable(LOG_N, 3);
    }

    #[test]
    fn test_fri_composable_oracle_skip_arity_4() {
        run_fri_composable(LOG_N, 4);
    }

    #[test]
    fn test_fri_output_is_mle_evaluation() {
        let mut rng = StdRng::seed_from_u64(0);
        let inv_log_rate = 2;
        let n = 1 << LOG_N;

        let oracle_skipping_arities =
            oracle_skip_by_target_increment(LOG_N, DEFAULT_ORACLE_SKIP).unwrap();

        let mle = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // init FRI prover
        let encoding_scheme = RandomFoldableCode::new(LOG_N, inv_log_rate, &mut rng);
        let mut fri = FRI::<F, MT>::new(LOG_N, inv_log_rate, 1);

        let mut transcript = ProverTranscript::new();

        // run FRI protocol
        fri.commit(&mle, &encoding_scheme, &mut transcript).unwrap();

        // Fold according to oracle_skipping_arities pattern
        // The fold function internally determines commit rounds based on oracle_skipping_arities
        for &a_i in &oracle_skipping_arities {
            for _arity_idx in 0..a_i {
                let challenge = transcript.sample_field_elm();
                fri.fold(challenge, &encoding_scheme, &mut transcript)
                    .unwrap();
            }
        }
        let final_fri_oracle = fri.finalize(&mut transcript).unwrap();

        // Manual evaluation
        let mle_evaluation = manual_encoded_fri_eval(
            &mle,
            &fri.fold_challenges,
            LOG_N,
            inv_log_rate,
            &encoding_scheme,
        );

        // Check that the folded MLE is the same as the FRI output
        assert_eq!(final_fri_oracle, mle_evaluation);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_incorrect_commitment_fails() {
        let mut rng = StdRng::seed_from_u64(0);
        let inv_log_rate = 2;
        let n = 1 << LOG_N;

        // setup input and challenges
        let correct_polynomial = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        // setup protocol
        let encoding_scheme = RandomFoldableCode::new(LOG_N, inv_log_rate, &mut rng);
        let mut fri = FRI::<F, MT>::new(LOG_N, inv_log_rate, DEFAULT_ORACLE_SKIP);
        let oracle_skipping_arities = fri.oracle_skipping_arities.clone();
        let mut transcript = ProverTranscript::new();

        // Run a valid FRI proof for the correct polynomial
        fri.commit(&correct_polynomial, &encoding_scheme, &mut transcript)
            .unwrap();

        // Fold according to oracle_skipping_arities pattern
        // The fold function internally determines commit rounds based on oracle_skipping_arities
        for &a_i in &oracle_skipping_arities {
            for _arity_idx in 0..a_i {
                let challenge = transcript.sample_field_elm();
                fri.fold(challenge, &encoding_scheme, &mut transcript)
                    .unwrap();
            }
        }
        let _output = fri.finalize(&mut transcript).unwrap();
        fri.prove_queries(NUM_QUERIES, &encoding_scheme, &mut transcript)
            .unwrap();

        // Create a merkle commitment for a different, incorrect poylnomial
        let incorrect_polynomial = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let incorrect_polynomial_codeword = encoding_scheme.encode(&incorrect_polynomial);
        let serialized_incorrect_codeword =
            serialize_field_elements(&incorrect_polynomial_codeword);
        let merkle_input: Vec<&[u8]> = serialized_incorrect_codeword
            .iter()
            .map(|x| x.as_slice())
            .collect();
        let mut merkle_tree = MT::new();
        merkle_tree.ingest_data(&merkle_input);
        let invalid_commitment = merkle_tree.compute_root();

        // read the correct initial commitment from the transcript
        let mut verifier_transcript = transcript.to_verifier();
        let true_initial_commitment =
            KeccakDigest(verifier_transcript.read_bytes().try_into().unwrap());

        assert_ne!(true_initial_commitment, invalid_commitment);

        // Read round codeword commitments and the challenges for their folding

        // However, during verification, pass in the invalid commitment instead of the correct
        // one. This should fail the FRI query verification.
        let mut commitment_digests = vec![invalid_commitment];
        let mut fold_challenges = Vec::new();

        // Read challenges and commitments in the same order as the prover writes them
        // For each oracle skipping arity, read a_i challenges, then read the commitment for that commit round
        for &a_i in &fri.oracle_skipping_arities {
            // Read a_i challenges for this commit round
            for _ in 0..a_i {
                fold_challenges.push(verifier_transcript.sample_field_elm());
            }
            // Read the commitment for this commit round (written after the last fold of the round)
            commitment_digests.push(KeccakDigest(
                verifier_transcript.read_bytes().try_into().unwrap(),
            ));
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
            &fri.oracle_skipping_arities,
            &encoding_scheme,
        );
    }
}
