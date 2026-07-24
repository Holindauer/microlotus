use crate::{
    core::{
        proof::{
            Proof, ProofEncodingField, ProofSizeComponent, field_elements_breakdown,
            proof_component_with_breakdown,
        },
        proof_bytes::{ProofBytes, ProofReader},
        transcript::ProofTranscript,
        utils::{Error, serialize_field_elements},
    },
    field::field::Field,
    iopp::{
        merkle_tree::{MerkleTree, MultiInclusionProof},
        random_foldable_codes::{RandomFoldableCode, interpolate2_with_weight},
    },
    profile,
};

pub const DEFAULT_ORACLE_SKIP: usize = 1;

pub trait FRIProveTrait<F: Field, MT: MerkleTree> {
    fn commit(
        &mut self,
        polynomial: &[F],
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error>;

    fn accept_commitment(
        &mut self,
        commitment: (Vec<u8>, Vec<F>, MT),
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error>;

    fn fold(
        &mut self,
        challenge: F,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error>;

    fn prove_queries(
        &mut self,
        num_queries: usize,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<FRIProof<F, MT>, Error>;

    fn finalize(&self, transcript: &mut ProofTranscript<F>) -> Result<F, Error>;
}

/// FRI prover for polynomials over a field F
#[derive(Clone, Debug)]
pub struct FRIProver<F: Field, MT: MerkleTree> {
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

impl<F: Field, MT: MerkleTree> FRIProver<F, MT> {
    pub fn new(log_n: usize, inv_log_rate: usize, target_oracle_skip_arity: usize) -> Self {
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

impl<'a, F: Field, MT: MerkleTree> FRIProveTrait<F, MT> for FRIProver<F, MT> {
    fn commit(
        &mut self,
        polynomial: &[F],
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error> {
        profile!("FRI::commit");

        // encode polynomial, save for later folding
        assert!(polynomial.len() == 1 << self.log_n);
        let round_codeword = encoding_scheme.encode(polynomial);

        // commit to initial codeword
        let mut merkle_tree = MT::new();
        let root = build_merkle_tree_from_codeword(&round_codeword, &mut merkle_tree)?;
        transcript.absorb_bytes(&root);

        self.merkle_trees.push(merkle_tree);
        self.round_codewords.push(round_codeword);

        Ok(())
    }

    fn accept_commitment(
        &mut self,
        commitment: (Vec<u8>, Vec<F>, MT),
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error> {
        let (root_bytes, codeword, mut merkle_tree) = commitment;

        let computed_root = merkle_tree.compute_root();
        let computed_root_bytes = MT::digest_to_bytes(&computed_root);

        assert_eq!(
            root_bytes, computed_root_bytes,
            "provided commitment root does not match Merkle tree"
        );

        transcript.absorb_bytes(&root_bytes);
        self.merkle_trees.push(merkle_tree);
        self.round_codewords.push(codeword);

        Ok(())
    }

    fn fold(
        &mut self,
        challenge: F,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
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
            let root = build_merkle_tree_from_codeword(&round_codeword, &mut merkle_tree)?;
            transcript.absorb_bytes(&root);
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
        transcript: &mut ProofTranscript<F>,
    ) -> Result<FRIProof<F, MT>, Error> {
        profile!("FRI::prove_queries");

        let final_oracle = self.round_codewords.last().expect("codeword not found")[0];

        let mut multi_inclusion_proofs = (0..self.merkle_trees.len())
            .map(|_| MultiInclusionProof::<MT>::new())
            .collect::<Vec<_>>();

        // sample queries up from. Each query is 'bound' to the previous, but are sampled
        // up from before the inclusion proofs are computed following the squeeze
        let query_indices =
            squeeze_fri_query_indices(transcript, num_queries, self.round_codewords[0].len());

        for challenge_idx in query_indices {
            let mut codeword_idx = 0;
            let mut round_idx = 0;
            let mut commit_round = 0;
            let mut idx = challenge_idx;

            for &arity_i in self.oracle_skipping_arities.iter() {
                // retrieve current and next codeword
                let codeword_curr = &self.round_codewords[codeword_idx];
                let codeword_next = &self.round_codewords[codeword_idx + arity_i];

                // Update challenge index to new round
                idx = idx % (codeword_curr.len() >> arity_i);

                // determine all indices/points necessary for the current arity
                // the verifier will need to read and fold these points and verify that after
                // arity_i folds, the interpolated value matches the inclusion proof
                let interp_indices = determine_interp_indices(idx, codeword_curr.len(), arity_i);

                let mut interp_vals = Vec::with_capacity(interp_indices.len());
                for &k in &interp_indices {
                    interp_vals.push(codeword_curr[k]);
                }

                // absorb values for interpolation
                transcript.absorb_field_vec(&interp_vals);

                // write Merkle proofs (per index; replace with batched coset proof if available)
                // merkle_trees[commit_round] is the commitment for the codeword at codeword_idx
                for &k in &interp_indices {
                    let leaf_bytes = codeword_curr[k].to_bytes();
                    multi_inclusion_proofs[commit_round].append_proof_by_index(
                        &mut self.merkle_trees[commit_round],
                        k,
                        &leaf_bytes,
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
                    codeword_curr.len(),
                );

                // absorb interpolated value
                transcript.absorb_field_elm(interpolated_val);

                // retrieve the actual value at the challenge idx which should match the interpolated value
                let v_next = codeword_next[idx];
                let v_next_bytes = v_next.to_bytes();
                multi_inclusion_proofs[commit_round + 1].append_proof_by_index(
                    &mut self.merkle_trees[commit_round + 1],
                    idx,
                    &v_next_bytes,
                );

                debug_assert_eq!(interpolated_val, v_next);

                // advance indices to next round
                codeword_idx += arity_i;
                round_idx += arity_i;
                commit_round += 1;
            }
        }

        for (i, proof) in multi_inclusion_proofs.iter_mut().enumerate() {
            if proof.root.is_none() {
                proof.root = Some(self.merkle_trees[i].compute_root());
            }
        }

        Ok(FRIProof {
            merkle_proofs: multi_inclusion_proofs,
            final_oracle,
        })
    }

    fn finalize(&self, transcript: &mut ProofTranscript<F>) -> Result<F, Error> {
        profile!("FRI::finalize");

        let final_fri_oracle = self.round_codewords.last().expect("codeword not found");

        // sanity checks
        assert!(final_fri_oracle.len() == 1 << self.inv_log_rate);
        assert!(final_fri_oracle.iter().all(|&x| x == final_fri_oracle[0]));

        // write final FRI oracle to transcript
        transcript.absorb_field_elm(final_fri_oracle[0]);

        Ok(final_fri_oracle[0])
    }
}

/// Replay the FRI commit phase on the transcript and return the squeezed fold challenges.
pub fn verify_fri_commit_phase<F: Field, MT: MerkleTree>(
    transcript: &mut ProofTranscript<F>,
    commits: &[MT::Digest],
    oracle_skipping_arities: &[usize],
    final_oracle: F,
) -> Vec<F> {
    assert!(!commits.is_empty(), "missing FRI commitment roots");

    transcript.absorb_bytes(MT::digest_to_bytes(&commits[0]).as_slice());

    let mut fold_challenges = Vec::new();
    let mut commit_idx = 1usize;
    let mut next_commit_at = oracle_skipping_arities.get(0).copied().unwrap_or(0);
    let mut arity_cursor = 0usize;
    let mut round = 0usize;

    for &a_i in oracle_skipping_arities {
        for _ in 0..a_i {
            let challenge = transcript.squeeze_field_elm();
            fold_challenges.push(challenge);
            round += 1;

            if round == next_commit_at {
                assert!(commit_idx < commits.len(), "unexpected FRI fold round");
                transcript.absorb_bytes(MT::digest_to_bytes(&commits[commit_idx]).as_slice());
                commit_idx += 1;
                arity_cursor += 1;
                if let Some(&next_a) = oracle_skipping_arities.get(arity_cursor) {
                    next_commit_at += next_a;
                }
            }
        }
    }

    transcript.absorb_field_elm(final_oracle);

    assert_eq!(
        commit_idx,
        commits.len(),
        "FRI commitment replay did not consume every supplied root"
    );

    let expected_folds: usize = oracle_skipping_arities.iter().sum();
    assert_eq!(
        fold_challenges.len(),
        expected_folds,
        "incorrect number of fold challenges"
    );

    fold_challenges
}

pub fn verify_final_fri_oracle<F: Field, MT: MerkleTree>(
    final_oracle: F,
    final_commitment: &MT::Digest,
    inv_log_rate: usize,
) {
    let final_codeword = vec![final_oracle; 1usize << inv_log_rate];
    let serialized_codeword = serialize_field_elements(&final_codeword);
    let leaves: Vec<&[u8]> = serialized_codeword.iter().map(|x| x.as_slice()).collect();

    let mut tree = MT::new();
    tree.ingest_data(&leaves);
    let expected_root = tree.compute_root();

    assert!(
        expected_root == *final_commitment,
        "final FRI oracle does not match final commitment"
    );
}

pub fn verify_fri_queries<F: Field, MT: MerkleTree>(
    transcript: &mut ProofTranscript<F>,
    merkle_proofs: &[MultiInclusionProof<MT>],
    commitment_digests: &[MT::Digest],
    fold_challenges: &[F],
    num_queries: usize,
    log_n: usize,
    inv_log_rate: usize,
    oracle_skipping_arities: &[usize],
    encoding_scheme: &RandomFoldableCode<F>,
) {
    profile!("verify_fri_queries");

    let initial_codeword_len = 1 << (log_n + encoding_scheme.log_rate);

    let query_indices = squeeze_fri_query_indices(transcript, num_queries, initial_codeword_len);

    let mut leaf_idx_by_round: Vec<Vec<usize>> = vec![Vec::new(); commitment_digests.len()];

    for challenge_idx in query_indices {
        let mut round_idx = 0;
        let mut commit_round = 0;
        let mut idx = challenge_idx;

        for &arity_i in oracle_skipping_arities.iter() {
            let codeword_curr_len = initial_codeword_len >> round_idx;

            idx = idx % (codeword_curr_len >> arity_i);

            let interp_indices = determine_interp_indices(idx, codeword_curr_len, arity_i);
            let interp_vals: Vec<F> = interp_indices
                .iter()
                .map(|&k| {
                    let bytes = merkle_proofs[commit_round].get_leaf(k);
                    assert_eq!(bytes.len(), F::N_BYTES, "invalid field byte length");
                    F::from_bytes(bytes)
                })
                .collect();
            transcript.absorb_field_vec(&interp_vals);

            for &k in &interp_indices {
                leaf_idx_by_round[commit_round].push(k);
            }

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
            transcript.absorb_field_elm(interpolated_val);

            let v_next_bytes = merkle_proofs[commit_round + 1].get_leaf(idx);
            assert_eq!(v_next_bytes.len(), F::N_BYTES, "invalid field byte length");
            let v_next = F::from_bytes(v_next_bytes);
            leaf_idx_by_round[commit_round + 1].push(idx);

            assert_eq!(interpolated_val, v_next, "incorrect folded FRI value");

            round_idx += arity_i;
            commit_round += 1;
        }
    }

    let mut expected_codeword_len = initial_codeword_len;
    for commit_round in 0..commitment_digests.len() {
        dedup_sorted(&mut leaf_idx_by_round[commit_round]);
        if !leaf_idx_by_round[commit_round].is_empty() {
            merkle_proofs[commit_round].verify(
                &commitment_digests[commit_round],
                &leaf_idx_by_round[commit_round],
                expected_codeword_len,
            );
        }

        if commit_round < oracle_skipping_arities.len() {
            expected_codeword_len >>= oracle_skipping_arities[commit_round];
        }
    }

    assert_eq!(
        expected_codeword_len,
        1usize << inv_log_rate,
        "incorrect final FRI codeword length"
    );
}

pub fn verify_fri<F: Field, MT: MerkleTree>(
    transcript: &mut ProofTranscript<F>,
    proof: &FRIProof<F, MT>,
    encoding_scheme: &RandomFoldableCode<F>,
    log_n: usize,
    inv_log_rate: usize,
    oracle_skipping_arities: &[usize],
    num_queries: usize,
) {
    profile!("verify_fri");

    validate_fri_protocol_params(
        log_n,
        inv_log_rate,
        oracle_skipping_arities,
        num_queries,
        proof.merkle_proofs.len(),
    );

    let commits: Vec<MT::Digest> = proof
        .merkle_proofs
        .iter()
        .map(|p| p.root().clone())
        .collect();

    let final_commitment = commits.last().expect("missing final FRI commitment");
    verify_final_fri_oracle::<F, MT>(proof.final_oracle, final_commitment, inv_log_rate);

    let fold_challenges = verify_fri_commit_phase::<F, MT>(
        transcript,
        &commits,
        oracle_skipping_arities,
        proof.final_oracle,
    );

    verify_fri_queries::<F, MT>(
        transcript,
        &proof.merkle_proofs,
        &commits,
        &fold_challenges,
        num_queries,
        log_n,
        inv_log_rate,
        oracle_skipping_arities,
        encoding_scheme,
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

fn prove_fri<F: Field, MT: MerkleTree>(
    log_n: usize,
    inv_log_rate: usize,
    target_oracle_skip_arity: usize,
    num_queries: usize,
) -> Result<(FRIProof<F, MT>, ProofTranscript<F>, RandomFoldableCode<F>), Error> {
    use rand::{SeedableRng, rngs::StdRng};

    let mut rng = StdRng::seed_from_u64(0);
    let n = 1 << log_n;
    let polynomial = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
    let encoding_scheme = RandomFoldableCode::new(log_n, inv_log_rate, &mut rng);

    let mut fri = FRIProver::<F, MT>::new(log_n, inv_log_rate, target_oracle_skip_arity);
    let oracle_skipping_arities = fri.oracle_skipping_arities.clone();
    let mut transcript = ProofTranscript::new();

    fri.commit(&polynomial, &encoding_scheme, &mut transcript)?;

    for &a_i in &oracle_skipping_arities {
        for _ in 0..a_i {
            let challenge = transcript.squeeze_field_elm();
            fri.fold(challenge, &encoding_scheme, &mut transcript)?;
        }
    }
    fri.finalize(&mut transcript)?;
    let proof = fri.prove_queries(num_queries, &encoding_scheme, &mut transcript)?;

    Ok((proof, transcript, encoding_scheme))
}

/// Builds merkle tree and returns the root
#[inline(always)]
pub fn build_merkle_tree_from_codeword<F: Field, MT: MerkleTree>(
    codeword: &[F],
    merkle_tree: &mut MT,
) -> Result<Vec<u8>, Error> {
    profile!("FRI::compute_merkle_commitment");

    // serialize codeword
    let serialized_codeword = serialize_field_elements(codeword);
    let leaves: Vec<&[u8]> = serialized_codeword.iter().map(|x| x.as_slice()).collect();

    // build tree
    merkle_tree.ingest_data(&leaves);

    // merkle root
    let root = merkle_tree.compute_root();
    let root_bytes = MT::digest_to_bytes(&root);

    Ok(root_bytes)
}

pub fn squeeze_fri_query_indices<F: Field>(
    transcript: &mut ProofTranscript<F>,
    num_queries: usize,
    first_codeword_len: usize,
) -> Vec<usize> {
    assert!(num_queries > 0, "num_queries must be positive");
    assert!(first_codeword_len > 0, "invalid first codeword length");
    assert!(
        first_codeword_len.is_power_of_two(),
        "invalid first codeword length"
    );

    let index_mask = first_codeword_len - 1;
    let mut query_indices = Vec::with_capacity(num_queries);
    for _ in 0..num_queries {
        query_indices.push(transcript.squeeze_usize() & index_mask);
    }

    query_indices
}

fn dedup_sorted(indices: &mut Vec<usize>) {
    indices.sort_unstable();
    indices.dedup();
}

pub fn validate_fri_protocol_params(
    log_n: usize,
    _inv_log_rate: usize,
    oracle_skipping_arities: &[usize],
    num_queries: usize,
    num_merkle_proofs: usize,
) {
    assert!(num_queries > 0, "num_queries must be positive");
    assert!(num_merkle_proofs > 0, "missing FRI Merkle commitments");
    assert!(
        log_n == 0 || !oracle_skipping_arities.is_empty(),
        "missing oracle skipping arities"
    );
    assert_eq!(
        num_merkle_proofs,
        oracle_skipping_arities.len() + 1,
        "incorrect number of FRI Merkle proofs"
    );
    let arity_sum: usize = oracle_skipping_arities.iter().sum();
    assert_eq!(
        arity_sum, log_n,
        "oracle skipping arities do not sum to log_n"
    );
}

#[derive(Clone)]
pub struct FRIProof<F: Field, MT: MerkleTree> {
    pub merkle_proofs: Vec<MultiInclusionProof<MT>>,
    pub final_oracle: F,
}

impl<F: Field, MT: MerkleTree> ProofBytes for FRIProof<F, MT> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        crate::core::proof_bytes::write_u32(out, self.merkle_proofs.len() as u32);
        for proof in &self.merkle_proofs {
            proof.write_proof(out);
        }
        crate::core::proof_bytes::write_field(out, self.final_oracle);
    }
}

impl<F: Field + ProofEncodingField, MT: MerkleTree> Proof for FRIProof<F, MT> {
    crate::impl_proof_field_encoding!(F);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        let mut merkle_proofs = Vec::new();
        for _ in 0..reader.read_u32()? as usize {
            merkle_proofs.push(MultiInclusionProof::read_from(reader)?);
        }
        Ok(Self {
            merkle_proofs,
            final_oracle: reader.read_field()?,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        let mut children = Vec::with_capacity(self.merkle_proofs.len() + 1);
        children.push(
            ProofSizeComponent::leaf("round count prefix", 4)
                .with_note(format!("u32: {} FRI fold rounds committed", self.merkle_proofs.len())),
        );
        for (i, proof) in self.merkle_proofs.iter().enumerate() {
            children.push(proof_component_with_breakdown(format!("fold round {i}"), proof));
        }
        children.push(field_elements_breakdown::<F>("final oracle", 1));
        vec![ProofSizeComponent::nested(
            format!("FRI ({} fold rounds)", self.merkle_proofs.len()),
            children,
        )]
    }
}

impl<F: Field, MT: MerkleTree> FRIProof<F, MT> {
    pub fn proof_size_bytes(&self) -> usize {
        ProofBytes::proof_size_bytes(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::baby_bear::BabyBearField,
        iopp::merkle_tree::{KeccakDigest, MerkleTreeKeccak},
    };
    use rand::{SeedableRng, rngs::StdRng};

    type F = BabyBearField;
    type MT = MerkleTreeKeccak;
    const NUM_QUERIES: usize = 20;
    const LOG_N: usize = 5;
    const INV_LOG_RATE: usize = 2;

    fn oracle_skipping_arities(log_n: usize, target_oracle_skip_arity: usize) -> Vec<usize> {
        oracle_skip_by_target_increment(log_n, target_oracle_skip_arity).unwrap()
    }

    fn prove_valid(
        log_n: usize,
        target_oracle_skip_arity: usize,
        num_queries: usize,
    ) -> (FRIProof<F, MT>, RandomFoldableCode<F>, Vec<usize>) {
        let (proof, _transcript, encoding_scheme) =
            prove_fri::<F, MT>(log_n, INV_LOG_RATE, target_oracle_skip_arity, num_queries).unwrap();
        let arities = oracle_skipping_arities(log_n, target_oracle_skip_arity);
        (proof, encoding_scheme, arities)
    }

    fn verify_proof(
        proof: &FRIProof<F, MT>,
        encoding_scheme: &RandomFoldableCode<F>,
        log_n: usize,
        oracle_skipping_arities: &[usize],
        num_queries: usize,
    ) {
        let mut verifier_transcript = ProofTranscript::new();
        verify_fri::<F, MT>(
            &mut verifier_transcript,
            proof,
            encoding_scheme,
            log_n,
            INV_LOG_RATE,
            oracle_skipping_arities,
            num_queries,
        );
    }

    fn run_fri(log_n: usize, target_oracle_skip_arity: usize) {
        let (proof, encoding_scheme, arities) =
            prove_valid(log_n, target_oracle_skip_arity, NUM_QUERIES);
        verify_proof(&proof, &encoding_scheme, log_n, &arities, NUM_QUERIES);
    }

    #[test]
    fn test_fri_composable_oracle_skip_arity_default() {
        run_fri(LOG_N, DEFAULT_ORACLE_SKIP);
    }

    #[test]
    fn test_fri_composable_oracle_skip_arity_1() {
        run_fri(LOG_N, 1);
    }

    #[test]
    fn test_fri_composable_oracle_skip_arity_2() {
        run_fri(LOG_N, 2);
    }

    #[test]
    fn test_fri_composable_oracle_skip_arity_3() {
        run_fri(LOG_N, 3);
    }

    #[test]
    fn test_fri_composable_oracle_skip_arity_4() {
        run_fri(LOG_N, 4);
    }

    #[test]
    fn test_fri_output_is_mle_evaluation() {
        let mut rng = StdRng::seed_from_u64(0);
        let inv_log_rate = 2;
        let n = 1 << LOG_N;

        let oracle_skipping_arities =
            oracle_skip_by_target_increment(LOG_N, DEFAULT_ORACLE_SKIP).unwrap();

        let mle = (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>();

        let encoding_scheme = RandomFoldableCode::new(LOG_N, inv_log_rate, &mut rng);
        let mut fri = FRIProver::<F, MT>::new(LOG_N, inv_log_rate, 1);

        let mut transcript = ProofTranscript::new();

        fri.commit(&mle, &encoding_scheme, &mut transcript).unwrap();

        for &a_i in &oracle_skipping_arities {
            for _arity_idx in 0..a_i {
                let challenge = transcript.squeeze_field_elm();
                fri.fold(challenge, &encoding_scheme, &mut transcript)
                    .unwrap();
            }
        }
        let final_fri_oracle = fri.finalize(&mut transcript).unwrap();

        let mle_evaluation = manual_encoded_fri_eval(
            &mle,
            &fri.fold_challenges,
            LOG_N,
            inv_log_rate,
            &encoding_scheme,
        );

        assert_eq!(final_fri_oracle, mle_evaluation);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_incorrect_leaf_fails() {
        let (mut proof, encoding_scheme, arities) =
            prove_valid(LOG_N, DEFAULT_ORACLE_SKIP, NUM_QUERIES);

        let first_leaf_idx = *proof.merkle_proofs[0]
            .leaves
            .keys()
            .next()
            .expect("expected at least one opened leaf");
        proof.merkle_proofs[0]
            .leaves
            .get_mut(&first_leaf_idx)
            .unwrap()[0] += 1;

        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_incorrect_initial_root_fails() {
        let (mut proof, encoding_scheme, arities) =
            prove_valid(LOG_N, DEFAULT_ORACLE_SKIP, NUM_QUERIES);
        proof.merkle_proofs[0].root = Some(KeccakDigest([1u8; 32]));
        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_incorrect_intermediate_root_fails() {
        let (mut proof, encoding_scheme, arities) = prove_valid(LOG_N, 2, NUM_QUERIES);
        assert!(proof.merkle_proofs.len() > 2);
        proof.merkle_proofs[1].root = Some(KeccakDigest([2u8; 32]));
        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_incorrect_final_oracle_fails() {
        let (mut proof, encoding_scheme, arities) =
            prove_valid(LOG_N, DEFAULT_ORACLE_SKIP, NUM_QUERIES);
        proof.final_oracle = proof.final_oracle + F::ONE;
        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_final_oracle_mismatching_commitment_fails() {
        let (mut proof, encoding_scheme, arities) =
            prove_valid(LOG_N, DEFAULT_ORACLE_SKIP, NUM_QUERIES);
        let final_idx = proof.merkle_proofs.len() - 1;
        let leaf_idx = *proof.merkle_proofs[final_idx]
            .leaves
            .keys()
            .next()
            .expect("expected final opened leaf");
        proof.merkle_proofs[final_idx]
            .leaves
            .get_mut(&leaf_idx)
            .unwrap()[0] += 1;
        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_missing_opened_leaf_fails() {
        let (mut proof, encoding_scheme, arities) =
            prove_valid(LOG_N, DEFAULT_ORACLE_SKIP, NUM_QUERIES);
        let missing_idx = *proof.merkle_proofs[0]
            .leaves
            .keys()
            .next()
            .expect("expected opened leaf");
        proof.merkle_proofs[0].leaves.remove(&missing_idx);
        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_extra_opened_leaf_fails() {
        let (mut proof, encoding_scheme, arities) =
            prove_valid(LOG_N, DEFAULT_ORACLE_SKIP, NUM_QUERIES);
        proof.merkle_proofs[0]
            .leaves
            .insert(999, vec![0u8; F::N_BYTES]);
        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_mutated_authentication_digest_fails() {
        let (mut proof, encoding_scheme, arities) =
            prove_valid(LOG_N, DEFAULT_ORACLE_SKIP, NUM_QUERIES);
        let digest_idx = *proof.merkle_proofs[0]
            .digests
            .keys()
            .next()
            .expect("expected authentication digest");
        proof.merkle_proofs[0]
            .digests
            .get_mut(&digest_idx)
            .unwrap()
            .0[0] += 1;
        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_incorrect_level_sizes_fails() {
        let (mut proof, encoding_scheme, arities) =
            prove_valid(LOG_N, DEFAULT_ORACLE_SKIP, NUM_QUERIES);
        proof.merkle_proofs[0].level_sizes = vec![1, 1];
        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_out_of_range_leaf_index_fails() {
        let (mut proof, encoding_scheme, arities) =
            prove_valid(LOG_N, DEFAULT_ORACLE_SKIP, NUM_QUERIES);
        proof.merkle_proofs[0].leaves.insert(
            (1usize << (LOG_N + INV_LOG_RATE)) + 5,
            vec![0u8; F::N_BYTES],
        );
        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_missing_authentication_digest_fails() {
        let (mut proof, encoding_scheme, arities) =
            prove_valid(LOG_N, DEFAULT_ORACLE_SKIP, NUM_QUERIES);
        proof.merkle_proofs[0].digests.clear();
        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_incorrect_number_of_merkle_proofs_fails() {
        let (mut proof, encoding_scheme, arities) =
            prove_valid(LOG_N, DEFAULT_ORACLE_SKIP, NUM_QUERIES);
        proof.merkle_proofs.pop();
        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
    }

    #[test]
    #[should_panic]
    fn test_fri_proof_with_incorrect_oracle_skipping_sum_fails() {
        let (proof, encoding_scheme, mut arities) =
            prove_valid(LOG_N, DEFAULT_ORACLE_SKIP, NUM_QUERIES);
        arities[0] += 1;
        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
    }

    #[test]
    fn test_fri_duplicate_query_indices_are_deduplicated() {
        for target_oracle_skip_arity in [1usize, 2, 3, 4, DEFAULT_ORACLE_SKIP] {
            let (proof, encoding_scheme, arities) =
                prove_valid(LOG_N, target_oracle_skip_arity, NUM_QUERIES);
            verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);
        }
    }

    #[test]
    fn test_fri_final_codeword_length_for_all_oracle_skip_configs() {
        for target_oracle_skip_arity in [1usize, 2, 3, 4, DEFAULT_ORACLE_SKIP] {
            let (proof, encoding_scheme, arities) =
                prove_valid(LOG_N, target_oracle_skip_arity, NUM_QUERIES);
            verify_proof(&proof, &encoding_scheme, LOG_N, &arities, NUM_QUERIES);

            let mut expected_codeword_len = 1usize << (LOG_N + encoding_scheme.log_rate);
            for &arity in &arities {
                expected_codeword_len >>= arity;
            }
            assert_eq!(expected_codeword_len, 1usize << INV_LOG_RATE);
        }
    }

    #[test]
    #[should_panic]
    fn test_fri_verify_rejects_zero_queries() {
        let (proof, encoding_scheme, arities) =
            prove_valid(LOG_N, DEFAULT_ORACLE_SKIP, NUM_QUERIES);
        verify_proof(&proof, &encoding_scheme, LOG_N, &arities, 0);
    }
}
