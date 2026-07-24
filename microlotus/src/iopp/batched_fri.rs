use crate::{
    core::{proof::{Proof, ProofEncodingField, ProofSizeComponent, field_elements_breakdown, proof_component_with_breakdown}, proof_bytes::{ProofBytes, ProofReader}, transcript::ProofTranscript, utils::Error},
    field::field::Field,
    iopp::{
        fri::{
            FRIProveTrait, FRIProver, build_merkle_tree_from_codeword, determine_interp_indices,
            interp_from_challenge_points, squeeze_fri_query_indices, validate_fri_protocol_params,
            verify_final_fri_oracle, verify_fri_commit_phase,
        },
        merkle_tree::{MerkleTree, MultiInclusionProof},
        random_foldable_codes::RandomFoldableCode,
    },
    profile,
};

pub fn powers_from_challenge<F: Field>(lambda: F, num_polynomials: usize) -> Vec<F> {
    assert!(num_polynomials > 0);

    let mut powers = Vec::with_capacity(num_polynomials);
    let mut power = F::ONE;

    for _ in 0..num_polynomials {
        powers.push(power);
        power *= lambda;
    }

    powers
}

pub trait BatchedFRIProver<F: Field, MT: MerkleTree> {
    fn commit_unaggregated(
        &mut self,
        polynomials: &[Vec<F>],
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error>;

    fn accept_commitments(
        &mut self,
        polynomials: &[Vec<F>],
        commitments: Vec<(Vec<u8>, Vec<F>, MT)>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error>;

    fn initialize_aggregate(
        &mut self,
        aggregate_polynomial: &[F],
        lambda_powers: Vec<F>,
        encoding_scheme: &RandomFoldableCode<F>,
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
    ) -> Result<BatchedFRIProof<F, MT>, Error>;

    fn finalize(&self, transcript: &mut ProofTranscript<F>) -> Result<F, Error>;
}

/// Batched FRI Prover Using Techniques Described In:
/// https://eprint.iacr.org/2023/1071.pdf
///
/// The difference between this prover and that in fri.rs is that this implementation
/// accepts multiple polynomials. It commites to each polynomial seperately. Then it
/// samples a batching scalar, to which it computes the powers of. Each codeword is
/// aggregated into a single codeword that is also committed to as a linear combination
/// of these scalars. FRI is run on the aggregate polynomial. The verifier checks at the
/// first round that the aggregate codeword matches the linear combination with the
/// batching scalars.
///
/// The batched prover owns a FRI instance for the aggregate poly. It handles the consistency
/// check for the aggregation directly.
#[derive(Clone, Debug)]
pub struct BatchedFRI<F: Field, MT: MerkleTree> {
    pub log_n: usize,
    pub inv_log_rate: usize,
    pub fri: FRIProver<F, MT>,
    pub unaggregated_codewords: Vec<Vec<F>>,
    pub unaggregated_merkle_trees: Vec<MT>,
    pub lambda_powers: Option<Vec<F>>,
}

impl<F: Field, MT: MerkleTree> BatchedFRI<F, MT> {
    /// If no oracle skipping arities are provided, it is assumed the default arity is 1 across rounds
    pub fn new(log_n: usize, inv_log_rate: usize, target_oracle_skip_arity: usize) -> Self {
        profile!("BatchedFRI::new");

        let fri = FRIProver::new(log_n, inv_log_rate, target_oracle_skip_arity);

        Self {
            log_n,
            inv_log_rate,
            fri,
            unaggregated_codewords: Vec::new(),
            unaggregated_merkle_trees: Vec::new(),
            lambda_powers: None,
        }
    }

    pub fn commit_unaggregated(
        &mut self,
        polynomials: &[Vec<F>],
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error> {
        profile!("BatchedFRI::commit_unaggregated");

        for polynomial in polynomials {
            let codeword = encoding_scheme.encode(polynomial);
            let mut merkle_tree = MT::new();
            let root = build_merkle_tree_from_codeword(&codeword, &mut merkle_tree)?;
            transcript.absorb_bytes(&root);

            self.unaggregated_merkle_trees.push(merkle_tree);
            self.unaggregated_codewords.push(codeword);
        }

        Ok(())
    }

    pub fn initialize_aggregate(
        &mut self,
        aggregate_polynomial: &[F],
        lambda_powers: Vec<F>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error> {
        profile!("BatchedFRI::initialize_aggregate");

        self.lambda_powers = Some(lambda_powers);
        self.fri
            .commit(aggregate_polynomial, encoding_scheme, transcript)?;

        Ok(())
    }
}

impl<F: Field, MT: MerkleTree> BatchedFRIProver<F, MT> for BatchedFRI<F, MT> {
    fn commit_unaggregated(
        &mut self,
        polynomials: &[Vec<F>],
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error> {
        self.commit_unaggregated(polynomials, encoding_scheme, transcript)
    }

    fn accept_commitments(
        &mut self,
        _polynomials: &[Vec<F>],
        commitments: Vec<(Vec<u8>, Vec<F>, MT)>,
        _encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error> {
        for (root_bytes, codeword, merkle_tree) in commitments {
            transcript.absorb_bytes(&root_bytes);
            self.unaggregated_merkle_trees.push(merkle_tree);
            self.unaggregated_codewords.push(codeword);
        }

        Ok(())
    }

    fn initialize_aggregate(
        &mut self,
        aggregate_polynomial: &[F],
        lambda_powers: Vec<F>,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error> {
        self.initialize_aggregate(
            aggregate_polynomial,
            lambda_powers,
            encoding_scheme,
            transcript,
        )
    }

    fn fold(
        &mut self,
        challenge: F,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<(), Error> {
        profile!("BatchedFRI::fold");
        self.fri.fold(challenge, encoding_scheme, transcript)
    }

    fn prove_queries(
        &mut self,
        num_queries: usize,
        encoding_scheme: &RandomFoldableCode<F>,
        transcript: &mut ProofTranscript<F>,
    ) -> Result<BatchedFRIProof<F, MT>, Error> {
        profile!("BatchedFRI::prove_queries");

        let final_oracle = self.fri.round_codewords.last().expect("codeword not found")[0];

        let mut aggregate_multi_proofs: Vec<MultiInclusionProof<MT>> =
            (0..self.fri.merkle_trees.len())
                .map(|_| MultiInclusionProof::<MT>::new())
                .collect();

        let mut unaggregated_multi_proofs: Vec<MultiInclusionProof<MT>> =
            (0..self.unaggregated_merkle_trees.len())
                .map(|_| MultiInclusionProof::<MT>::new())
                .collect();

        let query_indices =
            squeeze_fri_query_indices(transcript, num_queries, self.fri.round_codewords[0].len());

        for challenge_idx in query_indices {
            let mut codeword_idx = 0;
            let mut round_idx = 0;
            let mut commit_round = 0;
            let mut idx = challenge_idx;

            for &arity_i in self.fri.oracle_skipping_arities.iter() {
                let codeword_curr = &self.fri.round_codewords[codeword_idx];
                let codeword_next = &self.fri.round_codewords[codeword_idx + arity_i];

                idx = idx % (codeword_curr.len() >> arity_i);

                let interp_indices = determine_interp_indices(idx, codeword_curr.len(), arity_i);
                let interp_vals: Vec<F> =
                    interp_indices.iter().map(|&k| codeword_curr[k]).collect();

                transcript.absorb_field_vec(&interp_vals);

                for &k in &interp_indices {
                    let leaf_bytes = codeword_curr[k].to_bytes();
                    aggregate_multi_proofs[commit_round].append_proof_by_index(
                        &mut self.fri.merkle_trees[commit_round],
                        k,
                        &leaf_bytes,
                    );
                }

                if commit_round == 0 {
                    for &k in &interp_indices {
                        for (j, unaggregated_codeword) in
                            self.unaggregated_codewords.iter().enumerate()
                        {
                            transcript.absorb_field_elm(unaggregated_codeword[k]);
                            let leaf_bytes = unaggregated_codeword[k].to_bytes();
                            unaggregated_multi_proofs[j].append_proof_by_index(
                                &mut self.unaggregated_merkle_trees[j],
                                k,
                                &leaf_bytes,
                            );
                        }
                    }
                }

                let challenges_i = &self.fri.fold_challenges[round_idx..round_idx + arity_i];
                let interpolated_value = interp_from_challenge_points(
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

                transcript.absorb_field_elm(interpolated_value);

                let claimed_next_value = codeword_next[idx];
                let claimed_next_bytes = claimed_next_value.to_bytes();
                aggregate_multi_proofs[commit_round + 1].append_proof_by_index(
                    &mut self.fri.merkle_trees[commit_round + 1],
                    idx,
                    &claimed_next_bytes,
                );
                debug_assert_eq!(interpolated_value, claimed_next_value);

                codeword_idx += arity_i;
                round_idx += arity_i;
                commit_round += 1;
            }
        }

        for (i, proof) in aggregate_multi_proofs.iter_mut().enumerate() {
            if proof.root.is_none() {
                proof.root = Some(self.fri.merkle_trees[i].compute_root());
            }
        }
        for (i, proof) in unaggregated_multi_proofs.iter_mut().enumerate() {
            if proof.root.is_none() {
                proof.root = Some(self.unaggregated_merkle_trees[i].compute_root());
            }
        }

        Ok(BatchedFRIProof {
            unaggregated_merkle_proofs: unaggregated_multi_proofs,
            aggregate_merkle_proofs: aggregate_multi_proofs,
            final_oracle,
        })
    }

    fn finalize(&self, transcript: &mut ProofTranscript<F>) -> Result<F, Error> {
        profile!("BatchedFRI::finalize");
        self.fri.finalize(transcript)
    }
}

/// Replay the batched FRI commit phase and return `(lambda_powers, fold_challenges)`.
pub fn verify_batched_fri_commit_phase<F: Field, MT: MerkleTree>(
    transcript: &mut ProofTranscript<F>,
    unaggregated_commits: &[MT::Digest],
    aggregate_commits: &[MT::Digest],
    oracle_skipping_arities: &[usize],
    final_oracle: F,
    num_polynomials: usize,
) -> (Vec<F>, Vec<F>) {
    for commit in unaggregated_commits {
        transcript.absorb_bytes(MT::digest_to_bytes(commit).as_slice());
    }

    let lambda = transcript.squeeze_field_elm();
    let lambda_powers = powers_from_challenge(lambda, num_polynomials);

    let fold_challenges = verify_fri_commit_phase::<F, MT>(
        transcript,
        aggregate_commits,
        oracle_skipping_arities,
        final_oracle,
    );

    (lambda_powers, fold_challenges)
}

fn dedup_sorted(indices: &mut Vec<usize>) {
    indices.sort_unstable();
    indices.dedup();
}

pub fn verify_batched_fri_queries<F: Field, MT: MerkleTree>(
    transcript: &mut ProofTranscript<F>,
    aggregate_merkle_proofs: &[MultiInclusionProof<MT>],
    unaggregated_merkle_proofs: &[MultiInclusionProof<MT>],
    aggregate_commitments: &[MT::Digest],
    unaggregated_commitments: &[MT::Digest],
    lambda_powers: &[F],
    fold_challenges: &[F],
    num_queries: usize,
    log_n: usize,
    inv_log_rate: usize,
    oracle_skipping_arities: &[usize],
    encoding_scheme: &RandomFoldableCode<F>,
    num_polynomials: usize,
    final_oracle: F,
) {
    profile!("verify_batched_fri_queries");

    let initial_codeword_len = 1 << (log_n + encoding_scheme.log_rate);

    let query_indices = squeeze_fri_query_indices(transcript, num_queries, initial_codeword_len);

    let mut aggregate_leaf_idx_by_round: Vec<Vec<usize>> =
        vec![Vec::new(); aggregate_commitments.len()];
    let mut unaggregated_leaf_idx: Vec<Vec<usize>> = vec![Vec::new(); num_polynomials];

    for challenge_idx in query_indices {
        let mut round_idx = 0;
        let mut commit_round = 0;
        let mut idx = challenge_idx;
        let mut final_value = None;

        for &arity_i in oracle_skipping_arities {
            let codeword_curr_len = initial_codeword_len >> round_idx;
            idx = idx % (codeword_curr_len >> arity_i);

            let interp_indices = determine_interp_indices(idx, codeword_curr_len, arity_i);
            let interp_vals: Vec<F> = interp_indices
                .iter()
                .map(|&k| {
                    let bytes = aggregate_merkle_proofs[commit_round].get_leaf(k);
                    assert_eq!(bytes.len(), F::N_BYTES, "invalid field byte length");
                    F::from_bytes(bytes)
                })
                .collect();
            transcript.absorb_field_vec(&interp_vals);

            for &k in &interp_indices {
                aggregate_leaf_idx_by_round[commit_round].push(k);
            }

            if commit_round == 0 {
                for pos in 0..interp_indices.len() {
                    let k = interp_indices[pos];
                    let mut linear_combo = F::ZERO;
                    for j in 0..num_polynomials {
                        let bytes = unaggregated_merkle_proofs[j].get_leaf(k);
                        assert_eq!(bytes.len(), F::N_BYTES, "invalid field byte length");
                        let unaggregated_value = F::from_bytes(bytes);
                        transcript.absorb_field_elm(unaggregated_value);
                        unaggregated_leaf_idx[j].push(k);
                        linear_combo += lambda_powers[j] * unaggregated_value;
                    }
                    assert_eq!(
                        linear_combo, interp_vals[pos],
                        "aggregate codeword does not match batched linear combination"
                    );
                }
            }

            let challenges_i = &fold_challenges[round_idx..round_idx + arity_i];
            let interpolated_value = interp_from_challenge_points(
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
            transcript.absorb_field_elm(interpolated_value);

            let next_bytes = aggregate_merkle_proofs[commit_round + 1].get_leaf(idx);
            assert_eq!(next_bytes.len(), F::N_BYTES, "invalid field byte length");
            let claimed_next_value = F::from_bytes(next_bytes);
            aggregate_leaf_idx_by_round[commit_round + 1].push(idx);

            assert_eq!(
                interpolated_value, claimed_next_value,
                "incorrect folded FRI value"
            );

            round_idx += arity_i;
            commit_round += 1;
            final_value = Some(claimed_next_value);
        }

        assert_eq!(
            final_value.unwrap(),
            final_oracle,
            "inconsistent final FRI oracle"
        );
    }

    let mut expected_codeword_len = initial_codeword_len;
    for commit_round in 0..aggregate_commitments.len() {
        dedup_sorted(&mut aggregate_leaf_idx_by_round[commit_round]);
        if !aggregate_leaf_idx_by_round[commit_round].is_empty() {
            aggregate_merkle_proofs[commit_round].verify(
                &aggregate_commitments[commit_round],
                &aggregate_leaf_idx_by_round[commit_round],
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

    for j in 0..num_polynomials {
        dedup_sorted(&mut unaggregated_leaf_idx[j]);
        if !unaggregated_leaf_idx[j].is_empty() {
            unaggregated_merkle_proofs[j].verify(
                &unaggregated_commitments[j],
                &unaggregated_leaf_idx[j],
                initial_codeword_len,
            );
        }
    }
}

pub fn verify_batched_fri<F: Field, MT: MerkleTree>(
    transcript: &mut ProofTranscript<F>,
    proof: &BatchedFRIProof<F, MT>,
    encoding_scheme: &RandomFoldableCode<F>,
    log_n: usize,
    inv_log_rate: usize,
    oracle_skipping_arities: &[usize],
    num_polynomials: usize,
    num_queries: usize,
) {
    profile!("verify_batched_fri");

    validate_fri_protocol_params(
        log_n,
        inv_log_rate,
        oracle_skipping_arities,
        num_queries,
        proof.aggregate_merkle_proofs.len(),
    );

    let unaggregated_commits: Vec<MT::Digest> = proof
        .unaggregated_merkle_proofs
        .iter()
        .map(|p| p.root().clone())
        .collect();
    let aggregate_commits: Vec<MT::Digest> = proof
        .aggregate_merkle_proofs
        .iter()
        .map(|p| p.root().clone())
        .collect();

    let final_commitment = aggregate_commits
        .last()
        .expect("missing final FRI commitment");
    verify_final_fri_oracle::<F, MT>(proof.final_oracle, final_commitment, inv_log_rate);

    let (lambda_powers, fold_challenges) = verify_batched_fri_commit_phase::<F, MT>(
        transcript,
        &unaggregated_commits,
        &aggregate_commits,
        oracle_skipping_arities,
        proof.final_oracle,
        num_polynomials,
    );

    verify_batched_fri_queries::<F, MT>(
        transcript,
        &proof.aggregate_merkle_proofs,
        &proof.unaggregated_merkle_proofs,
        &aggregate_commits,
        &unaggregated_commits,
        &lambda_powers,
        &fold_challenges,
        num_queries,
        log_n,
        inv_log_rate,
        oracle_skipping_arities,
        encoding_scheme,
        num_polynomials,
        proof.final_oracle,
    );
}

#[derive(Clone)]
pub struct BatchedFRIProof<F: Field, MT: MerkleTree> {
    pub unaggregated_merkle_proofs: Vec<MultiInclusionProof<MT>>,
    pub aggregate_merkle_proofs: Vec<MultiInclusionProof<MT>>,
    pub final_oracle: F,
}

impl<F: Field, MT: MerkleTree> ProofBytes for BatchedFRIProof<F, MT> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        crate::core::proof_bytes::write_u32(out, self.unaggregated_merkle_proofs.len() as u32);
        for proof in &self.unaggregated_merkle_proofs {
            proof.write_proof(out);
        }
        crate::core::proof_bytes::write_u32(out, self.aggregate_merkle_proofs.len() as u32);
        for proof in &self.aggregate_merkle_proofs {
            proof.write_proof(out);
        }
        crate::core::proof_bytes::write_field(out, self.final_oracle);
    }
}

impl<F: Field + ProofEncodingField, MT: MerkleTree> Proof for BatchedFRIProof<F, MT> {
    crate::impl_proof_field_encoding!(F);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        let mut unaggregated_merkle_proofs = Vec::new();
        for _ in 0..reader.read_u32()? as usize {
            unaggregated_merkle_proofs.push(MultiInclusionProof::read_from(reader)?);
        }
        let mut aggregate_merkle_proofs = Vec::new();
        for _ in 0..reader.read_u32()? as usize {
            aggregate_merkle_proofs.push(MultiInclusionProof::read_from(reader)?);
        }
        Ok(Self {
            unaggregated_merkle_proofs,
            aggregate_merkle_proofs,
            final_oracle: reader.read_field()?,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        let mut children = Vec::new();
        let unaggregated: Vec<_> = self
            .unaggregated_merkle_proofs
            .iter()
            .enumerate()
            .map(|(i, proof)| {
                proof_component_with_breakdown(format!("unaggregated poly {i}"), proof)
            })
            .collect();
        if !unaggregated.is_empty() {
            children.push(
                ProofSizeComponent::nested(
                    format!(
                        "unaggregated commitments ({} polys)",
                        self.unaggregated_merkle_proofs.len()
                    ),
                    unaggregated,
                )
                .with_note("per-polynomial FRI query paths before batching"),
            );
        }
        let aggregate: Vec<_> = self
            .aggregate_merkle_proofs
            .iter()
            .enumerate()
            .map(|(i, proof)| proof_component_with_breakdown(format!("aggregate round {i}"), proof))
            .collect();
        if !aggregate.is_empty() {
            children.push(
                ProofSizeComponent::nested(
                    format!(
                        "batched aggregate paths ({} rounds)",
                        self.aggregate_merkle_proofs.len()
                    ),
                    aggregate,
                )
                .with_note("random-linear-combination FRI paths"),
            );
        }
        children.push(field_elements_breakdown::<F>("final oracle", 1));
        children
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::test_utils::random_mle,
        field::baby_bear::BabyBearField,
        iopp::{fri::oracle_skip_by_target_increment, merkle_tree::MerkleTreeKeccak},
    };
    use rand::{SeedableRng, rngs::StdRng};

    type F = BabyBearField;
    type MT = MerkleTreeKeccak;
    const NUM_QUERIES: usize = 20;
    const NUM_MLES: usize = 3;
    const LOG_N: usize = 5;
    const INV_LOG_RATE: usize = 2;

    #[test]
    fn test_powers_from_challenge_nonzero() {
        assert_eq!(
            powers_from_challenge(BabyBearField(3), 4),
            vec![
                BabyBearField(1),
                BabyBearField(3),
                BabyBearField(9),
                BabyBearField(27),
            ]
        );
    }

    #[test]
    fn test_powers_from_challenge_zero() {
        assert_eq!(
            powers_from_challenge(F::ZERO, 4),
            vec![F::ONE, F::ZERO, F::ZERO, F::ZERO]
        );
    }

    #[test]
    fn test_powers_from_challenge_length() {
        let powers = powers_from_challenge(BabyBearField(5), NUM_MLES);
        assert_eq!(powers.len(), NUM_MLES);
    }

    fn prove_batched_fri(
        log_n: usize,
        target_oracle_skip_arity: usize,
        num_queries: usize,
    ) -> Result<(BatchedFRIProof<F, MT>, RandomFoldableCode<F>), Error> {
        let mut rng = StdRng::seed_from_u64(0);
        let polynomials = (0..NUM_MLES)
            .map(|_| random_mle(&mut rng, log_n))
            .collect::<Vec<Vec<F>>>();
        let encoding_scheme = RandomFoldableCode::new(log_n, INV_LOG_RATE, &mut rng);

        let mut fri = BatchedFRI::<F, MT>::new(log_n, INV_LOG_RATE, target_oracle_skip_arity);
        let oracle_skipping_arities = fri.fri.oracle_skipping_arities.clone();
        let mut transcript = ProofTranscript::new();

        fri.commit_unaggregated(&polynomials, &encoding_scheme, &mut transcript)?;

        let lambda = transcript.squeeze_field_elm();
        let lambda_powers = powers_from_challenge(lambda, polynomials.len());
        let n = 1 << log_n;
        let mut aggregate_polynomial = vec![F::ZERO; n];
        for (coefficient, mle) in lambda_powers.iter().zip(polynomials.iter()) {
            for (aggregate_value, value) in aggregate_polynomial.iter_mut().zip(mle.iter()) {
                *aggregate_value += *coefficient * *value;
            }
        }

        fri.initialize_aggregate(
            &aggregate_polynomial,
            lambda_powers,
            &encoding_scheme,
            &mut transcript,
        )?;

        for &a_i in &oracle_skipping_arities {
            for _ in 0..a_i {
                let challenge = transcript.squeeze_field_elm();
                fri.fold(challenge, &encoding_scheme, &mut transcript)?;
            }
        }
        fri.finalize(&mut transcript)?;
        let proof = fri.prove_queries(num_queries, &encoding_scheme, &mut transcript)?;

        Ok((proof, encoding_scheme))
    }

    fn run_batched_fri_composable(
        log_n: usize,
        target_oracle_skip_arity: usize,
        valid_proof: bool,
    ) {
        let oracle_skipping_arities =
            oracle_skip_by_target_increment(log_n, target_oracle_skip_arity).unwrap();

        let (mut proof, encoding_scheme) =
            prove_batched_fri(log_n, target_oracle_skip_arity, NUM_QUERIES).unwrap();

        if !valid_proof {
            let first_leaf_idx = *proof.aggregate_merkle_proofs[0]
                .leaves
                .keys()
                .next()
                .expect("expected at least one opened leaf");
            proof.aggregate_merkle_proofs[0]
                .leaves
                .get_mut(&first_leaf_idx)
                .unwrap()[0] += 1;
        }

        let mut verifier_transcript = ProofTranscript::new();
        verify_batched_fri::<F, MT>(
            &mut verifier_transcript,
            &proof,
            &encoding_scheme,
            log_n,
            INV_LOG_RATE,
            &oracle_skipping_arities,
            NUM_MLES,
            NUM_QUERIES,
        );
    }

    fn run_batched_fri_invalid(log_n: usize, target_oracle_skip_arity: usize) {
        let oracle_skipping_arities =
            oracle_skip_by_target_increment(log_n, target_oracle_skip_arity).unwrap();

        let (mut proof, encoding_scheme) =
            prove_batched_fri(log_n, target_oracle_skip_arity, NUM_QUERIES).unwrap();

        let first_leaf_idx = *proof.aggregate_merkle_proofs[0]
            .leaves
            .keys()
            .next()
            .expect("expected at least one opened leaf");
        proof.aggregate_merkle_proofs[0]
            .leaves
            .get_mut(&first_leaf_idx)
            .unwrap()[0] += 1;

        let mut verifier_transcript = ProofTranscript::new();
        verify_batched_fri::<F, MT>(
            &mut verifier_transcript,
            &proof,
            &encoding_scheme,
            log_n,
            INV_LOG_RATE,
            &oracle_skipping_arities,
            NUM_MLES,
            NUM_QUERIES,
        );
    }

    #[test]
    fn test_batched_fri_composable_arity_1() {
        run_batched_fri_composable(LOG_N, 1, true);
    }
    #[test]
    fn test_batched_fri_composable_arity_2() {
        run_batched_fri_composable(LOG_N, 2, true);
    }
    #[test]
    fn test_batched_fri_composable_arity_3() {
        run_batched_fri_composable(LOG_N, 3, true);
    }
    #[test]
    fn test_batched_fri_composable_arity_4() {
        run_batched_fri_composable(LOG_N, 4, true);
    }

    #[test]
    #[should_panic]
    fn test_batched_fri_composable_arity_1_invalid() {
        run_batched_fri_invalid(LOG_N, 1);
    }
    #[test]
    #[should_panic]
    fn test_batched_fri_composable_arity_2_invalid() {
        run_batched_fri_invalid(LOG_N, 2);
    }
    #[test]
    #[should_panic]
    fn test_batched_fri_composable_arity_3_invalid() {
        run_batched_fri_invalid(LOG_N, 3);
    }
    #[test]
    #[should_panic]
    fn test_batched_fri_composable_arity_4_invalid() {
        run_batched_fri_invalid(LOG_N, 4);
    }
}
