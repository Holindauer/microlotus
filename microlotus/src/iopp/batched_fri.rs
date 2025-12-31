#[allow(unused_imports)] // conditional comp doesnt recognize rayon when not enabled, causing false syntax errors
use crate::{
    field::field::Field, core::{utils::Error, transcript::{ProverTranscript, VerifierTranscript}},
    iopp::{
        fri::{commit_codeword, compute_merkle_commitment, interp_from_challenge_points, determine_interp_indices, FRI, FRIProver}, 
        merkle_tree::{MerkleTree, MultiInclusionProof, KeccakDigest, MerkleTreeKeccak},
        random_foldable_code::RandomFoldableCode, 
    },
    profile,
};

#[cfg(feature = "parallel")]
use rayon::prelude::*;

pub trait BatchedFRIProver<F: Field, MT: MerkleTree> {
    fn commit(&mut self, polynomials: &Vec<Vec<F>>, transcript: &mut ProverTranscript<F>) -> Result<(), Error>;
    fn accept_commitments(&mut self, polynomials: &Vec<Vec<F>>, commitments: Vec<(Vec<u8>, Vec<F>, MT)>, transcript: &mut ProverTranscript<F>) -> Result<(), Error>;
    fn fold(&mut self, challenge: F, transcript: &mut ProverTranscript<F>) -> Result<(), Error>;
    fn prove_queries(&mut self, num_queries: usize, transcript: &mut ProverTranscript<F>) -> Result<(), Error>;
    fn finalize(&self, transcript: &mut ProverTranscript<F>) -> Result<F, Error>;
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
    pub encoding_scheme: RandomFoldableCode<F>,
    pub fri: FRI<F, MT>,
    pub unaggregated_codewords: Vec<Vec<F>>,
    pub unaggregated_merkle_trees: Vec<MT>,
    pub lambda_powers: Option<Vec<F>>,
}

impl<'a, F: Field, MT: MerkleTree> BatchedFRI<F, MT> {
    /// If no oracle skipping arities are provided, it is assumed the default arity is 1 across rounds
    pub fn new(
        log_n: usize,  
        inv_log_rate: usize,  
        target_oracle_skip_arity: usize,
        encoding_scheme: RandomFoldableCode<F>
    ) -> Self {
        profile!("BatchedFRI::new");

        // init fri instance for the aggregate polynomial
        let fri = FRI::new(log_n, inv_log_rate, target_oracle_skip_arity, &encoding_scheme);

        Self {
            log_n,
            inv_log_rate,
            encoding_scheme,
            fri,
            unaggregated_codewords: Vec::new(),
            unaggregated_merkle_trees: Vec::new(),
            lambda_powers: None,
        }
    }

    // set batching scalars as powers of a random field elm 
    pub fn set_lambda_powers(&mut self, transcript: &mut ProverTranscript<F>, num_polynomials: usize) {
        let lambda = transcript.sample_field_elm();
        let lambda_powers = (0..num_polynomials).fold(vec![lambda], |mut acc, i| { acc.push(acc[i] * lambda); acc });
        self.lambda_powers = Some(lambda_powers);
    }

    #[allow(unused)] // cargo wont recognize this w/o conditional comp w/ --features parallel
    #[inline(always)]
    fn commit_aggregate_seq(&mut self, polynomials: &Vec<Vec<F>>, transcript: &mut ProverTranscript<F>) {
        // commit to unaggregated polynomials
        for polynomial in polynomials {
            let codeword = self.encoding_scheme.encode(polynomial);
            let mut merkle_tree = MT::new();
            commit_codeword(&codeword, transcript, &mut merkle_tree).unwrap();

            self.unaggregated_merkle_trees.push(merkle_tree);
            self.unaggregated_codewords.push(codeword);
        }
    }

    #[cfg(feature = "parallel")]
    #[inline(always)]
    pub fn encode_and_compute_merkle_root_par(polynomials: &Vec<Vec<F>>, encoding_scheme: &RandomFoldableCode<F>) -> Vec<(Vec<u8>, Vec<F>, MT)> {
        polynomials.par_iter().map(|polynomial| {
            let codeword = encoding_scheme.encode(polynomial);
            let mut merkle_tree = MT::new();
            let root_bytes: Vec<u8> =
                compute_merkle_commitment(&codeword, &mut merkle_tree).unwrap();
            (root_bytes, codeword, merkle_tree)
        }).collect()
    }

    #[cfg(feature = "parallel")]
    #[inline(always)]
    fn commit_aggregate_par(&mut self, polynomials: &Vec<Vec<F>>, transcript: &mut ProverTranscript<F>) {
        let commitments: Vec<(Vec<u8>, Vec<F>, MT)> = 
            Self::encode_and_compute_merkle_root_par(polynomials, &self.encoding_scheme);
    
        // write to transcript and instance state once synced
        for (root_bytes, codeword, merkle_tree) in commitments {
            transcript.write_bytes(&root_bytes);
            self.unaggregated_merkle_trees.push(merkle_tree);
            self.unaggregated_codewords.push(codeword);
        }
    }

    #[inline(always)]
    fn commit_maybe_par(&mut self, polynomials: &Vec<Vec<F>>, transcript: &mut ProverTranscript<F>) -> Result<(), Error> {
            profile!("BatchedFRI::commit");
    
            #[cfg(feature = "parallel")]
            self.commit_aggregate_par(polynomials, transcript);
            #[cfg(not(feature = "parallel"))]
            self.commit_aggregate_seq(polynomials, transcript);
    
            // set batching scalars
            self.set_lambda_powers(transcript, self.unaggregated_codewords.len());
    
            // aggregate polynomials with batching scalar powers into a single poly
            let n = 1 << self.log_n;
            let mut aggregate_polynomial = vec![F::ZERO; n];
            let lambda_powers = self.lambda_powers.as_ref().unwrap();
            for (i, polynomial) in polynomials.iter().enumerate() {
                for j in 0..n {
                    aggregate_polynomial[j] += lambda_powers[i] * polynomial[j];
                }
            }
    
            // commit to the aggregate polynomial
            self.fri.commit(&aggregate_polynomial, transcript)?;
        
        Ok(())
    }
}

impl<'a, F: Field, MT: MerkleTree> BatchedFRIProver<F, MT> for BatchedFRI<F, MT> 
{
    fn commit(&mut self, polynomials: &Vec<Vec<F>>, transcript: &mut ProverTranscript<F>) -> Result<(), Error> {
        self.commit_maybe_par(polynomials, transcript)?;
        Ok(())
    }

    fn accept_commitments(&mut self, polynomials: &Vec<Vec<F>>, commitments: Vec<(Vec<u8>, Vec<F>, MT)>, transcript: &mut ProverTranscript<F>) -> Result<(), Error> {
        for (root_bytes, codeword, merkle_tree) in commitments {
            transcript.write_bytes(&root_bytes);
            self.unaggregated_merkle_trees.push(merkle_tree);
            self.unaggregated_codewords.push(codeword);
        }

        // set batching scalars
        self.set_lambda_powers(transcript, self.unaggregated_codewords.len());
    
        // aggregate polynomials with batching scalar powers into a single poly
        let n = 1 << self.log_n;
        let mut aggregate_polynomial = vec![F::ZERO; n];
        let lambda_powers = self.lambda_powers.as_ref().unwrap();
        for (i, polynomial) in polynomials.iter().enumerate() {
            for j in 0..n {
                aggregate_polynomial[j] += lambda_powers[i] * polynomial[j];
            }
        }

        // commit to the aggregate polynomial
        self.fri.commit(&aggregate_polynomial, transcript)?;

        Ok(())
    }

    fn fold(&mut self, challenge: F, transcript: &mut ProverTranscript<F>) -> Result<(), Error> {
        profile!("BatchedFRI::fold");
        self.fri.fold(challenge, transcript)
    }

    fn prove_queries(&mut self, num_queries: usize, transcript: &mut ProverTranscript<F>) -> Result<(), Error> { 
        profile!("BatchedFRI::prove_queries");

        // init multi inclusion proofs 
        let mut aggregate_multi_proofs: Vec<MultiInclusionProof<MT>> = 
            (0..self.fri.merkle_trees.len()).map(|_| MultiInclusionProof::<MT>::new()).collect::<Vec<_>>();
        
        let mut unaggregated_multi_proofs: Vec<MultiInclusionProof<MT>> = 
            (0..self.unaggregated_merkle_trees.len()).map(|_| MultiInclusionProof::<MT>::new()).collect::<Vec<_>>();

        for _ in 0..num_queries {
            let (mut codeword_idx, mut round_idx, mut commit_round) = (0, 0, 0);

            // sample challenge index
            let mut challenge_idx = transcript.sample_usize(); 

            for &arity_i in &self.fri.oracle_skipping_arities {
                let codeword_curr = &self.fri.round_codewords[codeword_idx];
                let codeword_next = &self.fri.round_codewords[codeword_idx + arity_i];

                let codeword_curr_len = codeword_curr.len();
                challenge_idx = challenge_idx % (codeword_curr_len >> arity_i);

                // indices needed for interpolation at this round
                let interp_indices = determine_interp_indices(challenge_idx, codeword_curr_len, arity_i);
                let interp_vals: Vec<F> = interp_indices.iter().map(|&k| codeword_curr[k]).collect();

                // send interpolant values and multi inclusion proofs under aggregate tree
                transcript.write_field_vec(&interp_vals);
                for &k in &interp_indices {
                    aggregate_multi_proofs[commit_round].append_proof_by_index(
                        &mut self.fri.merkle_trees[commit_round], k, transcript);
                }

                // check aggregate codeword matches expected linear combo
                if commit_round == 0 {
                    // for each index k, send all g_j[k] + multi inclusion proofs under unaggregated_merkle_trees[j]
                    for &k in &interp_indices {
                        for (j, unaggregated_value) in self.unaggregated_codewords.iter().enumerate() {
                            transcript.write_field_elm(unaggregated_value[k]);
                            unaggregated_multi_proofs[j].append_proof_by_index(
                                &mut self.unaggregated_merkle_trees[j], k, transcript);
                        }
                    }
                }

                // fold those points to compute expected v_next
                let challenges_i = &self.fri.fold_challenges[round_idx .. round_idx + arity_i];
                let interpolated_value = interp_from_challenge_points(
                    interp_vals,
                    &interp_indices,
                    arity_i,
                    round_idx,
                    self.log_n,
                    self.encoding_scheme.log_rate,
                    &self.encoding_scheme,
                    challenges_i,
                );

                // send actual next-layer value + multi inclusion proof under next aggregate commit
                let claimed_next_value = codeword_next[challenge_idx];
                transcript.write_field_elm(claimed_next_value);
                aggregate_multi_proofs[commit_round + 1].append_proof_by_index(
                    &mut self.fri.merkle_trees[commit_round + 1], challenge_idx, transcript);
                debug_assert_eq!(interpolated_value, claimed_next_value);

                codeword_idx += arity_i;
                round_idx += arity_i;
                commit_round += 1;
            }
        }
        Ok(())
    }

    fn finalize(&self, transcript: &mut ProverTranscript<F>) -> Result<F, Error> {
        profile!("BatchedFRI::finalize");
        let final_fri_oracle = self.fri.round_codewords.last().unwrap();
        
        assert!(final_fri_oracle.len() == 1 << self.inv_log_rate);
        assert!(final_fri_oracle.iter().all(|&x| x == final_fri_oracle[0]));
        
        transcript.write_field_vec(final_fri_oracle);
        
        Ok(final_fri_oracle[0])
    }
}

pub fn verify_batched_fri_non_interactive<F: Field>(
    transcript: &mut VerifierTranscript<F>,
    log_n: usize,
    inv_log_rate: usize,
    oracle_skipping_arities: &[usize],
    encoding_scheme: &RandomFoldableCode<F>,
    num_polynomials: usize, 
    num_queries: usize,
) {
    profile!("verify_batched_fri_non_interactive");

    // read unaggregated polynomial commitments
    let mut poly_commitments = Vec::with_capacity(num_polynomials);
    for _ in 0..num_polynomials {
        poly_commitments.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
    }

    let lambda = transcript.sample_field_elm();
    let lambda_powers = (0..num_polynomials).fold(vec![lambda], |mut acc, i| { acc.push(acc[i] * lambda); acc });

    // read aggregate commitments
    let mut aggregate_commitments = Vec::new();
    aggregate_commitments.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
    let mut fold_challenges = Vec::new();
    for &a_i in oracle_skipping_arities {
        for _ in 0..a_i {
            fold_challenges.push(transcript.sample_field_elm());
        }
        aggregate_commitments.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
    }

    // read entire final FRI oracle codeword
    let final_fri_oracle_codeword = transcript.read_field_vec();
    let final_codeword_len = 1 << inv_log_rate;
    assert_eq!(final_fri_oracle_codeword.len(), final_codeword_len);
    assert!(final_fri_oracle_codeword.iter().all(|&x| x == final_fri_oracle_codeword[0]));
    let final_fri_oracle = final_fri_oracle_codeword[0];

    verify_batched_fri_queries(
        transcript,
        log_n,
        oracle_skipping_arities,
        encoding_scheme,
        num_polynomials,
        num_queries,
        &poly_commitments,
        &lambda_powers,
        &aggregate_commitments,
        &fold_challenges,
        final_fri_oracle,
    );
}

pub fn verify_batched_fri_queries<F: Field>(
    transcript: &mut VerifierTranscript<F>,
    log_n: usize,
    oracle_skipping_arities: &[usize],
    encoding_scheme: &RandomFoldableCode<F>,
    num_polynomials: usize,
    num_queries: usize,
    unaggregated_poly_commitments: &[KeccakDigest],
    lambda_powers: &[F],
    aggregate_commitments: &[KeccakDigest],
    fold_challenges: &[F],
    final_fri_oracle: F,
) {
    profile!("verify_batched_fri_queries");
    
    let initial_codeword_len = 1 << (log_n + encoding_scheme.log_rate);
    let initial_oracle_skip_arity = *oracle_skipping_arities.get(0).unwrap_or(&1);

    // init multi inclusion proofs 
    let mut aggregate_multi_proofs: Vec<MultiInclusionProof<MerkleTreeKeccak>> = 
        (0..aggregate_commitments.len()).map(|_| MultiInclusionProof::<MerkleTreeKeccak>::new()).collect::<Vec<_>>();
    
    let mut unaggregated_multi_proofs: Vec<MultiInclusionProof<MerkleTreeKeccak>> = 
        (0..num_polynomials).map(|_| MultiInclusionProof::<MerkleTreeKeccak>::new()).collect::<Vec<_>>();

    // Collect data and indices 
    let mut aggregate_leaf_data_by_round: Vec<Vec<Vec<u8>>> = vec![Vec::new(); aggregate_commitments.len()];
    let mut aggregate_leaf_idx_by_round: Vec<Vec<usize>> = vec![Vec::new(); aggregate_commitments.len()];
    
    let mut unaggregated_leaf_data: Vec<Vec<Vec<u8>>> = vec![Vec::new(); num_polynomials];
    let mut unaggregated_leaf_idx: Vec<Vec<usize>> = vec![Vec::new(); num_polynomials];

    for _ in 0..num_queries {
        let mut round_idx = 0usize;
        let mut commit_round = 0usize;
        let mut challenge_idx = transcript.sample_usize() % (initial_codeword_len >> initial_oracle_skip_arity);
        let mut final_value = None;

        for &arity_i in oracle_skipping_arities {

            // update challenge index for next round
            let codeword_curr_len = initial_codeword_len >> round_idx;
            challenge_idx = challenge_idx % (codeword_curr_len >> arity_i);

            // determine the indices and points necessary for this rounds interpolation 
            let interp_indices = determine_interp_indices(challenge_idx, codeword_curr_len, arity_i);
            let interp_vals = transcript.read_field_vec();

            // read multi inclusion proofs for aggregate tree at layer commit_round
            for j in 0..interp_indices.len() {
                aggregate_multi_proofs[commit_round].read_next(interp_indices[j], transcript);
                
                // Collect data and indices for later verification
                aggregate_leaf_data_by_round[commit_round].push(interp_vals[j].to_bytes());
                aggregate_leaf_idx_by_round[commit_round].push(interp_indices[j]);
            }

            // At the initial commitment round, check that the committed aggregate 
            // codeword matches the linear combo of unaggregated codewords
            if commit_round == 0 {
                for pos in 0..interp_indices.len() {
                    let mut linear_combo = F::ZERO;
                    for j in 0..num_polynomials {
                        // claimed value
                        let unnagregated_value = transcript.read_field_elm();

                        // read next inclusion proof
                        unaggregated_multi_proofs[j].read_next(interp_indices[pos], transcript);
                        
                        // Collect data and indices for later verification
                        unaggregated_leaf_data[j].push(unnagregated_value.to_bytes());
                        unaggregated_leaf_idx[j].push(interp_indices[pos]);
                        
                        // build linear combination
                        linear_combo += lambda_powers[j] * unnagregated_value;
                    }
                    assert_eq!(linear_combo, interp_vals[pos]);
                }
            }

            // interpolate the expected next value from the fold challenge
            let challenges_i = &fold_challenges[round_idx .. round_idx + arity_i];
            let interpolated_value = interp_from_challenge_points(
                interp_vals,
                &interp_indices,
                arity_i,
                round_idx,
                log_n,
                encoding_scheme.log_rate,
                encoding_scheme,
                challenges_i,
            );

            let claimed_next_value = transcript.read_field_elm();
            
            // read next inclusion proof for next value
            aggregate_multi_proofs[commit_round + 1].read_next(challenge_idx, transcript);
            
            // Collect data and indices for later verification
            aggregate_leaf_data_by_round[commit_round + 1].push(claimed_next_value.to_bytes());
            aggregate_leaf_idx_by_round[commit_round + 1].push(challenge_idx);
            
            assert_eq!(interpolated_value, claimed_next_value);

            round_idx += arity_i;
            commit_round += 1;
            final_value = Some(claimed_next_value);
        }
        
        assert_eq!(final_value.unwrap(), final_fri_oracle, "inconsistent final FRI oracle");
    }

    // Verify all multi inclusion proofs for aggregate and unaggregate codewords
    for commit_round in 0..aggregate_commitments.len() {
        if !aggregate_leaf_data_by_round[commit_round].is_empty() {
            MultiInclusionProof::<MerkleTreeKeccak>::verify_proof(
                &aggregate_multi_proofs[commit_round],
                &aggregate_commitments[commit_round],
                &aggregate_leaf_data_by_round[commit_round],
                &aggregate_leaf_idx_by_round[commit_round],
            );
        }
    }

    for j in 0..num_polynomials {
        if !unaggregated_leaf_data[j].is_empty() {
            MultiInclusionProof::<MerkleTreeKeccak>::verify_proof(
                &unaggregated_multi_proofs[j],
                &unaggregated_poly_commitments[j],
                &unaggregated_leaf_data[j],
                &unaggregated_leaf_idx[j],
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{field::baby_bear::BabyBearField, iopp::{merkle_tree::MerkleTreeKeccak, fri::DEFAULT_ORACLE_SKIP}, core::test_utils::random_mle};
    use rand::{SeedableRng, rngs::StdRng};

    type F = BabyBearField;
    type MT = MerkleTreeKeccak;
    const NUM_QUERIES: usize = 20;
    const RFC_SEED: u64 = 0;
    const NUM_MLES: usize = 3;
    const LOG_N: usize = 5;

    fn run_batched_fri_composable(log_n: usize, target_oracle_skip_arity: usize, valid_proof: bool) {
        let mut rng = StdRng::seed_from_u64(0);
        let inv_log_rate = 2;

        // setup input and challenges
        let polynomials = (0..NUM_MLES).map(|_| random_mle(&mut rng, log_n)).collect::<Vec<Vec<F>>>();

        // setup protocol
        let encoding_scheme = RandomFoldableCode::new(inv_log_rate, RFC_SEED);
        let mut fri = BatchedFRI::<F, MT>::new(log_n, inv_log_rate, target_oracle_skip_arity, encoding_scheme);
        let mut transcript = ProverTranscript::new();

        // FRI commit phase
        fri.commit(&polynomials, &mut transcript).unwrap();

        // Corrupt the aggregate if testing invalid proof
        if !valid_proof {
            // Corrupt the aggregate layer-0 codeword at index 0
            // This will cause the aggregation check to fail when index 0 is queried
            fri.fri.round_codewords[0][0] = fri.fri.round_codewords[0][0] + F::ONE;
            
            // Update the aggregate Merkle tree to match the invalid aggregate
            // (The commitment in transcript is still for original, so verification will fail)
            let serialized = crate::core::utils::serialize_field_elements(&fri.fri.round_codewords[0]);
            let merkle_input: Vec<&[u8]> = serialized.iter().map(|x| x.as_slice()).collect();
            fri.fri.merkle_trees[0] = MT::new();
            fri.fri.merkle_trees[0].ingest_data(&merkle_input);
        }

        // Fold according to oracle_skipping_arities pattern
        // The fold function internally determines commit rounds based on oracle_skipping_arities
        for &a_i in &fri.fri.oracle_skipping_arities.clone() {
            for _arity_idx in 0..a_i {
            let challenge = transcript.sample_field_elm();
            fri.fold(challenge, &mut transcript).unwrap();
            }
        }
        let _output = fri.finalize(&mut transcript).unwrap();

        fri.prove_queries(NUM_QUERIES, &mut transcript).unwrap();

        //  FRI query phase
        let mut verifier_transcript = transcript.to_verifier();

        verify_batched_fri_non_interactive(
            &mut verifier_transcript,
            fri.log_n,
            fri.inv_log_rate,
            &fri.fri.oracle_skipping_arities,
            &fri.encoding_scheme,
            NUM_MLES,
            NUM_QUERIES,
        );
    }

    #[test]
    fn test_batched_fri_composable_oracle_skip_arity_default() {
        run_batched_fri_composable(LOG_N, DEFAULT_ORACLE_SKIP, true);
    }

    #[test]
    fn test_batched_fri_composable_oracle_skip_arity_1() {
        run_batched_fri_composable(LOG_N, 1, true);
    }

    #[test]
    fn test_batched_fri_composable_oracle_skip_arity_2() {
        run_batched_fri_composable(LOG_N, 2, true);
    }

    #[test]
    fn test_fri_composable_arity_3() {
        run_batched_fri_composable(LOG_N, 3, true);
    }

    #[test]
    fn test_batched_fri_composable_oracle_skip_arity_4() {
        run_batched_fri_composable(LOG_N, 4, true);
    }

    #[test]
    #[should_panic]
    fn test_batched_fri_composable_oracle_skip_arity_1_invalid() {
        run_batched_fri_composable(LOG_N, 1, false);
    }

    #[test]
    #[should_panic]
    fn test_batched_fri_composable_oracle_skip_arity_2_invalid() {
        run_batched_fri_composable(LOG_N, 2, false);
    }

    #[test]
    #[should_panic]
    fn test_batched_fri_composable_oracle_skip_arity_3_invalid() {
        run_batched_fri_composable(LOG_N, 3, false);
    }

    #[test]
    #[should_panic]
    fn test_batched_fri_composable_oracle_skip_arity_4_invalid() {
        run_batched_fri_composable(LOG_N, 4, false);
    }
}