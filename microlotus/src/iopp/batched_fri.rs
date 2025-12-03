use crate::{
    field::field::Field,
    core::{utils::Error, transcript::{ProverTranscript, VerifierTranscript}},
    iopp::{fri::{commit_codeword, interp_from_challenge_points, determine_interp_indices, FRI, FRIProver}, random_foldable_code::RandomFoldableCode, merkle_tree::{MerkleTree, InclusionProof, KeccakDigest, MerkleTreeKeccak}},
    profile,
};

pub trait BatchedFRIProver<F: Field, MT: MerkleTree> {
    fn commit(&mut self, polynomials: &Vec<Vec<F>>, transcript: &mut ProverTranscript<F>) -> Result<(), Error>;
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
pub struct BatchedFRI<'a, F: Field, MT: MerkleTree> {
    pub log_n: usize,
    pub inv_log_rate: usize,
    pub encoding_scheme: &'a RandomFoldableCode<F>,
    pub oracle_skipping_arities: Vec<usize>,
    pub fri: FRI<'a, F, MT>,
    pub unaggregated_codewords: Vec<Vec<F>>,
    pub unaggregated_merkle_trees: Vec<MT>,
    pub lambda_powers: Option<Vec<F>>,
}

impl<'a, F: Field, MT: MerkleTree> BatchedFRI<'a, F, MT> {
    /// If no oracle skipping arities are provided, it is assumed the default arity is 1 across rounds
    pub fn new(
        log_n: usize,  
        inv_log_rate: usize,  
        oracle_skipping_arities: Option<Vec<usize>>,
        encoding_scheme: &'a RandomFoldableCode<F>
    ) -> Self {
        profile!("BatchedFRI::new");

        // default per round arity to 1 if no oracle skipping arities are provided
        let oracle_skipping_arities = oracle_skipping_arities.unwrap_or(vec![1; log_n]);

        let sum_arities = oracle_skipping_arities.iter().sum::<usize>();
        debug_assert!(sum_arities == log_n);

        // init fri instance for the aggregate polynomial
        let fri = FRI::new(log_n, inv_log_rate, Some(oracle_skipping_arities.clone()), encoding_scheme);

        Self {
            log_n,
            inv_log_rate,
            encoding_scheme,
            oracle_skipping_arities,
            fri,
            unaggregated_codewords: Vec::new(),
            unaggregated_merkle_trees: Vec::new(),
            lambda_powers: None,
        }
    }

    // set batching scalars as powers of a random field elm 
    pub fn set_lambda_powers(&mut self, transcript: &mut ProverTranscript<F>, num_polynomials: usize) {
        // let lambda0 = transcript.sample_field_elm();
        // let mut lambda_powers = Vec::with_capacity(num_polynomials);
        // let mut pow = F::ONE;
        // for _ in 0..num_polynomials {
        //     lambda_powers.push(pow);
        //     pow = pow * lambda0;
        // }

        let lambda = transcript.sample_field_elm();
        let lambda_powers = (0..num_polynomials).fold(vec![lambda], |mut acc, i| { acc.push(acc[i] * lambda); acc });

        self.lambda_powers = Some(lambda_powers);
    }
}

impl<'a, F: Field, MT: MerkleTree> BatchedFRIProver<F, MT> for BatchedFRI<'a, F, MT> 
{
    fn commit(&mut self, polynomials: &Vec<Vec<F>>, transcript: &mut ProverTranscript<F>) -> Result<(), Error> {
        profile!("BatchedFRI::commit");

        // commit to unaggregated polynomials
        for polynomial in polynomials {
            let codeword = self.encoding_scheme.encode(polynomial);
            let mut merkle_tree = MT::new();
            commit_codeword(&codeword, transcript, &mut merkle_tree)?;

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

        for _ in 0..num_queries {
            let (mut codeword_idx, mut round_idx, mut commit_round) = (0, 0, 0);

            // sample challenge index
            let mut challenge_idx = transcript.sample_usize(); 

            for &arity_i in &self.oracle_skipping_arities {
                let codeword_curr = &self.fri.round_codewords[codeword_idx];
                let codeword_next = &self.fri.round_codewords[codeword_idx + arity_i];

                let codeword_curr_len = codeword_curr.len();
                challenge_idx = challenge_idx % (codeword_curr_len >> arity_i);

                // indices needed for interpolation at this round
                let interp_indices = determine_interp_indices(challenge_idx, codeword_curr_len, arity_i);
                let interp_vals: Vec<F> = interp_indices.iter().map(|&k| codeword_curr[k]).collect();

                // send interpolant values and inclusion proofs under aggregate tree
                transcript.write_field_vec(&interp_vals);
                for &k in &interp_indices {
                    let proof = self.fri.merkle_trees[commit_round].inclusion_proof_by_index(k);
                    transcript.write_bytes(&proof.to_bytes());
                }

                // Aggregation check ONLY at layer-0: open each g_k(k) and prove f0(k) == Σ λ0^j g_j(k)
                if commit_round == 0 {
                    // for each index k, send all g_j[k] + inclusion proofs under unaggregated_merkle_trees[j]
                    for &k in &interp_indices {
                        for (j, unaggregated_value) in self.unaggregated_codewords.iter().enumerate() {
                            transcript.write_field_elm(unaggregated_value[k]);
                            let proof = self.unaggregated_merkle_trees[j].inclusion_proof_by_index(k);
                            transcript.write_bytes(&proof.to_bytes());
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
                    self.encoding_scheme,
                    challenges_i,
                );

                // send actual next-layer value + inclusion proof under next aggregate commit
                let claimed_next_value = codeword_next[challenge_idx];
                transcript.write_field_elm(claimed_next_value);
                let next_inclusion_proof = self.fri.merkle_trees[commit_round + 1].inclusion_proof_by_index(challenge_idx);
                transcript.write_bytes(&next_inclusion_proof.to_bytes());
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

            // verify aggregate proofs at layer commit_round
            for j in 0..interp_indices.len() {
                let proof = InclusionProof::from_bytes(&transcript.read_bytes());
                assert!(MerkleTreeKeccak::verify_inclusion_proof(
                    &interp_vals[j].to_bytes(), &proof, &aggregate_commitments[commit_round]));
            }

            // At the initial commitment round, check that the committed aggregate 
            // codeword matches the linear combo of unaggregated codewords
            if commit_round == 0 {
                for pos in 0..interp_indices.len() {
                    let mut linear_combo = F::ZERO;
                    for j in 0..num_polynomials {

                        // claimed value
                        let unnagregated_value = transcript.read_field_elm();

                        // verify inclusion
                        let inclusion_proof = InclusionProof::from_bytes(&transcript.read_bytes());
                        assert!(MerkleTreeKeccak::verify_inclusion_proof(&unnagregated_value.to_bytes(), &inclusion_proof, &unaggregated_poly_commitments[j]));
                        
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
            let next_inclusion_proof = InclusionProof::from_bytes(&transcript.read_bytes());

            assert!(MerkleTreeKeccak::verify_inclusion_proof(&claimed_next_value.to_bytes(), &next_inclusion_proof, &aggregate_commitments[commit_round + 1]));
            assert_eq!(interpolated_value, claimed_next_value);

            round_idx += arity_i;
            commit_round += 1;
            final_value = Some(claimed_next_value);
        }
        
        assert_eq!(final_value.unwrap(), final_fri_oracle, "inconsistent final FRI oracle");
    }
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
    const NUM_MLES: usize = 3;

    fn run_fri_composable(log_n: usize, oracle_skipping_arities: Vec<usize>, valid_proof: bool) {
        let mut rng = StdRng::seed_from_u64(0);
        let inv_log_rate = 2;
        let n = 1 << log_n;

        // setup input and challenges
        let polynomials = (0..NUM_MLES).map(|_| 
            (0..n).map(|_| F::random(&mut rng)).collect::<Vec<F>>()
        ).collect::<Vec<Vec<F>>>();

        // setup protocol
        let encoding_scheme = RandomFoldableCode::new(inv_log_rate, RFC_SEED);
        let mut fri = BatchedFRI::<F, MT>::new(log_n, inv_log_rate, Some(oracle_skipping_arities.clone()), &encoding_scheme);
        let mut transcript = ProverTranscript::new(0);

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
        for &a_i in &oracle_skipping_arities {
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
            &fri.oracle_skipping_arities,
            fri.encoding_scheme,
            NUM_MLES,
            NUM_QUERIES,
        );
    }

    #[test]
    fn test_fri_composable_arity_all_ones() {
        let (log_n, oracle_skipping_arities) = (5, vec![1, 1, 1, 1, 1]);
        run_fri_composable(log_n, oracle_skipping_arities, true);
    }

    #[test]
    fn test_fri_composable_arity_2_2_1() {
        let (log_n, oracle_skipping_arities) = (5, vec![2, 2, 1]);
        run_fri_composable(log_n, oracle_skipping_arities, true);
    }

    #[test]
    fn test_fri_composable_arity_2_1_2() {
        let (log_n, oracle_skipping_arities) = (5, vec![2, 1, 2]);
        run_fri_composable(log_n, oracle_skipping_arities, true);
    }

    #[test]
    fn test_fri_composable_arity_1_4() {
        let (log_n, oracle_skipping_arities) = (5, vec![1, 4]);
        run_fri_composable(log_n, oracle_skipping_arities, true);
    }

    #[test]
    #[should_panic]
    fn test_fri_composable_arity_all_ones_invalid() {
        let (log_n, oracle_skipping_arities) = (5, vec![1, 1, 1, 1, 1]);
        run_fri_composable(log_n, oracle_skipping_arities, false);
    }

    #[test]
    #[should_panic]
    fn test_fri_composable_arity_2_2_1_invalid() {
        let (log_n, oracle_skipping_arities) = (5, vec![2, 2, 1]);
        run_fri_composable(log_n, oracle_skipping_arities, false);
    }

    #[test]
    #[should_panic]
    fn test_fri_composable_arity_2_1_2_invalid() {
        let (log_n, oracle_skipping_arities) = (5, vec![2, 1, 2]);
        run_fri_composable(log_n, oracle_skipping_arities, false);
    }

    #[test]
    #[should_panic]
    fn test_fri_composable_arity_1_4_invalid() {
        let (log_n, oracle_skipping_arities) = (5, vec![1, 4]);
        run_fri_composable(log_n, oracle_skipping_arities, false);
    }
}
