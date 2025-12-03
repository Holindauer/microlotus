use crate::{
    profile, field::{field::Field, extension_field::ExtensionField}, 
    sumcheck::sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic},
    pcs::basefold::BasefoldProver, 
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::{eq_r_eval, tensor_expand, Error, fold_codeword_high_to_low}},
    iopp::{
        random_foldable_code::RandomFoldableCode, merkle_tree::{MerkleTree, KeccakDigest},
        fri::{FRI, FRIProver, verify_fri_queries, oracle_skip_by_target_increment}
    },
    sumcheck::zerocheck::{ZerocheckProver},
};

/// Interleaved Zerocheck/FRI Prover
/// Zerocheck composition: C(x) = (a(x) * b(x) - c(x)) * eq_r(x)
#[derive(Clone, Debug)]
pub struct BatchedInterleavedZerocheckProver<'a, F, K, MT> 
where 
    F: Field,
    K: ExtensionField<F>,
    MT: MerkleTree,
{
    pub fold_direction: FoldDirection,
    pub zerocheck_prover: ZerocheckProver<F, K>,
    pub fri: FRI<'a, K, MT>,
    num_fri_queries: usize,
    log_n: usize,
}

impl<'a, F, K, MT> BatchedInterleavedZerocheckProver<'a, F, K, MT> 
where 
    F: Field,
    K: ExtensionField<F>,
    MT: MerkleTree,
{
    pub fn new(
        a: Vec<K>,
        b: Vec<K>,
        c: Vec<K>,
        fold_direction: FoldDirection,
        num_fri_queries: usize,
        target_oracle_skip_arity: usize,
        inv_log_rate: usize,
        encoding_scheme: &'a RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>
    ) -> Self {
        profile!("InterleavedZerocheckFRIProver::new");
        assert_eq!(a.len(), b.len());
        assert_eq!(a.len(), c.len());

        let log_n = a.len().ilog2() as usize;

        // write zerocheck challenges to transcript
        let zerocheck_challenges = transcript.sample_field_vector(log_n); // TODO move this after the FRI commitment
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenges);

        // construct r(x, y, z)
        let r = construct_abc_packed_lsb(&a, &b, &c);
        let r_log_n = r.len().ilog2() as usize;

        // FRI commitment on each mle in the composition
        let mut fri = FRI::new(r_log_n, inv_log_rate, target_oracle_skip_arity, &encoding_scheme);
        fri.commit(&r, transcript).unwrap();

        let zerocheck_prover = ZerocheckProver::new(
            a, b, c, eq_zerocheck_challenge, fold_direction, K::ZERO);
        
        Self { fold_direction, zerocheck_prover, fri, log_n, num_fri_queries }
    }
    
    pub fn sum_composition(a: &[F], b: &[F], c: &[F]) -> F {
        profile!("MleCheckProver::sum_composition");
        (0..a.len()).fold(F::ZERO, |sum, i| sum + (a[i] * b[i]) - c[i])
    }

    pub fn sum_zerocheck_composition(a: &[K], b: &[K], c: &[K], eq_zerocheck_challenge: &[K]) -> K {
        profile!("MleCheckProver::sum_composition");
        
        (0..a.len()).fold(K::ZERO, |sum, i| {
            sum + ((a[i] * b[i]) - c[i]) * eq_zerocheck_challenge[i]
        })
    }

   pub fn prove(&mut self, transcript: &mut ProverTranscript<K>) -> Result<(), Error> {
        profile!("InterleavedZerocheckFRIProver::prove");

        // fold over run sumcheck over x variables
        let mut claim = K::ZERO;
        for _ in 0..self.log_n {
            let round_msg = self.execute().unwrap();
            transcript.write_field_vec(&round_msg);

            let challenge = transcript.sample_field_elm();

            claim = check_round_msg_consistency_quadratic(&round_msg, claim, challenge);

            self.fold(challenge, transcript).unwrap();
        }

        // write the codeword for r(challenge, y, z) to transcript w/ 
        // the y, z variables still free
        let round_codeword = self.fri.round_codewords.last().expect("codeword not found").clone();
        transcript.write_field_vec(&round_codeword);

        // ! todo: remove this, may require refactor to FRI
        // ! fold the remaining variables of the codeword
        for _ in 0..2 {
            let final_challenge = transcript.sample_field_elm();
            self.fold(final_challenge, transcript).unwrap();
        }

        self.fri.prove_queries(self.num_fri_queries, transcript).unwrap();

        Ok(())
    }
}

impl<'a, F, K, MT> BasefoldProver<K> for BatchedInterleavedZerocheckProver<'a, F, K, MT> 
where 
    F: Field,
    K: ExtensionField<F>,
    MT: MerkleTree,
{
    fn execute(&mut self) -> Result<Vec<K>, Error> {
        Ok(self.zerocheck_prover.execute()?)
    }
    
    fn fold(&mut self, challenge: K, transcript: &mut ProverTranscript<K>) -> Result<(), Error> {
        self.zerocheck_prover.fold(challenge)?;
        self.fri.fold(challenge, transcript)?;
        Ok(())
    }
    
    fn finalize(self, transcript: &mut ProverTranscript<K>) -> Result<(Vec<K>, Vec<K>), Error>{

        // finalize zerocheck sumcheck
        let zerocheck_final_claim = self.zerocheck_prover.finalize()?;

        // finalize each FRI instance
        let fri_final_oracle = self.fri.finalize(transcript)?;

        Ok((vec![fri_final_oracle], zerocheck_final_claim))
    }
}

/// NOTE: The final consistency check is NOT performed in this function.
/// It is expected that the caller performs this check after calling this
/// function.
pub fn verify_interleaved_zerocheck_fri_non_interactive_batched_proof<F: Field, K: ExtensionField<F>>(
    transcript: &mut VerifierTranscript<K>,
    encoding_scheme: RandomFoldableCode<K>,
    num_fri_queries: usize,
    target_oracle_skip_arity: usize,
    log_n: usize,
) {
    // sample zerocheck challenges from transcript
    let zerocheck_challenges = transcript.sample_field_vector(log_n);

    // read initial fri commitments from transcript
    let initial_fri_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());

    // read round commits/msgs/challenges from transcript
    // Note: FRI commitments are written only on commit rounds, not after every fold
    // We need to read them interleaved with challenges based on fri_oracle_skipping_arities
    let mut challenges = vec![];
    let mut round_msgs = vec![];
    let mut fri_commits = vec![initial_fri_commit];
    
    // The FRI uses r_log_n = log_n + 2 (from r(x, y, z) construction)
    // So fri_oracle_skipping_arities should sum to log_n + 2, not log_n
    let fri_oracle_skipping_arities = oracle_skip_by_target_increment(log_n + 2, target_oracle_skip_arity).unwrap();
    
    // Verify that fri_oracle_skipping_arities sums to log_n + 2
    let total_folds: usize = fri_oracle_skipping_arities.iter().sum();
    debug_assert_eq!(total_folds, log_n + 2, "fri_oracle_skipping_arities must sum to log_n + 2");
    
    // Track which commit round we're in to know when to read commitments
    let mut commit_round_idx = 0;
    let mut folds_in_current_round = 0;

    for _ in 0..log_n {
        round_msgs.push(transcript.read_field_vec());
        challenges.push(transcript.sample_field_elm());
        
        // FRI fold happens here
        folds_in_current_round += 1;
        
        // Check if this round makes a commit
        if commit_round_idx < fri_oracle_skipping_arities.len() {
            let arity = fri_oracle_skipping_arities[commit_round_idx];
            if folds_in_current_round == arity {
                // This fold completed a commit round, read the commitment
                fri_commits.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
                commit_round_idx += 1;
                folds_in_current_round = 0;
            }
        }
    }

    let round_codeword = transcript.read_field_vec();
    assert_eq!(round_codeword.len(), 4 * (1 << encoding_scheme.log_rate));

    // ! todo: remove this, may require refactor to FRI
    // ! read the remaining 2 fri rounds
    // ! this is the same logic as above, but it is not necessary to make or commit to these
    for _ in 0..2 {
        challenges.push(transcript.sample_field_elm());
        
        // FRI fold happens here
        folds_in_current_round += 1;
        
        // Check if this round makes a commit
        if commit_round_idx < fri_oracle_skipping_arities.len() {
            let arity = fri_oracle_skipping_arities[commit_round_idx];
            if folds_in_current_round == arity {
                fri_commits.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
                commit_round_idx += 1;
                folds_in_current_round = 0;
            }
        }
    }
    
    // Verify we read all expected commitments
    debug_assert_eq!(fri_commits.len(), 1 + fri_oracle_skipping_arities.len(), "Should have read all FRI commitments");
    
    verify_fri_queries(transcript, &fri_commits, &challenges, num_fri_queries, log_n + 2, &fri_oracle_skipping_arities, &encoding_scheme);

    // verify basefold main loop from each round msg and challenge read
    let mut claim = K::ZERO;
    for (round_msg, &challenge) in round_msgs.iter().zip(challenges.iter()) {
        let next_claim = check_round_msg_consistency_quadratic(round_msg, claim, challenge);
        claim = next_claim;
    }

    // ensure zerocheck claim holds
    assert_eq!(claim, K::ZERO, "zerocheck reduction is not zero");

    let (a_of_r, b_of_r, c_of_r) = extract_a_b_c_from_r_encoded(&round_codeword, log_n, &encoding_scheme, log_n + 2); 

    let compose = a_of_r * b_of_r - c_of_r;
    assert_eq!(compose, K::ZERO);

    let eq_at_r = eq_r_eval(&challenges[..log_n], &zerocheck_challenges);
    assert_eq!(compose * eq_at_r, claim);
}

/// a(x) * b(x) - c(x) variant
/// 
/// Define r(x, y, z) as
/// 
/// r(x, 0, 0) = a(x)
/// r(x, 0, 1) = b(x)
/// r(x, 1, 0) = c(x)
/// r(x, 1, 1) = 0
fn construct_abc_packed_lsb<K: Field>(a: &[K], b: &[K], c: &[K]) -> Vec<K> {
    assert_eq!(a.len(), b.len());
    assert_eq!(a.len(), c.len());
    let n_vars = a.len().ilog2() as usize;
    let mut r = vec![K::ZERO; 1 << (n_vars + 2)];
    for x in 0..(1 << n_vars) {
        let base = x << 2;
        r[base + 0] = a[x];
        r[base + 1] = b[x];
        r[base + 2] = c[x];
        r[base + 3] = K::ZERO; 
    }
    r
}

fn extract_a_b_c_from_r_encoded<K: Field>(
    r: &[K],
    _fold_round: usize, // unused now
    encoding_scheme: &RandomFoldableCode<K>,
    preimage_log_n: usize, // log n of the pre image of the unfolded codeword
) -> (K, K, K) {
    // After the X-folds, there are 2 logical vars left (y,z).
    // Use the encoded fold for those exact rounds.
    let round_y = encoding_scheme.log_rate + (preimage_log_n - 1 - 2);
    let round_z = encoding_scheme.log_rate + (preimage_log_n - 1 - 1);

    let eval_at = |ty: K, tz: K| -> K {
        let mut cw = r.to_vec();
        fold_codeword_high_to_low(&mut cw, ty, encoding_scheme, round_y, preimage_log_n); 
        fold_codeword_high_to_low(&mut cw, tz, encoding_scheme, round_z, preimage_log_n); 
        cw[0]
    };

    let a = eval_at(K::ZERO, K::ZERO); // (y,z) = (0,0)
    let b = eval_at(K::ZERO, K::ONE);  // (0,1)
    let c = eval_at(K::ONE,  K::ZERO); // (1,0)
    (a, b, c)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower},
        core::{utils::{tensor_expand, fold_mle_high_to_low}, test_utils::random_mle},
        iopp::merkle_tree::MerkleTreeKeccak,
        pcs::ring_switching::lift_unpacked_mle_coeffs,
    };
    use rand::{rngs::StdRng, SeedableRng};

    type F = FermatPrimeField;
    type K = FermatTower<F>;
    type MT = MerkleTreeKeccak;

    const N_VARS: usize = 8;
    const INV_LOG_RATE: usize = 1;
    const NUM_FRI_QUERIES: usize = 10;
    const RFC_SEED: u64 = 0;
    
    #[test]
    fn test_r_construction_lsb() {
        let mut rng = StdRng::seed_from_u64(0);

        // Sample the three MLEs over N_VARS bits
        let a = random_mle::<K>(&mut rng, N_VARS);
        let b = random_mle::<K>(&mut rng, N_VARS);
        let c = random_mle::<K>(&mut rng, N_VARS);

        // Pack into a single (N_VARS+2)-variate array with Z1,Z2 as LSBs
        let r = construct_abc_packed_lsb(&a, &b, &c);

        // verify the relationship between a, b, c, and r
        for i in 0..r.len() {
            let z_pair = i & 0b11;   // two LSBs are (y, z) packed as 2-bit number
            let x      = i >> 2;     // upper bits are X
            match z_pair {
                0b00 => assert_eq!(r[i], a[x]),
                0b01 => assert_eq!(r[i], b[x]),
                0b10 => assert_eq!(r[i], c[x]),
                0b11 => assert_eq!(r[i], K::ZERO),
                _ => unreachable!(),
            }
        }
    }

    /// We can extract a(alpha), b(alpha), c(alpha) from r(alpha, y, z) 
    /// by extracting
    /// r(alpha, 0, 0) = a(alpha)
    /// r(alpha, 0, 1) = b(alpha)
    /// r(alpha, 1, 0) = c(alpha)
    /// r(alpha, 1, 1) = 0
    fn extract_a_b_c_from_r<K: Field>(r: &[K]) -> (K, K, K) {
        assert_eq!(r.len(), 4);
        let a_r = r[0]; // y=0, z=0
        let b_r = r[1]; // y=0, z=1
        let c_r = r[2]; // y=1, z=0
        (a_r, b_r, c_r)
    }

    #[test]
    fn test_abc_extraction_from_r_lsb() {
        let mut rng = StdRng::seed_from_u64(0);

        // Sample the three MLEs over N_VARS bits
        let a = random_mle::<K>(&mut rng, N_VARS);
        let b = random_mle::<K>(&mut rng, N_VARS);
        let c = random_mle::<K>(&mut rng, N_VARS);

        // Pack into a single (N_VARS+2)-variate array with Z1,Z2 as LSBs
        let r = construct_abc_packed_lsb(&a, &b, &c);

        // challenges over the x variables
        let challenges: Vec<K> = (0..N_VARS).map(|_| K::random(&mut rng)).collect();

        // Manually fold  a(r), b(r), c(r)
        let mut a_fold = a.clone();
        let mut b_fold = b.clone();
        let mut c_fold = c.clone();
        for &alpha in &challenges {
            fold_mle_high_to_low(&mut a_fold, alpha);
            fold_mle_high_to_low(&mut b_fold, alpha);
            fold_mle_high_to_low(&mut c_fold, alpha);
        }
        assert_eq!(a_fold.len(), 1);
        assert_eq!(b_fold.len(), 1);
        assert_eq!(c_fold.len(), 1);

        // Fold the packed table R through the SAME high→low X-challenges.
        // Z1,Z2 (LSBs) remain, giving a length-4 vector.
        let mut r_fold = r.clone();
        for &alpha in &challenges {
            fold_mle_high_to_low(&mut r_fold, alpha);
        }
        assert_eq!(r_fold.len(), 4);

        // extract a(r), b(r), c(r) from r_fold
        let (a_r_extracted, b_r_extracted, c_r_extracted) = extract_a_b_c_from_r(&r_fold);
        let extracted_composition_eval = a_r_extracted * b_r_extracted - c_r_extracted;

        assert_eq!(extracted_composition_eval, a_fold[0] * b_fold[0] - c_fold[0]);
    }

    #[test]
    fn test_abc_extraction_from_r_encoded_lsb() {
        let mut rng = StdRng::seed_from_u64(0);

        // Sample the three MLEs over N_VARS bits
        let a = random_mle::<K>(&mut rng, N_VARS);
        let b = random_mle::<K>(&mut rng, N_VARS);
        let c = random_mle::<K>(&mut rng, N_VARS);

        // Pack into a single (N_VARS+2)-variate array with Z1,Z2 as LSBs
        let r = construct_abc_packed_lsb(&a, &b, &c);

        let r_log_n = r.len().ilog2() as usize; // == N_VARS + 2
        let encoding_scheme = RandomFoldableCode::new(INV_LOG_RATE, RFC_SEED);

        let challenges: Vec<K> = (0..N_VARS).map(|_| K::random(&mut rng)).collect();

        // Fold each mle through the challenges
        let mut a_fold = a.clone();
        let mut b_fold = b.clone();
        let mut c_fold = c.clone();
        for &alpha in &challenges {
            fold_mle_high_to_low(&mut a_fold, alpha);
            fold_mle_high_to_low(&mut b_fold, alpha);
            fold_mle_high_to_low(&mut c_fold, alpha);
        }
        assert_eq!(a_fold.len(), 1);
        assert_eq!(b_fold.len(), 1);
        assert_eq!(c_fold.len(), 1);
        
        // Fold the encoded table through the SAME high→low X-challenges,
        // using the *codeword-aware* fold with a proper round index.
        let mut r_encoded = encoding_scheme.encode(&r);
        for (round, &alpha) in challenges.iter().enumerate() {
            fold_codeword_high_to_low(&mut r_encoded, alpha, &encoding_scheme, round, r_log_n);
        }
        let block = 1 << encoding_scheme.log_rate;
        assert_eq!(r_encoded.len(), 4 * block);
        
        // extract a(r), b(r), c(r) from the encoded, X-folded codeword
        let (a_r_extracted, b_r_extracted, c_r_extracted) =
            extract_a_b_c_from_r_encoded(&r_encoded, 0, &encoding_scheme, r_log_n);

        // ensure each extracted value is the same as the manually folded value
        assert_eq!(a_r_extracted, a_fold[0]);
        assert_eq!(b_r_extracted, b_fold[0]);
        assert_eq!(c_r_extracted, c_fold[0]);
    }   

    fn setup_zerocheck_valid(
        fold_direction: FoldDirection,
        encoding_scheme: &RandomFoldableCode<K>,
        valid_claim: bool,
        target_oracle_skip_arity: usize
    ) -> (BatchedInterleavedZerocheckProver<'_, F, K, MT>, Vec<K>, ProverTranscript<K>) {
        let mut rng = StdRng::seed_from_u64(0);

        // valid r1cs composition: (a * b) - c = 0
        let a = random_mle::<F>(&mut rng, N_VARS);
        let b = match valid_claim {
            true => vec![F::ONE; 1 << N_VARS],          // composition will eval to 0 across domain
            false => random_mle::<F>(&mut rng, N_VARS), // composition wont eval to 0 across domain
        };
        let c = a.clone();

        let a_lifted = lift_unpacked_mle_coeffs(&a);
        let b_lifted = lift_unpacked_mle_coeffs(&b);
        let c_lifted = lift_unpacked_mle_coeffs(&c);

        // subfield composition is zero over all points in the domain
        let sum_composition = BatchedInterleavedZerocheckProver::<'_, F, K, MT>::sum_composition(&a, &b, &c);
        assert_eq!(sum_composition, F::ZERO);

        let zerocheck_challenges = (0..N_VARS).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenges);

        // evaluating the composition at a random point will also be 0 if the
        // the composition truly evaluates to the zero polynomial
        let sum_zerocheck_composition = BatchedInterleavedZerocheckProver::<'_, F, K, MT>::sum_zerocheck_composition(
                &a_lifted, &b_lifted, &c_lifted, &eq_zerocheck_challenge);

        assert_eq!(sum_zerocheck_composition, K::ZERO);

        let fold_challenges = (0..N_VARS).map(|_| K::random(&mut rng)).collect::<Vec<K>>();

        let mut transcript = ProverTranscript::<K>::new(0);
        let prover = BatchedInterleavedZerocheckProver::new(
            a_lifted, b_lifted, c_lifted, fold_direction, NUM_FRI_QUERIES, target_oracle_skip_arity, INV_LOG_RATE, &encoding_scheme, &mut transcript);

        (prover, fold_challenges, transcript)
    }

    fn prove_and_verify(fold_direction: FoldDirection, valid_claim: bool) {
        let encoding_scheme = RandomFoldableCode::new(INV_LOG_RATE, RFC_SEED);

        let target_oracle_skip_arity = 1;

        let (mut prover, _, mut transcript) =  setup_zerocheck_valid(
            fold_direction, &encoding_scheme, valid_claim, target_oracle_skip_arity);

        prover.prove(&mut transcript).unwrap();

        let mut verifier_transcript = transcript.to_verifier();

        verify_interleaved_zerocheck_fri_non_interactive_batched_proof(
            &mut verifier_transcript,
            encoding_scheme,
            NUM_FRI_QUERIES,
            target_oracle_skip_arity,
            N_VARS
        );
    }

    #[test]
    fn test_zerocheck_high_to_low_valid() {
        prove_and_verify(FoldDirection::HighToLow, true);
    }

    #[test]
    fn test_zerocheck_low_to_high_valid() {
        prove_and_verify(FoldDirection::LowToHigh, true);
    }

    #[test]
    #[should_panic]
    fn test_zerocheck_high_to_low_invalid() {
        prove_and_verify(FoldDirection::HighToLow, false);
    }

    #[test]
    #[should_panic]
    fn test_zerocheck_low_to_high_invalid() {
        prove_and_verify(FoldDirection::LowToHigh, false);
    }
}