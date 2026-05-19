use crate::{
    core::{
        transcript::{ProverTranscript, VerifierTranscript},
        utils::Error,
    },
    field::{extension_field::ExtensionField, field::Field},
    iopp::{
        fri::{
            FRI, FRIProver, fold_codeword_high_to_low, oracle_skip_by_target_increment,
            verify_fri_queries,
        },
        merkle_tree::{KeccakDigest, MerkleTree},
        rfc_prebuilt_table::RandomFoldableCode,
    },
    pcs::basefold::BasefoldProver,
    profile,
    sumcheck::bivariate_mlecheck::BivariateMLECheckProver,
    sumcheck::sumcheck::{FoldDirection, SumcheckProver, check_round_msg_consistency_quadratic},
};
use std::marker::PhantomData;

/// Interleaved Sumcheck/FRI Prover w/ Commitment Batching
///
/// Zerocheck composition: C(x) = p(x) * q(x)
///
/// Commitment is made to r(x, z) = p(x) * z + q(x)
///
/// And q(alpha), p(alpha) are extracted from r(alpha, z) by interpolation
#[derive(Clone, Debug)]
pub struct BatchedInterleavedSumcheckProver<F, K, MT>
where
    F: Field,
    K: ExtensionField<F>,
    MT: MerkleTree,
{
    pub fold_direction: FoldDirection,
    pub fri: FRI<K, MT>,
    pub mlecheck_prover: BivariateMLECheckProver<K>,
    claim: K,
    num_fri_queries: usize,
    log_n: usize,
    _phantom: PhantomData<F>,
}

impl<F, K, MT> BatchedInterleavedSumcheckProver<F, K, MT>
where
    F: Field,
    K: ExtensionField<F>,
    MT: MerkleTree,
{
    pub fn new(
        p: Vec<K>,
        q: Vec<K>,
        claim: K,
        fold_direction: FoldDirection,
        num_fri_queries: usize,
        target_oracle_skip_arity: usize,
        inv_log_rate: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
    ) -> Self {
        profile!("BatchedInterleavedSumcheck::new");
        assert_eq!(p.len(), q.len());

        // write the claim to the transcript
        transcript.write_field_elm(claim);

        let log_n = p.len().ilog2() as usize;

        // construct r(x, z) = p(x) * z + q(x) with z in the lsb position
        let r = construct_r_lsb(&q, &p);

        // FRI commitment on each mle in the composition
        // The FRI commitment is made to r(x, z), which is +1 variable more than p and q
        let mut fri = FRI::new(log_n + 1, inv_log_rate, target_oracle_skip_arity);
        fri.commit(&r, &encoding_scheme, transcript).unwrap();

        // setup mle check prover for sumcheck over p(x) * q(x)
        let mlecheck_prover = BivariateMLECheckProver::new(p, q, claim, fold_direction);

        Self {
            fold_direction,
            fri,
            mlecheck_prover,
            claim,
            log_n,
            num_fri_queries,
            _phantom: PhantomData,
        }
    }

    pub fn sum_composition(p: &[K], q: &[K]) -> K {
        profile!("BatchedInterleavedSumcheck::sum_composition");
        (0..p.len()).fold(K::ZERO, |sum, i| sum + p[i] * q[i])
    }

    pub fn prove(
        &mut self,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        profile!("BatchedInterleavedSumcheck::prove");

        let mut claim = self.claim;
        for _ in 0..self.log_n {
            let round_msg = self.execute().unwrap();

            transcript.write_field_vec(&round_msg);

            let challenge = transcript.sample_field_elm();

            claim = check_round_msg_consistency_quadratic(&round_msg, claim, challenge);

            self.fold(challenge, &encoding_scheme, transcript).unwrap();
        }
        // Gather the codeword 1 round prior to the final round on r(x, z),
        // At this point, all variables x are folded, and only z remains.
        let round_codeword = self
            .fri
            .round_codewords
            .last()
            .expect("codeword not found")
            .clone();
        transcript.write_field_vec(&round_codeword);
        assert_eq!(round_codeword.len(), 2 * (1 << self.fri.inv_log_rate));

        // ! todo: remove this, may require refactor to FRI
        let final_challenge = transcript.sample_field_elm();
        self.fold(final_challenge, &encoding_scheme, transcript)
            .unwrap();

        // prove FRI queries for each mle in the composition
        self.fri
            .prove_queries(self.num_fri_queries, &encoding_scheme, transcript)
            .unwrap();

        Ok(())
    }
}

impl<F, K, MT> BasefoldProver<K> for BatchedInterleavedSumcheckProver<F, K, MT>
where
    F: Field,
    K: ExtensionField<F>,
    MT: MerkleTree,
{
    fn execute(&mut self) -> Result<Vec<K>, Error> {
        Ok(self.mlecheck_prover.execute()?)
    }

    fn fold(
        &mut self,
        challenge: K,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error> {
        self.mlecheck_prover.fold(challenge)?;
        self.fri.fold(challenge, &encoding_scheme, transcript)?;
        Ok(())
    }

    fn finalize(self, transcript: &mut ProverTranscript<K>) -> Result<(Vec<K>, Vec<K>), Error> {
        let zerocheck_final_claim = self.mlecheck_prover.finalize()?;
        let fri_final_oracle = self.fri.finalize(transcript)?;

        Ok((vec![fri_final_oracle], zerocheck_final_claim))
    }
}

pub fn verify_interleaved_sumcheck_fri_batched<F: Field, K: ExtensionField<F>>(
    transcript: &mut VerifierTranscript<K>,
    encoding_scheme: &RandomFoldableCode<K>,
    num_fri_queries: usize,
    target_oracle_skip_arity: usize,
    log_n: usize,
) {
    let claim = transcript.read_field_elm();

    // read initial fri commitments from transcript
    let initial_fri_a_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());

    // read round commits/msgs/challenges from transcript
    let mut challenges = vec![];
    let mut round_msgs = vec![];
    let mut fri_commits = vec![initial_fri_a_commit];

    for _ in 0..log_n {
        round_msgs.push(transcript.read_field_vec());
        challenges.push(transcript.sample_field_elm());
        fri_commits.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
    }

    // read final sumcheck claim and fri oracle from transcript
    let fri_final_oracle = transcript.read_field_vec();

    // ! todo: remove this, may require refactor to FRI
    let final_challenge = transcript.sample_field_elm();
    challenges.push(final_challenge);
    fri_commits.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));

    // verify FRI queries for the r(x, z) commitment
    let fri_oracle_skipping_arities =
        oracle_skip_by_target_increment(log_n + 1, target_oracle_skip_arity).unwrap();
    verify_fri_queries(
        transcript,
        &fri_commits,
        &challenges,
        num_fri_queries,
        log_n + 1,
        &fri_oracle_skipping_arities,
        &encoding_scheme,
    );

    // verify basefold main loop from each round msg and challenge read
    let mut claim = claim;
    for (round_msg, &challenge) in round_msgs.iter().zip(challenges.iter().take(log_n)) {
        let next_claim = check_round_msg_consistency_quadratic(round_msg, claim, challenge);
        claim = next_claim;
    }

    // extract p(alpha) and q(alpha) from the univariate r(alpha, z)
    let (p_extracted, q_extracted) =
        extract_p_q_from_univariate_encoded(&fri_final_oracle, log_n, &encoding_scheme, log_n + 1);

    assert_eq!(p_extracted * q_extracted, claim);
}

/// r(x, z) = p(x) * z + q(x), with Z stored in LSB
fn construct_r_lsb<K: Field>(q: &[K], p: &[K]) -> Vec<K> {
    let n_vars = p.len().ilog2() as usize;
    let mut r = vec![K::ZERO; 1 << (n_vars + 1)];
    for x in 0..(1 << n_vars) {
        let base = x << 1;
        r[base] = p[x]; // z = 0, p(x)
        r[base | 1] = p[x] + q[x]; // z = 1, p(x) + q(x)
    }
    r
}

fn extract_p_q_from_univariate_encoded<K: Field>(
    r_z: &[K],
    fold_round: usize,
    encoding_scheme: &RandomFoldableCode<K>,
    preimage_log_n: usize, // log n of the pre image of the unfolded codeword
) -> (K, K) {
    // The mle that has been encoded should only have 2 elms
    assert_eq!(r_z.len(), 2 * (1 << encoding_scheme.log_rate));

    // evaluate r(alpha, 0) and r(alpha, 1)
    let mut r_0 = r_z.to_vec();
    fold_codeword_high_to_low(
        &mut r_0,
        K::ZERO,
        &encoding_scheme,
        fold_round,
        preimage_log_n,
    );

    let mut r_1 = r_z.to_vec();
    fold_codeword_high_to_low(
        &mut r_1,
        K::ONE,
        &encoding_scheme,
        fold_round,
        preimage_log_n,
    );

    let p_at = r_0[0];
    let q_at = r_1[0] - r_0[0];

    (p_at, q_at)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            test_utils::random_mle,
            utils::{fold_mle_high_to_low, fold_mle_low_to_high},
        },
        field::{fermat::Fp257, field::Field, trinomial_tower::TrinomialTower16},
        iopp::merkle_tree::MerkleTreeKeccak,
    };
    use rand::{SeedableRng, rngs::StdRng};

    type F = Fp257;
    type K = TrinomialTower16<F>;
    type MT = MerkleTreeKeccak;

    const N_VARS: usize = 12;
    const INV_LOG_RATE: usize = 1;
    const NUM_FRI_QUERIES: usize = 10;

    #[test]
    fn test_batched_interleaved_sumcheck_fri_valid_claim() {
        let mut rng = StdRng::seed_from_u64(0);

        let q = random_mle::<K>(&mut rng, N_VARS);
        let p = random_mle::<K>(&mut rng, N_VARS);

        let target_oracle_skip_arity = 1;

        let claim = BatchedInterleavedSumcheckProver::<F, K, MT>::sum_composition(&p, &q);

        let mut prover_transcript = ProverTranscript::<K>::new();

        // encoding scheme for the r(x, z) commitment, which is +1 variable more than p and q
        let encoding_scheme = RandomFoldableCode::new(N_VARS + 1, INV_LOG_RATE, &mut rng);

        let mut prover: BatchedInterleavedSumcheckProver<F, K, MT> =
            BatchedInterleavedSumcheckProver::new(
                q,
                p,
                claim,
                FoldDirection::HighToLow,
                NUM_FRI_QUERIES,
                target_oracle_skip_arity,
                INV_LOG_RATE,
                &encoding_scheme,
                &mut prover_transcript,
            );

        prover
            .prove(&encoding_scheme, &mut prover_transcript)
            .unwrap();

        let mut verifier_transcript = prover_transcript.to_verifier();

        verify_interleaved_sumcheck_fri_batched::<F, K>(
            &mut verifier_transcript,
            &encoding_scheme,
            NUM_FRI_QUERIES,
            target_oracle_skip_arity,
            N_VARS,
        );
    }

    #[test]
    #[should_panic]
    fn test_batched_interleaved_sumcheck_fri_invalid_claim() {
        let mut rng = StdRng::seed_from_u64(0);

        let q = random_mle::<K>(&mut rng, N_VARS);
        let p = random_mle::<K>(&mut rng, N_VARS);

        let target_oracle_skip_arity = 1;

        let claim = BatchedInterleavedSumcheckProver::<F, K, MT>::sum_composition(&p, &q) + K::ONE;

        let mut prover_transcript = ProverTranscript::<K>::new();

        // encoding scheme for the r(x, z) commitment, which is +1 variable more than p and q
        let encoding_scheme = RandomFoldableCode::new(N_VARS + 1, INV_LOG_RATE, &mut rng);

        let mut prover: BatchedInterleavedSumcheckProver<F, K, MT> =
            BatchedInterleavedSumcheckProver::new(
                q,
                p,
                claim,
                FoldDirection::HighToLow,
                NUM_FRI_QUERIES,
                target_oracle_skip_arity,
                INV_LOG_RATE,
                &encoding_scheme,
                &mut prover_transcript,
            );

        prover
            .prove(&encoding_scheme, &mut prover_transcript)
            .unwrap();

        let mut verifier_transcript = prover_transcript.to_verifier();

        verify_interleaved_sumcheck_fri_batched::<F, K>(
            &mut verifier_transcript,
            &encoding_scheme,
            NUM_FRI_QUERIES,
            target_oracle_skip_arity,
            N_VARS,
        );
    }

    /// r(x, z) = p(x) * z + q(x), with Z stored in MSB
    fn construct_r_msb<K: Field>(q: &[K], p: &[K]) -> Vec<K> {
        let n_vars = p.len().ilog2() as usize;
        let mut r = vec![K::ZERO; 1 << (n_vars + 1)];
        for x in 0..(1 << n_vars) {
            for z in 0..=1 {
                let idx = x | (z << n_vars); // Z is MSB
                r[idx] = if z == 0 { p[x] } else { p[x] + q[x] };
            }
        }
        r
    }

    #[test]
    fn test_r_construction_msb() {
        let mut rng = StdRng::seed_from_u64(0);

        // p(x), q(x), and  r(x,z) with Z as MSB
        let p = random_mle::<K>(&mut rng, N_VARS);
        let q = random_mle::<K>(&mut rng, N_VARS);
        let r = construct_r_msb(&q, &p);

        // verify the relationship between p, q, and r
        let n = 1 << N_VARS;
        for i in 0..r.len() {
            let z = (i >> N_VARS) & 1; // extract Z (MSB)
            let x = i & (n - 1); // extract X (lower N_VARS bits)
            match z {
                0 => assert_eq!(r[i], p[x]),
                1 => assert_eq!(r[i], p[x] + q[x]),
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn test_r_construction_lsb() {
        let mut rng = StdRng::seed_from_u64(0);

        // p(x), q(x), and  r(x,z) with Z as LSB
        let p = random_mle::<K>(&mut rng, N_VARS);
        let q = random_mle::<K>(&mut rng, N_VARS);
        let r = construct_r_lsb(&q, &p);

        // verify the relationship between p, q, and r
        for i in 0..r.len() {
            let z = i & 1; // Z is LSB
            let x = i >> 1; // X in the high bits
            match z {
                0 => assert_eq!(r[i], p[x]),
                1 => assert_eq!(r[i], p[x] + q[x]),
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn test_encoded_extraction_lsb() {
        let mut rng = StdRng::seed_from_u64(0);

        // p(x), q(x), and  r(x,z) with Z as LSB
        let p = random_mle::<K>(&mut rng, N_VARS);
        let q = random_mle::<K>(&mut rng, N_VARS);
        let r = construct_r_lsb(&q, &p);

        // challenges for the x vars
        let challenges: Vec<K> = (0..N_VARS).map(|_| K::random(&mut rng)).collect();

        // Fold p and q separately
        let mut p_folded = p.clone();
        let mut q_folded = q.clone();
        for &c in &challenges {
            fold_mle_high_to_low(&mut p_folded, c);
            fold_mle_high_to_low(&mut q_folded, c);
        }
        assert_eq!(p_folded.len(), 1);
        assert_eq!(q_folded.len(), 1);

        let encoding_scheme: RandomFoldableCode<K> =
            RandomFoldableCode::new(N_VARS + 1, INV_LOG_RATE, &mut rng);

        // Fold r through the N_VARS challenges high to low up to Z
        let mut r_codeword = encoding_scheme.encode(&r);
        for (i, &c) in challenges.iter().enumerate() {
            fold_codeword_high_to_low(&mut r_codeword, c, &encoding_scheme, i, N_VARS + 1);
        }
        assert_eq!(r_codeword.len(), 2 * (1 << INV_LOG_RATE));

        // Ensure p(chal) and q(chal) can be extracted from the univariate r(Z)
        let (p_extracted, q_extracted) = extract_p_q_from_univariate_encoded(
            &r_codeword,
            challenges.len(),
            &encoding_scheme,
            N_VARS + 1,
        );
        assert_eq!(p_extracted, p_folded[0]);
        assert_eq!(q_extracted, q_folded[0]);
    }

    /// interpolate p(challenge) and q(challenge) from the univariate r(challenge, z)
    ///
    /// r(x, z) = p(x) * z + q(x)
    /// r(alpha, z) = p(alpha) * z + q(alpha)
    /// r(alpha, 0) = p(alpha)
    /// r(alpha, 1) = p(alpha) + q(alpha)
    /// p(alpha) = r(alpha, 0)
    /// q(alpha) = r(alpha, 1) - r(alpha, 0)
    fn extract_p_q_from_univariate_mle<K: Field>(r_z: &[K]) -> (K, K) {
        assert_eq!(r_z.len(), 2, "r_z must have exactly 2 elements");
        let p_at = r_z[0];
        let q_at = r_z[1] - r_z[0];
        (p_at, q_at)
    }

    #[test]
    fn test_eval_extraction_lsb() {
        let mut rng = StdRng::seed_from_u64(0);

        // p(x), q(x), and  r(x,z) with Z as LSB
        let p = random_mle::<K>(&mut rng, N_VARS);
        let q = random_mle::<K>(&mut rng, N_VARS);
        let r = construct_r_lsb(&q, &p);

        // Challenges for the X variables (we'll do N_VARS folds, leaving Z last)
        let challenges: Vec<K> = (0..N_VARS).map(|_| K::random(&mut rng)).collect();

        // Fold p and q separately (high→low over their N_VARS bits)
        let mut p_folded = p.clone();
        let mut q_folded = q.clone();
        for &c in &challenges {
            fold_mle_high_to_low(&mut p_folded, c);
            fold_mle_high_to_low(&mut q_folded, c);
        }
        assert_eq!(p_folded.len(), 1);
        assert_eq!(q_folded.len(), 1);

        // Fold r through the SAME X challenges (high→low). Z (LSB) remains.
        let mut r_folded = r.clone();
        for &c in &challenges {
            fold_mle_high_to_low(&mut r_folded, c);
        }
        assert_eq!(r_folded.len(), 2);

        // Ensure p(chal) and q(chal) can be extracted from the univariate r(Z)
        let (p_extracted, q_extracted) = extract_p_q_from_univariate_mle(&r_folded);
        assert_eq!(p_extracted, p_folded[0]);
        assert_eq!(q_extracted, q_folded[0]);
    }

    #[test]
    fn test_eval_extraction_msb() {
        let mut rng = StdRng::seed_from_u64(0);

        // p(x), q(x), and  r(x,z) with Z as MSB
        let p = random_mle::<K>(&mut rng, N_VARS);
        let q = random_mle::<K>(&mut rng, N_VARS);
        let r = construct_r_msb(&q, &p);

        // challenges for just the x variables of the p and q mles
        let challenges: Vec<K> = (0..N_VARS).map(|_| K::random(&mut rng)).collect();

        // fold p and q into an evaluation
        let mut p_folded = p.clone();
        let mut q_folded = q.clone();
        for &c in &challenges {
            fold_mle_low_to_high(&mut p_folded, c);
            fold_mle_low_to_high(&mut q_folded, c);
        }
        assert_eq!(p_folded.len(), 1);
        assert_eq!(q_folded.len(), 1);

        // Fold r into a univariate, Z being the remaining free variable
        let mut r_folded = r.clone();
        for &c in &challenges {
            fold_mle_low_to_high(&mut r_folded, c);
        }
        assert_eq!(r_folded.len(), 2);

        // Ensure p(chal) and q(chal) can be extracted from the univariate r(Z)
        let (p_extracted, q_extracted) = extract_p_q_from_univariate_mle(&r_folded);
        assert_eq!(p_extracted, p_folded[0]);
        assert_eq!(q_extracted, q_folded[0]);
    }
}
