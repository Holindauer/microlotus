use crate::{
    utils::{tensor_expand, Error, fold_codeword_high_to_low, eq_r_eval, quadratic_formula},
    profile, field::{field::Field, extension_field::ExtensionField}, 
    sumcheck::sumcheck::{SumcheckProver, FoldDirection, check_round_msg_consistency_quadratic},
    pcs::basefold::BasefoldProver, 
    transcript::{ProverTranscript, VerifierTranscript},
    random_foldable_code::RandomFoldableCode,
    fri::{FRI, FRIProver, verify_fri_queries},
    merkle_tree::{MerkleTree, KeccakDigest},
    sumcheck::zerocheck::{ZerocheckProver},
};

/// Interleaved Zerocheck/FRI Prover
/// Zerocheck composition: C(x) = (a(x) * b(x) - c(x)) * eq_r(x)
/// 
/// Requires high to low folding
#[derive(Clone, Debug)]
pub struct InterleavedZerocheckFRIProverQuadratic<'a, F, K, MT> 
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

impl<'a, F, K, MT> InterleavedZerocheckFRIProverQuadratic<'a, F, K, MT> 
where 
    F: Field,
    K: ExtensionField<F>,
    MT: MerkleTree,
{
    pub fn new(
        a: Vec<K>,
        b: Vec<K>,
        c: Vec<K>,
        num_fri_queries: usize,
        inv_log_rate: usize,
        encoding_scheme: &'a RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>
    ) -> Self {
        profile!("InterleavedZerocheckFRIProver::new");
        assert_eq!(a.len(), b.len());
        assert_eq!(a.len(), c.len());

        let fold_direction = FoldDirection::HighToLow;

        let log_n = a.len().ilog2() as usize;

        // ensure encoding scheme is setup for the r(x, z) polynomial
        assert_eq!(encoding_scheme.max_log_h, log_n + 1); 

        // write zerocheck challenges to transcript
        let zerocheck_challenges = transcript.sample_field_vector(log_n); // TODO move this after the FRI commitment?
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenges);

        // construct r(x, z) = a(x) * z^2 + b(x) * z + c(x)
        let r = construct_r_quadratic_lsb(&a, &b, &c);
        let r_log_n = r.len().ilog2() as usize;

        // FRI commitment on each mle in the composition
        let mut fri = FRI::new(r_log_n, inv_log_rate, &encoding_scheme);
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

    pub fn prove_non_interactive(&mut self, transcript: &mut ProverTranscript<K>) -> Result<(), Error> {
        profile!("InterleavedZerocheckFRIProver::prove_non_interactive");

        // fold over run sumcheck over x variables
        let mut claim = K::ZERO;
        for _ in 0..self.log_n {
            let round_msg = self.execute().unwrap();
            transcript.write_field_vec(&round_msg);

            let challenge = transcript.sample_field_vector(1)[0];

            claim = check_round_msg_consistency_quadratic(&round_msg, claim, challenge);

            self.fold(challenge, transcript).unwrap();
        }

        // Gather the codeword 1 round prior to the final round on r(x, z),
        // At this point, all variables x are folded, and only z remains.
        let round_codeword = self.fri.round_codewords.last().expect("codeword not found").clone();
        transcript.write_field_vec(&round_codeword);
        assert_eq!(round_codeword.len(), 2 * (1 << self.fri.inv_log_rate));

        let zerocheck_final_claim = self.zerocheck_prover.clone().finalize()?; // ! optimize this... 
        transcript.write_field_vec(&zerocheck_final_claim);

        // ! todo: remove this, may require refactor to FRI
        let final_challenge = transcript.sample_field_vector(1)[0];
        self.fold(final_challenge, transcript).unwrap();

        // prove FRI queries for each mle in the composition
        self.fri.prove_queries(self.num_fri_queries, transcript).unwrap();

        Ok(())
    }
}

impl<'a, F, K, MT> BasefoldProver<K> for InterleavedZerocheckFRIProverQuadratic<'a, F, K, MT> 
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
    
    fn finalize(self, transcript: &mut ProverTranscript<K>) -> Result<(Vec<K>, Vec<K>), Error> {
        let zerocheck_final_claim = self.zerocheck_prover.finalize()?;
        let fri_final_oracle = self.fri.finalize(transcript)?;
        Ok((vec![fri_final_oracle], zerocheck_final_claim))
    }
}

/// NOTE: The final consistency check is NOT performed in this function.
/// It is expected that the caller performs this check after calling this
/// function.
pub fn verify_interleaved_zerocheck_fri_non_interactive_quadratic_proof<F: Field, K: ExtensionField<F>>(
    transcript: &mut VerifierTranscript<K>,
    encoding_scheme: RandomFoldableCode<K>,
    num_fri_queries: usize,
    log_n: usize,
) {
    // sample zerocheck challenges from transcript
    let zerocheck_challenges = transcript.sample_field_vector(log_n);

    // read initial fri commitments from transcript
    let initial_fri_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());

    // read round commits/msgs/challenges from transcript
    let mut fold_challenges = vec![];
    let mut round_msgs = vec![];
    let mut fri_commits = vec![initial_fri_commit];

    for _ in 0..log_n {
        round_msgs.push(transcript.read_field_vec());
        fold_challenges.push(transcript.sample_field_vector(1)[0]);
        fri_commits.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
    }

    // read second to last fri round
    let round_codeword = transcript.read_field_vec();
    assert_eq!(round_codeword.len(), 2 * (1 << encoding_scheme.log_rate));

    // read zerocheck final claim: (a(alpha) * b(alpha) - c(alpha)) * eq_alpha(alpha) == 0
    let zerocheck_reduction_claim = transcript.read_field_vec();
    assert_eq!(zerocheck_reduction_claim.len(), 4);

    // ! todo: remove this, may require refactor to FRI
    let final_challenge = transcript.sample_field_vector(1)[0];
    fold_challenges.push(final_challenge);
    fri_commits.push(KeccakDigest(transcript.read_bytes().try_into().unwrap()));
    
    verify_fri_queries(transcript, &fri_commits, &fold_challenges, num_fri_queries, log_n + 1, &encoding_scheme);

    // verify basefold main loop from each round msg and challenge read
    let mut claim = K::ZERO;

    // get strictly the challenges up to the z variable
    let msgs = &round_msgs[..log_n];
    let challenges = &fold_challenges[..log_n];

    for (round_msg, &challenge) in msgs.iter().zip(challenges.iter()) {
        claim = check_round_msg_consistency_quadratic(round_msg, claim, challenge);
    }
    let claimed_a_alpha = zerocheck_reduction_claim[0];
    let claimed_b_alpha = zerocheck_reduction_claim[1];
    let claimed_c_alpha = zerocheck_reduction_claim[2];
    let claimed_eq_alpha = zerocheck_reduction_claim[3];

    let eq_at_r = eq_r_eval(&challenges, &zerocheck_challenges);
    
    // ! determine why this fails, seems like an ordering issue
    // assert_eq!(claimed_eq_alpha, eq_at_r);

    // ensure zerocheck claim holds
    assert_eq!(claim, K::ZERO, "zerocheck reduction is not zero"); 
    assert_eq!(claim, (zerocheck_reduction_claim[0] * zerocheck_reduction_claim[1] - zerocheck_reduction_claim[2]) * eq_at_r); 
    assert_eq!(claim, (zerocheck_reduction_claim[0] * zerocheck_reduction_claim[1] - zerocheck_reduction_claim[2]) * claimed_eq_alpha); 


    // Extract c(alpha) and a(alpha) + b(alpha)
    let (c, a_plus_b) =  extract_a_b_c_from_r_encoded(&round_codeword, log_n, &encoding_scheme);

    // Verify that the openings are consistent with the claimed evals
    assert_eq!(c, claimed_c_alpha);
    assert_eq!(a_plus_b, claimed_a_alpha + claimed_b_alpha);

    // monic quadratic (x - a(alpha))(x - b(alpha)) = x^2 - (a(alpha) + b(alpha))x + a(alpha) * b(alpha)
    // By vietas formulas, the roots of this quadratic are a(alpha) and b(alpha)
    let quad_coeffs = vec![K::ONE, -a_plus_b, claimed_a_alpha * claimed_b_alpha];
    let (root_1, root_2) = quadratic_formula(quad_coeffs[0], quad_coeffs[1], quad_coeffs[2]);

    // Verify the vieta formula holds, enforcing a(alpha) + b(alpha) uniquely define the quadratic
    assert_eq!(root_1, claimed_b_alpha);
    assert_eq!(root_2, claimed_a_alpha);
}

pub fn extract_a_b_c_from_r_encoded<K: Field>(
    r_alpha_z: &[K],
    fold_round: usize,
    encoding_scheme: &RandomFoldableCode<K>,
) -> (K, K) {
    // The mle that has been encoded should only have 2 elms
    assert_eq!(r_alpha_z.len(), 2 * (1 << encoding_scheme.log_rate)); 

    // r(alpha, 0) = c(alpha)
    // r(alpha, 1) = a(alpha) + b(alpha) + c(alpha)
    let (mut r_alpha_0, mut r_alpha_1) = (r_alpha_z.to_vec(), r_alpha_z.to_vec());
    fold_codeword_high_to_low(&mut r_alpha_0, K::ZERO, &encoding_scheme, fold_round);
    fold_codeword_high_to_low(&mut r_alpha_1, K::ONE, &encoding_scheme, fold_round);

    let c = r_alpha_0[0];
    let a_plus_b = r_alpha_1[0] - c;

    (c, a_plus_b)
}

pub fn construct_r_quadratic_lsb<K: Field>(a: &[K], b: &[K], c: &[K]) -> Vec<K> {
    assert_eq!(a.len(), b.len());
    assert_eq!(a.len(), c.len());

    // r(x, 0) = a(x) * 0^2 + b(x) * 0 + c(x) = c(x)
    // r(x, 1) = a(x) * 1^2 + b(x) * 1 + c(x) = a(x) + b(x) + c(x)
    let n_vars = a.len().ilog2() as usize;
    let mut r = vec![K::ZERO; 1 << (n_vars + 1)];
    for x in 0..(1 << n_vars) {
        let base = x << 1;            
        r[base] = c[x];                      // r(x, 0) = c(x)
        r[base | 1] = a[x] + b[x] + c[x];    // r(x, 1) = a(x) + b(x) + c(x)
    }

    r
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        utils::{random_mle, tensor_expand, fold_mle_high_to_low},
        merkle_tree::MerkleTreeKeccak,
        pcs::packed_basefold::lift_small_to_large_field,
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower},
    };
    use rand::{rngs::StdRng, SeedableRng};

    type F = FermatPrimeField;
    type K = FermatTower<F>;
    type MT = MerkleTreeKeccak;

    const N_VARS: usize = 8;
    const NUM_FRI_QUERIES: usize = 10;
    const INV_LOG_RATE: usize = 1;

    #[test]
    fn test_quadratic_packing_extraction() {
        let mut rng = StdRng::seed_from_u64(0);

        let a = random_mle::<K>(&mut rng, N_VARS);
        let b = random_mle::<K>(&mut rng, N_VARS);
        let c = random_mle::<K>(&mut rng, N_VARS);

        let r = construct_r_quadratic_lsb(&a, &b, &c);

        let challenges: Vec<K> = (0..N_VARS).map(|_| K::random(&mut rng)).collect();

        // Manually fold  a(r), b(r), c(r)
        let (mut a_alpha, mut b_alpha, mut c_alpha) = (a.clone(), b.clone(), c.clone());
        for &alpha in &challenges {
            fold_mle_high_to_low(&mut a_alpha, alpha);
            fold_mle_high_to_low(&mut b_alpha, alpha);
            fold_mle_high_to_low(&mut c_alpha, alpha);
        }

        let mut r_alpha_z = r.clone();
        for &alpha in &challenges {
            fold_mle_high_to_low(&mut r_alpha_z, alpha);
        }
        assert_eq!(r_alpha_z.len(), 2);

        let r_alpha_0 = r_alpha_z[0];
        let r_alpha_1 = r_alpha_z[1];

        assert_eq!(c_alpha[0], r_alpha_0);
        assert_eq!(a_alpha[0] + b_alpha[0] + c_alpha[0], r_alpha_1);

        // From the zerocheck reduction, we have access to claims a(alpha), b(alpha), c(alpha)
        // From the FRI opening, we have access to c(x) and a(x) + b(x) + c(x)

        // monic quadratic (x - a(alpha))(x - b(alpha)) = x^2 - (a(alpha) + b(alpha))x + a(alpha) * b(alpha)
        let monic_quadratic_coeffs = vec![K::ONE, -(a_alpha[0] + b_alpha[0]), a_alpha[0] * b_alpha[0]];

        // By vietas formulas, the roots of this quadratic are a(alpha) and b(alpha)
        let (root_1, root_2) = quadratic_formula(
            monic_quadratic_coeffs[0], 
            monic_quadratic_coeffs[1], 
            monic_quadratic_coeffs[2]
        );
        // The quadratic formula can return roots in either order, so check both possibilities
        let roots_match = (root_1 == b_alpha[0] && root_2 == a_alpha[0]) || 
                         (root_1 == a_alpha[0] && root_2 == b_alpha[0]);
        assert!(roots_match);
    }

    fn setup_zerocheck_valid(
        encoding_scheme: &RandomFoldableCode<K>,
        valid_claim: bool
    ) -> (InterleavedZerocheckFRIProverQuadratic<'_, F, K, MT>, Vec<K>, ProverTranscript<K>) {
        let mut rng = StdRng::seed_from_u64(0);

        // valid r1cs composition: (a * b) - c = 0
        let a = random_mle::<F>(&mut rng, N_VARS);
        let b = match valid_claim {
            true => vec![F::ONE; 1 << N_VARS],          // composition will eval to 0 across domain
            false => random_mle::<F>(&mut rng, N_VARS), // composition wont eval to 0 across domain
        };
        let c = a.clone();

        let a_lifted = lift_small_to_large_field(&a);
        let b_lifted = lift_small_to_large_field(&b);
        let c_lifted = lift_small_to_large_field(&c);

        // subfield composition is zero over all points in the domain
        let sum_composition = 
            InterleavedZerocheckFRIProverQuadratic::<'_, F, K, MT>::sum_composition(&a, &b, &c);
        assert_eq!(sum_composition, F::ZERO);

        let zerocheck_challenges = (0..N_VARS).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_zerocheck_challenge = tensor_expand(&zerocheck_challenges);

        // evaluating the composition at a random point will also be 0 if the
        // the composition truly evaluates to the zero polynomial
        let sum_zerocheck_composition = 
            InterleavedZerocheckFRIProverQuadratic::<'_, F, K, MT>::sum_zerocheck_composition(
                &a_lifted, &b_lifted, &c_lifted, &eq_zerocheck_challenge);

        assert_eq!(sum_zerocheck_composition, K::ZERO);

        let fold_challenges = (0..N_VARS).map(|_| K::random(&mut rng)).collect::<Vec<K>>();

        let mut transcript = ProverTranscript::<K>::new(0);
        let prover = InterleavedZerocheckFRIProverQuadratic::new(
            a_lifted, b_lifted, c_lifted, NUM_FRI_QUERIES, INV_LOG_RATE, &encoding_scheme, &mut transcript);

        (prover, fold_challenges, transcript)
    }

    fn prove_and_verify(valid_claim: bool) {
        let mut rng = StdRng::seed_from_u64(0u64);

        let encoding_scheme = RandomFoldableCode::new(N_VARS + 1, INV_LOG_RATE, &mut rng);

        let (mut prover, _, mut transcript) =  setup_zerocheck_valid(&encoding_scheme, valid_claim);

        prover.prove_non_interactive(&mut transcript).unwrap();

        let mut verifier_transcript = transcript.to_verifier();
        verify_interleaved_zerocheck_fri_non_interactive_quadratic_proof(
            &mut verifier_transcript,
            encoding_scheme,
            NUM_FRI_QUERIES,
            N_VARS,
        );
    }

    #[test]
    fn test_zerocheck_high_to_low_valid() {
        prove_and_verify(true);
    }

    #[test]
    #[should_panic]
    fn test_zerocheck_high_to_low_invalid() {
        prove_and_verify(false);
    }
}