#[allow(unused_imports)]
#[cfg(feature = "parallel")]
use rayon::prelude::*;

use crate::{
    field::{Field, extension_field::ExtensionField},
    sumcheck::sumcheck::check_round_msg_consistency_quartic,
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::{Error, tensor_expand, fold_mle_low_to_high, inner_product, lerp, eq_r_eval}, parallel},
    iopp::{merkle_tree::{MerkleTree, KeccakDigest}, random_foldable_code::RandomFoldableCode},
    snark::{shout_batched::SHOUTReadCheckBatched, preprocessor::PreprocessedCircuit},
    pcs::pcs::{PCSProver, BatchedPCSProver},
    profile,
};

/// batching strategy for pcs proofs
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PCSBatchingStrategy { 
    BatchedOpen, // same poly batch opened at multiple points w/ batched basefold/fri
    MultiOpen    // multiple polys opened at multiple points w/ hyperplonk multi-open
}

/// Parameters for a SpeedySpartan SNARK proof
#[derive(Clone)]
pub struct SpeedySpartanParams<F: Field>{
    pub inv_log_rate: usize,                          // inverse log rate for random foldable code
    pub num_fri_queries: usize,                       // n FRI queries for the FRI query phase
    pub target_oracle_skip_arity: usize,              // target oracle skip arity for openings by round in FRI
    pub pcs_batching_strategy: PCSBatchingStrategy,   // prove openigns by multi-open or multiple batch openings
    pub encoding_scheme: RandomFoldableCode<F>,       // encoding scheme
    pub d: usize,                                     // shout d parameter
}

/// This trait outlines the core logic for proving and verifying a SpeedySpartan SNARK proof.
/// Instantiations based on a particular PCS have their opening logic implemented at the 
/// instance level.
/// 
/// Prior to witness commitment and proof generation, a trusted party (the preprocessor) will
/// commit to a circuit. The arithmetization scheme in this implementation is a variation of 
/// plonkish that enables addition and multiplication gates. The term with (1 - q_m(x)) is the
/// addition gate, expressing that at index x, the value of A(x) + B(x) = C(x). The term with
/// q_m(x) is the multiplication gate, expressing that at index x, that A(x) * B(x) = C(x). 
/// The equation below represents the circuit as polynomials, however the preprocessor will 
/// output them as matrices A, B, C with each row representing the one hot encoding of indices 
/// read from the witness at a given gate x. q_m is a wirining polynomial that selects for the 
/// gate type at x.
/// 
/// f(x) = (1 - q_m(x)) * (A(x) + B(x) - C(x)) + q_m(x) * (A(x) * B(x) - C(x))
/// 
/// The matrix M \in {A, B, C} can be viewed as the multilinear extension ~M(x, y) where x is 
/// the row index, y is the column index. The polynomial f will evaluate to 0 at all x iff the 
/// witness is valid for the given circuit. The multilinear extension ~z_M(x) shown below selects 
/// out the row of matrix M corresponding to the index x.
/// 
/// ~z_M(x) = \sum_{y \in \{0,1\}^s'}  M(x, y) * z(y)
/// 
/// The MLEs ~M(x, y) will also be reffered to as the address polynomials addr_M(x) to refer
/// to the evaluation of M at the point x. 
/// 
/// The protocol begins with the preprocessor committing to A, B, C and q_m. These commitments
/// bind a proof to a particular circuit. This is what is meant by committing to the circuit. 
/// The prover then commits to z = (w, x), which is both the witness w and public io inputs x.
/// 
/// Proof generation begins when with a zerocheck on g(x) for all x in the domain. Note that 
/// tau is a challenge sampled by the verifier for the zerocheck. This zerocheck ensures that 
/// across all gates, the purported witness + io inputs satisfy the constraints imposed by the 
/// circuit wiring from matrices A, B, C and selector q_m.
/// 
/// g(x) = ~eq(tau, x) * f(x)
/// 
/// 0 = \sum_{x \in \{0,1\}^s} g(x)
/// 
/// This zerocheck will reduce to an evaluation claim c, where r are the sumcheck folding 
/// challenges sampled over the zerocheck.
/// 
/// c = ~eq(tau, r) * f(r)
/// 
/// The prover will send the evaluation claims v_A, v_B, v_C to the verifier. Note that these
/// evaluations addr_M(r) were computed during the zerocheck folding.
/// 
/// v_A = ~z_A(r), 
/// v_B = ~z_B(r), 
/// v_C = ~z_C(r), 
/// 
/// The verifier checks that these evaluations are consistent with the circuit wiring by
/// 
/// c = ~eq(tau, r) * ((1 - q_m(r)) * (v_A + v_B - v_C) + q_m(r) * (v_A * v_B - v_C))
/// 
/// At this point, the prover has shown that the witness + io satisfy the the circuit wiring
/// at every gate, but he has not shown that the witness + io are being properly read using 
/// the correct read access pattern specified by the matrix M at each gate. To show this, 
/// the prover and verifier engage in the SHOUT read checking sumcheck argument. 
/// 
/// NOTE: if shout parameter d > 1, we keep track of d different address polynomials for each 
/// matrix M. For the full details of the protocol, refer to section 9.1 of twist and shout:
/// https://eprint.iacr.org/2025/105.pdf and the shout read check implementation in shout.rs.
#[allow(non_snake_case)]
pub trait SpeedySpartanProver<F, K, MT, PCS, BatchedPCS> 
where 
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<K, MT>,
    BatchedPCS: BatchedPCSProver<K, MT>,
{
    /// Commit the witness to the transcript, instantiating the SNARK prover.
    fn commit(
        witness: Vec<K>,
        transcript: &mut ProverTranscript<K>, 
        params: &SpeedySpartanParams<K>
    ) -> Self; 

    /// Prove a single opening eval_claim for mle at eval_point w/ pcs_prover
    fn prove_opening(
        eval_claim: K, 
        mle: Vec<K>, 
        eval_point: &Vec<K>, 
        pcs_prover: PCS, 
        transcript: &mut ProverTranscript<K>
    ) -> Result<(), Error>;

    /// Verify a proof written to the transcript for a single opening at eval_point for the 
    /// commitment for a log_n size mle. Returns the verified eval claim (on the transcript)
    /// if successful, otherwise returns an error.
    fn verify_opening(
        eval_point: &Vec<K>,
        log_n: usize,
        transcript: &mut VerifierTranscript<K>,
        commitment: KeccakDigest,
        params: &SpeedySpartanParams<K>,
    ) -> Result<K, Error>;

    /// Prove a batch of openings for multiple mles at a single eval_point using the 
    /// batched_pcs_prover. Returns an error if the proof fails.
    fn prove_batched_opening( 
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>, 
        eval_point: &Vec<K>,
        batched_pcs_prover: BatchedPCS,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error>;

    /// Verify a batch of openings for multiple mles at a single eval_point using the batched_pcs_prover. 
    /// Returns the verified eval claims (on the transcript) if successful, otherwise returns an error.
    /// Additional parameters correspond to the batched fri commitment procedure in iopp/batched_fri.rs
    fn verify_batched_opening(
        eval_point: &Vec<K>,
        log_n: usize,
        num_polynomials: usize,
        transcript: &mut VerifierTranscript<K>,
        unaggregated_poly_commitments: &Vec<KeccakDigest>,
        aggregate_commitment: KeccakDigest,
        lambda_powers: Vec<K>,
        params: &SpeedySpartanParams<K>,
    ) -> Result<Vec<K>, Error>;

    /// Prove a batch of openings for multiple mles at multiple eval_points using the batched_pcs_prover. 
    fn prove_multi_opening( 
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>, 
        eval_points: Vec<Vec<K>>,
        batched_pcs_prover: BatchedPCS,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error>;

    /// Verify a batch of openings for multiple mles at multiple eval_points using the batched_pcs_prover. 
    /// Returns the verified eval claims (on the transcript) if successful, otherwise returns an error.
    /// Additional parameters correspond to the batched fri commitment procedure in iopp/batched_fri.rs
    /// The multi-open uses the multi-open technique in section 3.8 of https://eprint.iacr.org/2022/1355.pdf
    /// The batched fri parameters are used as a subroutine of the multi-open protocol.
    fn verify_multi_opening(
        eval_points: &Vec<Vec<K>>,
        log_n: usize,
        num_polynomials: usize,
        transcript: &mut VerifierTranscript<K>,
        unaggregated_poly_commitments: Vec<KeccakDigest>,
        aggregate_commitment: KeccakDigest,
        lambda_powers: Vec<K>,
        params: &SpeedySpartanParams<K>,
    ) -> Result<Vec<K>, Error>;

    /// Compute the univariate round message for the f(x) * eq(tau, x) in the zerocheck
    fn zerocheck_round_message(z_A: &[K], z_B: &[K], z_C: &[K], q_m: &[K], eq_tau: &[K]) -> Vec<K> {
        profile!("SpeedySpartanProver::zerocheck_round_message");

        let n_half = z_A.len() >> 1;
    
        let t0 = K::ZERO;
        let t1 = K::ONE;
        let t2 = t1 + t1;
        let t3 = t2 + t1;
        let t4 = t3 + t1;
    
        #[cfg(feature = "parallel")] {
            let (g0, g1, g2, g3, g4) = (0..n_half)
                .into_par_iter()
                .fold(
                    || (K::ZERO, K::ZERO, K::ZERO, K::ZERO, K::ZERO),
                    |(mut g0, mut g1, mut g2, mut g3, mut g4), i| {
                        profile!("SpeedySpartanProver::zerocheck_round_message_parallel");

                        let (lo, hi) = (2*i, 2*i+1); 
                
                        let (a_lo, a_hi) = (z_A[lo], z_A[hi]);
                        let (b_lo, b_hi) = (z_B[lo], z_B[hi]);
                        let (c_lo, c_hi) = (z_C[lo], z_C[hi]);
                        let (m_lo, m_hi) = (q_m[lo], q_m[hi]);
                        let (e_lo, e_hi) = (eq_tau[lo], eq_tau[hi]);
                
                        for (t, acc) in [(t0,&mut g0),(t1,&mut g1),(t2,&mut g2),(t3,&mut g3),(t4,&mut g4)] {
                            // interpolate each mle at the challenge value
                            let a = lerp(a_lo, a_hi, t);
                            let b = lerp(b_lo, b_hi, t);
                            let c = lerp(c_lo, c_hi, t);
                            let m = lerp(m_lo, m_hi, t);
                            let e = lerp(e_lo, e_hi, t);

                            // the add gate is degree <= 2
                            let s_add = (K::ONE - m) * (a + b - c);

                            // the mul gate is degree <= 3
                            let s_mul = m * (a * b - c); 

                            // combine the add and mul gates
                            *acc += e * (s_add + s_mul);
                        }
                        (g0, g1, g2, g3, g4)
                    }
                )
                .reduce(
                    || (K::ZERO, K::ZERO, K::ZERO, K::ZERO, K::ZERO),
                    |(g0_a, g1_a, g2_a, g3_a, g4_a), (g0_b, g1_b, g2_b, g3_b, g4_b)| {
                        (
                            g0_a + g0_b,  
                            g1_a + g1_b, g2_a + g2_b, 
                            g3_a + g3_b, 
                            g4_a + g4_b
                        )
                    }
                );
            vec![g0, g1, g2, g3, g4]
        }
        #[cfg(not(feature = "parallel"))] {
            let (mut g0, mut g1, mut g2, mut g3, mut g4) = (K::ZERO, K::ZERO, K::ZERO, K::ZERO, K::ZERO);
        
            for i in 0..n_half {
                let (lo, hi) = (2*i, 2*i+1); 
        
                let (a_lo, a_hi) = (z_A[lo], z_A[hi]);
                let (b_lo, b_hi) = (z_B[lo], z_B[hi]);
                let (c_lo, c_hi) = (z_C[lo], z_C[hi]);
                let (m_lo, m_hi) = (q_m[lo], q_m[hi]);
                let (e_lo, e_hi) = (eq_tau[lo],eq_tau[hi]);
        
                for (t, acc) in [(t0,&mut g0),(t1,&mut g1),(t2,&mut g2),(t3,&mut g3),(t4,&mut g4)] {

                    // interpolate each mle at the challenge value
                    let a = lerp(a_lo, a_hi, t);
                    let b = lerp(b_lo, b_hi, t);
                    let c = lerp(c_lo, c_hi, t);
                    let m = lerp(m_lo, m_hi, t);
                    let e = lerp(e_lo, e_hi, t);

                    // the add gate is degree <= 2
                    let s_add = (K::ONE - m) * (a + b - c);

                    // the mul gate is degree <= 3
                    let s_mul = m * (a * b - c); 

                    // combine the add and mul gates
                    *acc += e * (s_add + s_mul);
                }
            }
            vec![g0,g1,g2,g3,g4]
        }
    }

    /// Prove the SpeedySpartan proof for a given preprocessed circuit, witness, and pcs_witness. 
    /// The transcript is stored in the preprocessed circuit and should contain trusted commitments 
    /// to the circuit. The pcs_witness is the pcs instance that is used to prove an opening of the
    /// witness. However, both the witness pcs and the preprocessor should have written to the same
    /// transcript.
    fn prove(
        c: PreprocessedCircuit<F, K, MT, PCS, BatchedPCS>,
        witness: &Vec<K>,
        pcs_witness: PCS,
    ) -> Result<VerifierTranscript<K>, Error> {
        profile!("SpeedySpartanProver::prove");

        let params = c.params;

        // retrieve parameters from preprocessed circuit
        let mut transcript = c.transcript;
        let mut q_m = c.q_m;
        let (m, n, d) = (c.m, c.n, params.d); // num constraints, num witness elms + io, shout d
        let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);

        // zA, zB, zC are virtual mles representing the matrix vector products Az, Bz, Cz
        let mut zA = (0..m).map(|i| witness[c.raw_addresses_A[i]]).collect::<Vec<K>>();
        let mut zB = (0..m).map(|i| witness[c.raw_addresses_B[i]]).collect::<Vec<K>>();
        let mut zC = (0..m).map(|i| witness[c.raw_addresses_C[i]]).collect::<Vec<K>>();

        // verifier samples tau challenge for circuit satisfiability zerocheck
        let tau = transcript.sample_field_vector(s);
        let mut eq_tau = tensor_expand(&tau);

        // Invoking the zerocheck protocol on f(x) eq_tau(x) = c demonstrates that the circuit is valid at every gate. 
        let mut r_cycle = Vec::with_capacity(s);
        let mut claim = K::ZERO;
        for i in 0..s {
            // compute the round message and write to transcript
            let g = Self::zerocheck_round_message(&zA, &zB, &zC, &q_m, &eq_tau);
            transcript.write_field_vec(&g);
            
            // sample challenge
            r_cycle.push(transcript.sample_field_elm());

            // check round message consistency and set the expected claim for the next round
            claim = check_round_msg_consistency_quartic(&g, claim, r_cycle[i]);

            // fold each mle
            let r_cycle_val = r_cycle[i];
            parallel::maybe_join5(
                || fold_mle_low_to_high(&mut zA, r_cycle_val),
                || fold_mle_low_to_high(&mut zB, r_cycle_val),
                || fold_mle_low_to_high(&mut zC, r_cycle_val),
                || fold_mle_low_to_high(&mut q_m, r_cycle_val),
                || fold_mle_low_to_high(&mut eq_tau, r_cycle_val),
            );
        }

        // write vA, vB, vC to transcript
        transcript.write_field_elm(zA[0]); // vA <- ~zA(r)
        transcript.write_field_elm(zB[0]); // vB <- ~zB(r)
        transcript.write_field_elm(zC[0]); // vC <- ~zC(r)

        // Next, engage in SHOUT protocol for read checking
        let shout_batched = SHOUTReadCheckBatched::new(
            c.addr_A_d.clone(), c.addr_B_d.clone(), c.addr_C_d.clone(), 
            c.raw_addresses_A.clone(), c.raw_addresses_B.clone(), c.raw_addresses_C.clone(), 
            s_prime, s, witness.clone(), zA[0], zB[0], zC[0], r_cycle, d
        );

        // addr polynomials opened at (r_addr, r_cycle), witness opened at r_addr
        let (r_address, r_cycle_prime, addr_A_openings, addr_B_openings, addr_C_openings, witness_opening) = 
            shout_batched.prove(&mut transcript)?;

        // prove witness opening
        Self::prove_opening(witness_opening, witness.to_vec(), &r_address, pcs_witness, &mut transcript)?;

        // split r_address according to shout d parameter
        let r_address_chunks = r_address_chunks_lsb::<K>(&r_address, s_prime, d);

        // construct points to open for each addr_M_i poly
        let mut addr_M_eval_points = Vec::with_capacity(d);
        for i in 0..d {
            let mut eval_point = r_address_chunks[i].clone();
            eval_point.extend(&r_cycle_prime);
            addr_M_eval_points.push(eval_point);
        }

        // prove openings of each addr_M_i poly
        // note: the eval claims are written to the transcript within the opening proof
        match params.pcs_batching_strategy {
            PCSBatchingStrategy::BatchedOpen => {
                let mut batched_pcs_provers = c.batched_pcs_provers.unwrap();
                for i in 0..d {
                    Self::prove_batched_opening(
                        vec![addr_A_openings[i], addr_B_openings[i], addr_C_openings[i]],           // eval claims 
                        vec![c.addr_A_d[i].clone(), c.addr_B_d[i].clone(), c.addr_C_d[i].clone()],  // mles
                        &addr_M_eval_points[i],  
                        batched_pcs_provers.remove(0), &mut transcript)?;
                }
            }
            PCSBatchingStrategy::MultiOpen => {
                // collect eval points
                let mut eval_claims = Vec::with_capacity(d);
                let mut eval_points = Vec::with_capacity(d);
                let mut mles = Vec::with_capacity(d);
                for i in 0..d {
                    eval_points.extend(vec![addr_M_eval_points[i].clone(), addr_M_eval_points[i].clone(), addr_M_eval_points[i].clone()]);
                    eval_claims.extend(vec![addr_A_openings[i], addr_B_openings[i], addr_C_openings[i]]);
                    mles.extend(vec![c.addr_A_d[i].clone(), c.addr_B_d[i].clone(), c.addr_C_d[i].clone()]);
                }
                
                // pad eval points to power of two if not
                while !mles.len().is_power_of_two() {
                    mles.push(vec![K::ZERO; c.addr_A_d[0].len()]);
                    eval_claims.push(K::ZERO);
                    eval_points.push(vec![K::ZERO; c.addr_A_d[0].len().ilog2() as usize]);
                }

                Self::prove_multi_opening(
                    eval_claims, mles, eval_points, c.multi_open_pcs_prover.unwrap(), &mut transcript)?;
            }
        }

        Ok(transcript.to_verifier())
    }

    /// Verify the SpeedySpartan proof for a given preprocessed circuit, transcript, and params.
    fn verify(
        circuit: &PreprocessedCircuit<F, K, MT, PCS, BatchedPCS>,
        transcript: &mut VerifierTranscript<K>,
        params: &SpeedySpartanParams<K>,
    ) -> Result<(), Error> {
        profile!("speedy_spartan::verify");
    
        let (m, n, d) = (circuit.m, circuit.n, params.d);  // num constraints, num witness elms + io, shout d
        let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);

        // read commitments to addr polys made by the pre processor
        let (unaggregated_commitments, aggregate_commitments, lambda_powers) = match params.pcs_batching_strategy {
            PCSBatchingStrategy::BatchedOpen => {

                let mut unaggregated_addr_poly_commitments = Vec::with_capacity(d);
                let mut lambda_powers = Vec::with_capacity(d);
                let mut aggregate_commitments = Vec::with_capacity(d);
        
                let num_addr_polys = 3; // TODO rm magic number
                for _ in 0..d {
                    let (unaggregated_commitments, aggregate_commitment, lambda_pows) = 
                        BatchedPCS::read_aggregate_commitment(num_addr_polys , transcript)?;
        
                    unaggregated_addr_poly_commitments.push(unaggregated_commitments);
                    aggregate_commitments.push(aggregate_commitment);
                    lambda_powers.push(lambda_pows);
                }

                (unaggregated_addr_poly_commitments, aggregate_commitments, lambda_powers)
            }
            PCSBatchingStrategy::MultiOpen => {
                let n_mles_committed = (3 * d).next_power_of_two();
                let (unaggregated_commitments, aggregate_commitment, lambda_powers) = 
                    BatchedPCS::read_aggregate_commitment(n_mles_committed , transcript)?;

                (vec![unaggregated_commitments; d], vec![aggregate_commitment; d], vec![lambda_powers; d])
            }
        };

        // read the witness committed to by the prover
        let witness_commit = PCS::read_commitment(transcript)?;
    
        // read sampled tau from transcript
        let tau = transcript.sample_field_vector(s);
    
        // retrieve round msgs and challenges from transcript for initial sumcheck
        let mut r_cycle = Vec::with_capacity(s);
    
        // verify the zerocheck proof from the transcript
        let mut c = K::ZERO;
        for i in 0..s {
            let round_msg = transcript.read_field_vec();
            r_cycle.push(transcript.sample_field_elm());
            c = check_round_msg_consistency_quartic(&round_msg, c, r_cycle[i]);
        }
    
        // read vA, vB, vC from transcript
        let vA = transcript.read_field_elm();
        let vB = transcript.read_field_elm();
        let vC = transcript.read_field_elm();
    
        // query the q wiring polynomials and eq_tau at r
        let eq_r = tensor_expand(&r_cycle);
        let vm = inner_product(&eq_r, &circuit.q_m);
        let e = eq_r_eval(&r_cycle, &tau);
    
        // verify the zerocheck claim is consistent with the circuit wiring
        assert_eq!(c, e * ((K::ONE - vm) * (vA + vB - vC) + vm * (vA * vB - vC)));

        // Perform shout read checking for each matrix M
        let (claim, r_address, r_cycle_prime, batching_scalars) = 
            SHOUTReadCheckBatched::verify(s_prime, s, vA, vB, vC, transcript)?;

        // Verify openings
        let z_opening = Self::verify_opening(
            &r_address, s_prime, transcript, witness_commit, params)?;

        // split r_address according to shout d parameter
        let r_address_chunks = r_address_chunks_lsb::<K>(&r_address, s_prime, d);

        // verify openings of each addr_M_d poly
        // note: the openings are written to the transcript within the opening proof, these are returned and collected
        let addr_M_openings = match params.pcs_batching_strategy {
            PCSBatchingStrategy::BatchedOpen => {
                let num_addr_polys = 3;
                // point to open for each addr_M_i poly
                let mut addr_M_eval_points = Vec::with_capacity(d);
                for i in 0..d {
                    let mut eval_point = r_address_chunks[i].clone();
                    eval_point.extend(&r_cycle_prime);
                    addr_M_eval_points.push(eval_point);
                }
        
                // verify openings of each addr_M_d poly
                let log_n = addr_M_eval_points[0].len();
                let mut addr_M_openings = Vec::with_capacity(d);
                for i in 0..d {
                    addr_M_openings.push(Self::verify_batched_opening(
                        &addr_M_eval_points[i],
                        log_n,
                        num_addr_polys,
                        transcript,
                        &unaggregated_commitments[i],
                        aggregate_commitments[i],
                        lambda_powers[i].clone(),
                        params,
                    ).unwrap());        
                }

                addr_M_openings.into_iter().flatten().collect()
            },
            PCSBatchingStrategy::MultiOpen => {
                let log_n = r_address_chunks[0].len() + r_cycle_prime.len();
                let mut addr_M_eval_points = Vec::with_capacity((3 * d).next_power_of_two());
        
                for i in 0..d {
                    let mut p = r_address_chunks[i].clone();
                    p.extend(&r_cycle_prime);
                    addr_M_eval_points.extend(vec![p.clone(), p.clone(), p.clone()]);  // same for all three addr polys
                }
        
                // pad to power-of-two with a dummy point of the correct arity
                while addr_M_eval_points.len() < (3 * d).next_power_of_two() {
                    addr_M_eval_points.push(vec![K::ZERO; log_n]);
                }

                let n_mles_committed = (3 * d).next_power_of_two();
        
                // verify multi openings of addr polys
                Self::verify_multi_opening(
                    &addr_M_eval_points,
                    log_n,
                    n_mles_committed,
                    transcript,
                    unaggregated_commitments[0].clone(),
                    aggregate_commitments[0].clone(),
                    lambda_powers[0].clone(),
                    params,
                )?
            }
        };

        // compute the products of each addr_M_d within the argument
        let addr_A_openings_product = (0..d).fold(K::ONE, |acc, i| acc * addr_M_openings[3 * i]);
        let addr_B_openings_product = (0..d).fold(K::ONE, |acc, i| acc * addr_M_openings[3 * i + 1]);
        let addr_C_openings_product = (0..d).fold(K::ONE, |acc, i| acc * addr_M_openings[3 * i + 2]);

        let eq_r_at_r_cycle = eq_r_eval(&r_cycle, &r_cycle_prime);

        // final shout check
        assert_eq!(
            claim, 
            eq_r_at_r_cycle * (
                batching_scalars[0] * addr_A_openings_product + 
                batching_scalars[1] * addr_B_openings_product + 
                batching_scalars[2] * addr_C_openings_product
            ) * z_opening);

        Ok(())
    }
}

// split r_address into d chunks aligned with shout sumcheck access pattern
pub fn r_address_chunks_lsb<F: Field>(r_address: &[F], log_k: usize, d: usize) -> Vec<Vec<F>> {
    profile!("r_address_chunks_lsb");

    debug_assert_eq!(r_address.len(), log_k);
    debug_assert!(log_k % d == 0);
    r_address.chunks(log_k / d).rev().map(|chunk| chunk.to_vec()).collect()
}