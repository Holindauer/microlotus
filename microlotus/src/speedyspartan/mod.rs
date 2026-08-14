pub mod circuits;
pub mod compiler;
pub mod preprocessor;
pub mod shout;
pub mod shout_batched;
pub mod speedy_spartan;
pub mod speedy_spartan_basefold;
pub mod speedy_spartan_microlotus;

use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, eq_r_eval, fold_mle_low_to_high, inner_product, lerp, tensor_expand},
    },
    field::{Field, extension_field::ExtensionField},
    iopp::{
        merkle_tree::MerkleTree,
        random_foldable_codes::RandomFoldableCode,
    },
    pcs::pcs::{BatchedPCSProver, PCSProver},
    profile,
    speedyspartan::{
        preprocessor::PreprocessedCircuit, shout_batched::SHOUTReadCheckBatched,
    },
    sumcheck::sumcheck::check_round_msg_quartic,
};

pub use shout_batched::SpeedySpartanShoutProof;

/// batching strategy for pcs proofs
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PCSBatchingStrategy {
    BatchedOpen, // same poly batch opened at multiple points w/ batched basefold/fri
    MultiOpen,   // multiple polys opened at multiple points w/ hyperplonk multi-open
}

/// Parameters for a SpeedySpartan SNARK proof
#[derive(Clone)]
pub struct SpeedySpartanParams<F: Field> {
    pub inv_log_rate: usize,    // inverse log rate for random foldable code
    pub num_fri_queries: usize, // n FRI queries for the FRI query phase
    pub target_oracle_skip_arity: usize, // target oracle skip arity for openings by round in FRI
    pub pcs_batching_strategy: PCSBatchingStrategy, // prove openigns by multi-open or multiple batch openings
    pub encoding_scheme: RandomFoldableCode<F>,     // encoding scheme
    pub d: usize,                                   // shout d parameter
}

pub fn absorb_addr_commitments<K: Field, MT: MerkleTree>(
    transcript: &mut ProofTranscript<K>,
    addr_unaggregated_commitments: &[MT::Digest],
) {
    for commitment in addr_unaggregated_commitments {
        transcript.absorb_bytes(MT::digest_to_bytes(commitment).as_slice());
    }
}

pub fn absorb_witness_commitment<K: Field, MT: MerkleTree>(
    transcript: &mut ProofTranscript<K>,
    witness_commitment: &MT::Digest,
) {
    transcript.absorb_bytes(MT::digest_to_bytes(witness_commitment).as_slice());
}

#[derive(Clone)]
pub struct SpeedySpartanZerocheckProof<K: Field> {
    pub round_msgs: Vec<Vec<K>>,
    pub v_a: K,
    pub v_b: K,
    pub v_c: K,
}

#[derive(Clone)]
pub struct SpeedySpartanProof<K: Field, W, B, M> {
    pub zerocheck: SpeedySpartanZerocheckProof<K>,
    pub shout: SpeedySpartanShoutProof<K>,
    pub witness: W,
    pub witness_eval_claim: K,
    pub batched_addr: Vec<B>,
    pub batched_addr_eval_claims: Vec<Vec<K>>,
    pub multi_open: Option<M>,
    pub multi_open_eval_claims: Vec<K>,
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
    type WitnessOpeningProof;
    type BatchedOpeningProof;
    type MultiOpeningProof;

    /// Makes a FRI commitment to the witness. Commitments to the circuit
    /// polynomials are handled during the preprocessing phase.
    fn commit(witness: Vec<K>, params: &SpeedySpartanParams<K>) -> Self;
    fn witness_commitment(&self) -> MT::Digest;

    /// Prove a single opening eval_claim for mle at eval_point w/ pcs_prover
    fn prove_opening(
        eval_claim: K,
        mle: Vec<K>,
        eval_point: &Vec<K>,
        pcs_prover: PCS,
        params: &SpeedySpartanParams<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<Self::WitnessOpeningProof, Error>;

    /// Verify a typed opening proof for a single opening at eval_point for the
    /// commitment for a log_n size mle.
    fn verify_opening(
        transcript: &mut ProofTranscript<K>,
        proof: &Self::WitnessOpeningProof,
        witness_commitment: &MT::Digest,
        eval_point: &Vec<K>,
        eval_claim: K,
        log_n: usize,
        params: &SpeedySpartanParams<K>,
    ) -> Result<(), Error>;

    /// Prove a batch of openings for multiple mles at a single eval_point using the
    /// batched_pcs_prover. Returns an error if the proof fails.
    fn prove_batched_opening(
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>,
        eval_point: &Vec<K>,
        batched_pcs_prover: BatchedPCS,
        params: &SpeedySpartanParams<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<Self::BatchedOpeningProof, Error>;

    /// Verify a batch of openings for multiple mles at a single eval_point using the batched_pcs_prover.
    fn verify_batched_opening(
        transcript: &mut ProofTranscript<K>,
        proof: &Self::BatchedOpeningProof,
        unaggregated_poly_commitments: &[MT::Digest],
        eval_point: &Vec<K>,
        eval_claims: &[K],
        log_n: usize,
        params: &SpeedySpartanParams<K>,
    ) -> Result<(), Error>;

    /// Prove a batch of openings for multiple mles at multiple eval_points using the batched_pcs_prover.
    fn prove_multi_opening(
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>,
        eval_points: Vec<Vec<K>>,
        batched_pcs_prover: BatchedPCS,
        params: &SpeedySpartanParams<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<Self::MultiOpeningProof, Error>;

    /// Verify a batch of openings for multiple mles at multiple eval_points using the batched_pcs_prover.
    /// The multi-open uses the multi-open technique in section 3.8 of https://eprint.iacr.org/2022/1355.pdf
    fn verify_multi_opening(
        transcript: &mut ProofTranscript<K>,
        proof: &Self::MultiOpeningProof,
        unaggregated_poly_commitments: &[MT::Digest],
        eval_points: &[Vec<K>],
        eval_claims: &[K],
        log_n: usize,
        params: &SpeedySpartanParams<K>,
    ) -> Result<(), Error>;

    /// Compute the univariate round message for the f(x) * eq(tau, x) in the zerocheck
    fn zerocheck_round_message(z_A: &[K], z_B: &[K], z_C: &[K], q_m: &[K], eq_tau: &[K]) -> Vec<K> {
        profile!("SpeedySpartanProver::zerocheck_round_message");

        let n_half = z_A.len() >> 1;

        let t0 = K::ZERO;
        let t1 = K::ONE;
        let t2 = t1 + t1;
        let t3 = t2 + t1;
        let t4 = t3 + t1;

        let (mut g0, mut g1, mut g2, mut g3, mut g4) =
            (K::ZERO, K::ZERO, K::ZERO, K::ZERO, K::ZERO);

        for i in 0..n_half {
            let (lo, hi) = (2 * i, 2 * i + 1);

            let (a_lo, a_hi) = (z_A[lo], z_A[hi]);
            let (b_lo, b_hi) = (z_B[lo], z_B[hi]);
            let (c_lo, c_hi) = (z_C[lo], z_C[hi]);
            let (m_lo, m_hi) = (q_m[lo], q_m[hi]);
            let (e_lo, e_hi) = (eq_tau[lo], eq_tau[hi]);

            for (t, acc) in [
                (t0, &mut g0),
                (t1, &mut g1),
                (t2, &mut g2),
                (t3, &mut g3),
                (t4, &mut g4),
            ] {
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
        vec![g0, g1, g2, g3, g4]
    }

    /// Prove the SpeedySpartan proof for a given preprocessed circuit, witness, and pcs_witness.
    /// The preprocessed circuit contains trusted commitments to the arithmetized circuit
    /// polynomials. The pcs_witness is the pcs instance that is used to prove an opening of the
    /// witness. Fiat-Shamir challenges are derived from a fresh transcript that replays those
    /// public commitments before absorbing the typed proof messages.
    fn prove(
        c: PreprocessedCircuit<F, K, MT, PCS, BatchedPCS>,
        witness: &Vec<K>,
        pcs_witness: PCS,
        witness_commitment: MT::Digest,
    ) -> Result<
        SpeedySpartanProof<
            K,
            Self::WitnessOpeningProof,
            Self::BatchedOpeningProof,
            Self::MultiOpeningProof,
        >,
        Error,
    > {
        profile!("SpeedySpartanProver::prove");

        // retrieve parameters from preprocessed circuit
        let params = c.params.clone();
        let mut transcript = ProofTranscript::<K>::new();
        absorb_addr_commitments::<K, MT>(&mut transcript, &c.addr_unaggregated_commitments);
        absorb_witness_commitment::<K, MT>(&mut transcript, &witness_commitment);

        let mut q_m = c.q_m;
        let (m, n, d) = (c.m, c.n, params.d); // num constraints, num witness elms + io, shout d
        let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);

        // zA, zB, zC are virtual mles representing the matrix vector products Az, Bz, Cz
        let mut zA = (0..m)
            .map(|i| witness[c.raw_addresses_A[i]])
            .collect::<Vec<K>>();
        let mut zB = (0..m)
            .map(|i| witness[c.raw_addresses_B[i]])
            .collect::<Vec<K>>();
        let mut zC = (0..m)
            .map(|i| witness[c.raw_addresses_C[i]])
            .collect::<Vec<K>>();

        // verifier samples tau challenge after the witness commitment is fixed
        let tau = transcript.squeeze_field_vector(s);
        let mut eq_tau = tensor_expand(&tau);

        // Invoking the zerocheck protocol on f(x) eq_tau(x) = c demonstrates that the circuit is valid at every gate.
        let mut r_cycle = Vec::with_capacity(s);
        let mut zerocheck_round_msgs = Vec::with_capacity(s);
        let mut claim = K::ZERO;
        for i in 0..s {
            // compute the round message and write to transcript
            let g = Self::zerocheck_round_message(&zA, &zB, &zC, &q_m, &eq_tau);
            transcript.absorb_field_vec(&g);
            zerocheck_round_msgs.push(g);

            // sample challenge
            r_cycle.push(transcript.squeeze_field_elm());

            // check round message consistency and set the expected claim for the next round
            claim = check_round_msg_quartic(&zerocheck_round_msgs[i], claim, r_cycle[i]);

            // fold each mle
            let r = r_cycle[i];
            fold_mle_low_to_high(&mut zA, r);
            fold_mle_low_to_high(&mut zB, r);
            fold_mle_low_to_high(&mut zC, r);
            fold_mle_low_to_high(&mut q_m, r);
            fold_mle_low_to_high(&mut eq_tau, r);
        }

        let zerocheck_proof = SpeedySpartanZerocheckProof {
            round_msgs: zerocheck_round_msgs,
            v_a: zA[0],
            v_b: zB[0],
            v_c: zC[0],
        };
        // write vA, vB, vC to transcript
        transcript.absorb_field_elm(zerocheck_proof.v_a);
        transcript.absorb_field_elm(zerocheck_proof.v_b);
        transcript.absorb_field_elm(zerocheck_proof.v_c);

        // Next, engage in SHOUT protocol for read checking
        let shout_batched = SHOUTReadCheckBatched::new(
            c.addr_A_d.clone(),
            c.addr_B_d.clone(),
            c.addr_C_d.clone(),
            c.raw_addresses_A.clone(),
            c.raw_addresses_B.clone(),
            c.raw_addresses_C.clone(),
            s_prime,
            s,
            witness.clone(),
            zerocheck_proof.v_a,
            zerocheck_proof.v_b,
            zerocheck_proof.v_c,
            r_cycle,
            d,
        );

        // addr polynomials opened at (r_addr, r_cycle), witness opened at r_addr
        let (
            r_address,
            r_cycle_prime,
            addr_A_openings,
            addr_B_openings,
            addr_C_openings,
            witness_opening,
            shout_proof,
        ) = shout_batched.prove(&mut transcript)?;

        // prove witness opening (witness commitment already absorbed before tau)
        let witness_proof = Self::prove_opening(
            witness_opening,
            witness.to_vec(),
            &r_address,
            pcs_witness,
            &params,
            &mut transcript,
        )?;

        // split r_address according to shout d parameter
        let r_address_chunks = r_address_chunks_lsb::<K>(&r_address, s_prime, d);

        // construct points to open for each addr_M_i poly
        let mut addr_M_eval_points = Vec::with_capacity(d);
        for i in 0..d {
            let mut eval_point = r_address_chunks[i].clone();
            eval_point.extend(&r_cycle_prime);
            addr_M_eval_points.push(eval_point);
        }

        let (
            batched_addr_proofs,
            batched_addr_eval_claims,
            multi_open_proof,
            multi_open_eval_claims,
        ) = match params.pcs_batching_strategy {
            PCSBatchingStrategy::BatchedOpen => {
                let mut batched_pcs_provers = c.batched_pcs_provers.unwrap();
                let mut batch_proofs = Vec::with_capacity(d);
                let mut batch_claims = Vec::with_capacity(d);
                for i in 0..d {
                    let claims = vec![addr_A_openings[i], addr_B_openings[i], addr_C_openings[i]];
                    batch_proofs.push(Self::prove_batched_opening(
                        claims.clone(),
                        vec![
                            c.addr_A_d[i].clone(),
                            c.addr_B_d[i].clone(),
                            c.addr_C_d[i].clone(),
                        ],
                        &addr_M_eval_points[i],
                        batched_pcs_provers.remove(0),
                        &params,
                        &mut transcript,
                    )?);
                    batch_claims.push(claims);
                }
                (batch_proofs, batch_claims, None, Vec::new())
            }
            PCSBatchingStrategy::MultiOpen => {
                let mut eval_claims = Vec::with_capacity(d);
                let mut eval_points = Vec::with_capacity(d);
                let mut mles = Vec::with_capacity(d);
                for i in 0..d {
                    eval_points.extend(vec![
                        addr_M_eval_points[i].clone(),
                        addr_M_eval_points[i].clone(),
                        addr_M_eval_points[i].clone(),
                    ]);
                    eval_claims.extend(vec![
                        addr_A_openings[i],
                        addr_B_openings[i],
                        addr_C_openings[i],
                    ]);
                    mles.extend(vec![
                        c.addr_A_d[i].clone(),
                        c.addr_B_d[i].clone(),
                        c.addr_C_d[i].clone(),
                    ]);
                }

                let log_n_addr_open = addr_M_eval_points[0].len();
                while !mles.len().is_power_of_two() {
                    mles.push(vec![K::ZERO; c.addr_A_d[0].len()]);
                    eval_claims.push(K::ZERO);
                    eval_points.push(vec![K::ZERO; log_n_addr_open]);
                }

                let multi = Self::prove_multi_opening(
                    eval_claims.clone(),
                    mles,
                    eval_points,
                    c.multi_open_pcs_prover.unwrap(),
                    &params,
                    &mut transcript,
                )?;
                (Vec::new(), Vec::new(), Some(multi), eval_claims)
            }
        };

        Ok(SpeedySpartanProof {
            zerocheck: zerocheck_proof,
            shout: shout_proof,
            witness: witness_proof,
            witness_eval_claim: witness_opening,
            batched_addr: batched_addr_proofs,
            batched_addr_eval_claims,
            multi_open: multi_open_proof,
            multi_open_eval_claims,
        })
    }

    /// Verify the SpeedySpartan proof for a given preprocessed circuit, typed proof, and params.
    fn verify(
        circuit: &PreprocessedCircuit<F, K, MT, PCS, BatchedPCS>,
        proof: &SpeedySpartanProof<
            K,
            Self::WitnessOpeningProof,
            Self::BatchedOpeningProof,
            Self::MultiOpeningProof,
        >,
        witness_commitment: MT::Digest,
        params: &SpeedySpartanParams<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(), Error> {
        profile!("speedy_spartan::verify");

        absorb_addr_commitments::<K, MT>(transcript, &circuit.addr_unaggregated_commitments);
        absorb_witness_commitment::<K, MT>(transcript, &witness_commitment);

        let (m, n, d) = (circuit.m, circuit.n, params.d); // num constraints, num witness elms + io, shout d
        let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);

        // read sampled tau from transcript (after witness commitment)
        let tau = transcript.squeeze_field_vector(s);

        // retrieve round msgs and challenges from transcript for initial sumcheck
        let mut r_cycle = Vec::with_capacity(s);

        // verify the zerocheck proof from the typed proof
        let mut c = K::ZERO;
        for i in 0..s {
            transcript.absorb_field_vec(&proof.zerocheck.round_msgs[i]);
            r_cycle.push(transcript.squeeze_field_elm());
            c = check_round_msg_quartic(&proof.zerocheck.round_msgs[i], c, r_cycle[i]);
        }
        // read vA, vB, vC from transcript
        transcript.absorb_field_elm(proof.zerocheck.v_a);
        transcript.absorb_field_elm(proof.zerocheck.v_b);
        transcript.absorb_field_elm(proof.zerocheck.v_c);

        // query the q wiring polynomials and eq_tau at r
        let eq_r = tensor_expand(&r_cycle);
        let vm = inner_product(&eq_r, &circuit.q_m);
        let e = eq_r_eval(&r_cycle, &tau);

        // verify the zerocheck claim is consistent with the circuit wiring
        assert_eq!(
            c,
            e * ((K::ONE - vm)
                * (proof.zerocheck.v_a + proof.zerocheck.v_b - proof.zerocheck.v_c)
                + vm * (proof.zerocheck.v_a * proof.zerocheck.v_b - proof.zerocheck.v_c))
        );

        // Perform shout read checking for each matrix M
        let (claim, r_address, r_cycle_prime, batching_scalars) = SHOUTReadCheckBatched::verify(
            s_prime,
            s,
            proof.zerocheck.v_a,
            proof.zerocheck.v_b,
            proof.zerocheck.v_c,
            &proof.shout,
            transcript,
        )?;

        // Verify witness opening (witness commitment already absorbed before tau)
        Self::verify_opening(
            transcript,
            &proof.witness,
            &witness_commitment,
            &r_address,
            proof.witness_eval_claim,
            s_prime,
            params,
        )?;

        // split r_address according to shout d parameter
        let r_address_chunks = r_address_chunks_lsb::<K>(&r_address, s_prime, d);

        // verify openings of each addr_M_d poly
        let addr_M_openings = match params.pcs_batching_strategy {
            PCSBatchingStrategy::BatchedOpen => {
                let mut addr_M_eval_points = Vec::with_capacity(d);
                for i in 0..d {
                    let mut eval_point = r_address_chunks[i].clone();
                    eval_point.extend(&r_cycle_prime);
                    addr_M_eval_points.push(eval_point);
                }

                let log_n = addr_M_eval_points[0].len();
                let mut openings = Vec::with_capacity(3 * d);
                for i in 0..proof.batched_addr.len() {
                    let eval_claims = &proof.batched_addr_eval_claims[i];
                    Self::verify_batched_opening(
                        transcript,
                        &proof.batched_addr[i],
                        &circuit.addr_unaggregated_commitments[3 * i..3 * i + 3],
                        &addr_M_eval_points[i],
                        eval_claims,
                        log_n,
                        params,
                    )?;
                    openings.extend_from_slice(eval_claims);
                }
                openings
            }
            PCSBatchingStrategy::MultiOpen => {
                let log_n = r_address_chunks[0].len() + r_cycle_prime.len();
                let mut eval_points = Vec::with_capacity((3 * d).next_power_of_two());
                for i in 0..d {
                    let mut p = r_address_chunks[i].clone();
                    p.extend(&r_cycle_prime);
                    eval_points.extend(vec![p.clone(), p.clone(), p.clone()]); // same for all three addr polys
                }
                while eval_points.len() < (3 * d).next_power_of_two() {
                    eval_points.push(vec![K::ZERO; log_n]);
                }
                let multi_proof = proof.multi_open.as_ref().unwrap();
                Self::verify_multi_opening(
                    transcript,
                    multi_proof,
                    &circuit.addr_unaggregated_commitments,
                    &eval_points,
                    &proof.multi_open_eval_claims,
                    log_n,
                    params,
                )?;
                proof.multi_open_eval_claims.clone()
            }
        };

        let eq_r_at_r_cycle = eq_r_eval(&r_cycle, &r_cycle_prime);

        // compute the products of each addr_M_d within the argument
        let addr_A_product = (0..d).fold(K::ONE, |acc, i| acc * addr_M_openings[3 * i]);
        let addr_B_product = (0..d).fold(K::ONE, |acc, i| acc * addr_M_openings[3 * i + 1]);
        let addr_C_product = (0..d).fold(K::ONE, |acc, i| acc * addr_M_openings[3 * i + 2]);

        // final shout check
        assert_eq!(
            claim,
            eq_r_at_r_cycle
                * (batching_scalars[0] * addr_A_product
                    + batching_scalars[1] * addr_B_product
                    + batching_scalars[2] * addr_C_product)
                * proof.witness_eval_claim
        );

        Ok(())
    }
}

// split r_address into d chunks aligned with shout sumcheck access pattern
pub fn r_address_chunks_lsb<F: Field>(r_address: &[F], log_k: usize, d: usize) -> Vec<Vec<F>> {
    profile!("r_address_chunks_lsb");

    debug_assert_eq!(r_address.len(), log_k);
    debug_assert!(log_k % d == 0);
    r_address
        .chunks(log_k / d)
        .rev()
        .map(|chunk| chunk.to_vec())
        .collect()
}
