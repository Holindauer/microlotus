use rand::rand_core::le;

use crate::{
    field::{Field, extension_field::ExtensionField},
    sumcheck::sumcheck::check_round_msg_consistency_quartic,
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::{Error, tensor_expand, fold_mle_low_to_high, inner_product, lerp, eq_r_eval}},
    iopp::{merkle_tree::{MerkleTree, KeccakDigest}, random_foldable_code::RandomFoldableCode},
    snark::{shout_batched::SHOUTReadCheckBatched, preprocessor::PreprocessedCircuit},
    pcs::pcs::{PCSProver, BatchedPCSProver},
    profile,
};

/// SpeedySpartan SNARK prover trait
#[allow(non_snake_case)]
pub trait SpeedySpartanProver<'a, F, K, MT, PCS, BatchedPCS> 
where 
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
    BatchedPCS: BatchedPCSProver<'a, K, MT>,
{
    fn commit(
        witness: Vec<K>,
        inv_log_rate: usize,
        random_foldable_code: &'a RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
        num_fri_queries: usize,
        witness_fri_folding_arities: Option<Vec<usize>>,
    ) -> Self; 

    fn prove_opening( 
        eval_claim: K,
        mle: Vec<K>, 
        eval_point: &Vec<K>,
        pcs_prover: PCS,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error>;

    fn prove_batched_openings( 
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>, 
        eval_point: &Vec<K>,
        pcs_prover: BatchedPCS,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error>;

    fn verify_batched_opening(
        eval_point: &Vec<K>,
        log_n: usize,
        num_polynomials: usize,
        num_fri_queries: usize,
        inv_log_rate: usize,
        fri_folding_arities: Option<Vec<usize>>,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut VerifierTranscript<K>,
        unaggregated_poly_commitments: &Vec<KeccakDigest>,
        initial_aggregate_commitment: KeccakDigest,
        lambda_powers: Vec<K>,
    ) -> Result<Vec<K>, Error>;

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_opening(
        eval_point: &Vec<K>,
        log_n: usize,
        num_fri_queries: usize,
        fri_folding_arities: Option<Vec<usize>>,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut VerifierTranscript<K>,
        commitment: KeccakDigest
    ) -> Result<K, Error>;

    fn zerocheck_round_message(z_A: &[K], z_B: &[K], z_C: &[K], q_m: &[K], eq_tau: &[K]) -> Vec<K> {
        profile!("SpeedySpartanProver::zerocheck_round_message");

        let n_half = z_A.len() >> 1;
        let (mut g0, mut g1, mut g2, mut g3, mut g4) = (K::ZERO, K::ZERO, K::ZERO, K::ZERO, K::ZERO);
    
        let t0 = K::ZERO;
        let t1 = K::ONE;
        let t2 = t1 + t1;
        let t3 = t2 + t1;
        let t4 = t3 + t1;
    
        for i in 0..n_half {
            let (lo, hi) = (2*i, 2*i+1); 
    
            let (a_lo, a_hi) = (z_A[lo], z_A[hi]);
            let (b_lo, b_hi) = (z_B[lo], z_B[hi]);
            let (c_lo, c_hi) = (z_C[lo], z_C[hi]);
            let (m_lo, m_hi) = (q_m[lo], q_m[hi]);
            let (e_lo, e_hi) = (eq_tau[lo],eq_tau[hi]);
    
            for (t, acc) in [(t0,&mut g0),(t1,&mut g1),(t2,&mut g2),(t3,&mut g3),(t4,&mut g4)] {

                // interpolate each mle at the challene value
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

    fn prove_non_interactive(
        c: PreprocessedCircuit<'a, F, K, MT, PCS, BatchedPCS>,
        witness: &Vec<K>,
        pcs_witness: PCS,
    ) -> Result<VerifierTranscript<K>, Error> {
        profile!("SpeedySpartanProver::prove_non_interactive");

        // retrieve parameters from preprocessed circuit
        let mut transcript = c.transcript;
        let mut q_m = c.q_m;
        let (m, n, d) = (c.m, c.n, c.d); // num constraints, num witness elms + io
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
            fold_mle_low_to_high(&mut zA, r_cycle[i]);
            fold_mle_low_to_high(&mut zB, r_cycle[i]);
            fold_mle_low_to_high(&mut zC, r_cycle[i]);
            fold_mle_low_to_high(&mut q_m, r_cycle[i]);
            fold_mle_low_to_high(&mut eq_tau, r_cycle[i]);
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
            shout_batched.prove_non_interactive(&mut transcript)?;

        // prove openings
        Self::prove_opening(witness_opening, witness.to_vec(), &r_address, pcs_witness, &mut transcript)?;

        let r_address_chunks = r_address_chunks_lsb::<K>(&r_address, s_prime, d);

        // point to open for each addr_M_i poly
        let mut addr_M_eval_points = Vec::with_capacity(d);
        for i in 0..d {
            let mut eval_point = r_address_chunks[i].clone();
            eval_point.extend(&r_cycle_prime);
            addr_M_eval_points.push(eval_point);
        }

        // let (mut pcs_addr_A_d, mut pcs_addr_B_d, mut pcs_addr_C_d) = 
        //     (c.pcs_addr_A_d, c.pcs_addr_B_d, c.pcs_addr_C_d);

        let mut batched_pcs_provers = c.batched_pcs_provers;

        // note: the openings are written to the transcript within the opening proof
        for i in 0..d {
            
            let eval_claims = vec![addr_A_openings[i], addr_B_openings[i], addr_C_openings[i]];
            let mles = vec![c.addr_A_d[i].clone(), c.addr_B_d[i].clone(), c.addr_C_d[i].clone()];

            Self::prove_batched_openings(
                eval_claims,
                mles,
                &addr_M_eval_points[i], 
                batched_pcs_provers.remove(0),
                &mut transcript
            )?;
        //     Self::prove_opening(addr_A_openings[i], c.addr_A_d[i].clone(), &addr_M_eval_points[i], pcs_addr_A_d.remove(0), &mut transcript)?;
        //     Self::prove_opening(addr_B_openings[i], c.addr_B_d[i].clone(), &addr_M_eval_points[i], pcs_addr_B_d.remove(0), &mut transcript)?;
        //     Self::prove_opening(addr_C_openings[i], c.addr_C_d[i].clone(), &addr_M_eval_points[i], pcs_addr_C_d.remove(0), &mut transcript)?;

        }

        Ok(transcript.to_verifier())
    }

    fn verify_non_interactive(
        circuit: PreprocessedCircuit<'a, F, K, MT, PCS, BatchedPCS>,
        transcript: &mut VerifierTranscript<K>,
        num_fri_queries: usize,
        witness_fri_folding_arities: Option<Vec<usize>>,
        addr_fri_folding_arities: Option<Vec<usize>>,
        encoding_scheme: &RandomFoldableCode<K>,
    ) -> Result<(), Error> {
        profile!("speedy_spartan::verify_non_interactive");
    
        let (m, n) = (circuit.m, circuit.n);  // num constraints, num witness elms + io
        let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);
        let d = circuit.d;

        let mut unaggregated_addr_poly_commitments = Vec::with_capacity(d);
        let mut lambda_powers = Vec::with_capacity(d);
        let mut aggregate_commitments = Vec::with_capacity(d);

        let num_addr_polys = 3; // TODO rm magic number
        for i in 0..d {
            let (unaggregated_commitments, aggregate_commitment, lambda_pows) = 
                BatchedPCS::read_aggregate_commitment(num_addr_polys , transcript)?;

            unaggregated_addr_poly_commitments.push(unaggregated_commitments);
            aggregate_commitments.push(aggregate_commitment);
            lambda_powers.push(lambda_pows);
        }


        // // read the commitments made to each of the d addr_A_i, addr_B_i, addr_C_i polynomials
        // let addr_A_d_commits = (0..d).map(|_| PCS::read_commitment(transcript).unwrap()).collect::<Vec<_>>();
        // let addr_B_d_commits = (0..d).map(|_| PCS::read_commitment(transcript).unwrap()).collect::<Vec<_>>();
        // let addr_C_d_commits = (0..d).map(|_| PCS::read_commitment(transcript).unwrap()).collect::<Vec<_>>();


    
        // read the witness committed to by the prover
        let witness_commit = PCS::read_commitment(transcript)?;
    
        // read sampled tau from transcript
        let tau = transcript.sample_field_vector(s);
        let eq_tau = tensor_expand(&tau);
    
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
        let e = inner_product(&eq_r, &eq_tau);
    
        // verify the zerocheck claim is consistent with the circuit wiring
        assert_eq!(c, e * ((K::ONE - vm) * (vA + vB - vC) + vm * (vA * vB - vC)));

        // Perform shout read checking for each matrix M
        let (claim, r_address, r_cycle_prime, batching_scalars) = 
            SHOUTReadCheckBatched::verify_non_interactive(s_prime, s, vA, vB, vC, transcript)?;

        // Verify openings
        let z_opening = Self::verify_opening(
            &r_address, s_prime, num_fri_queries, witness_fri_folding_arities, encoding_scheme, transcript, witness_commit)?;

        let r_address_chunks = r_address_chunks_lsb::<K>(&r_address, s_prime, d);

        // point to open for each addr_M_i poly
        let mut addr_M_eval_points = Vec::with_capacity(d);
        for i in 0..d {
            let mut eval_point = r_address_chunks[i].clone();
            eval_point.extend(&r_cycle_prime);
            addr_M_eval_points.push(eval_point);
        }

        // verify openings of each addr_M_d poly
        // note: the openings are written to the transcript within the opening proof, thesea returned and collected
        let log_n = addr_M_eval_points[0].len();
        // let (mut addr_A_d_openings, mut addr_B_d_openings, mut addr_C_d_openings) = 
        //     (Vec::with_capacity(d), Vec::with_capacity(d), Vec::with_capacity(d));
        let mut addr_M_openings = Vec::with_capacity(d);
        for i in 0..d {
            addr_M_openings.push(Self::verify_batched_opening(
                &addr_M_eval_points[i],
                log_n,
                num_addr_polys,
                num_fri_queries,
                encoding_scheme.log_rate,
                addr_fri_folding_arities.clone(),
                encoding_scheme,
                transcript,
                &unaggregated_addr_poly_commitments[i],
                aggregate_commitments[i],
                lambda_powers[i].clone(),
            ).unwrap());
            // addr_A_d_openings.push(Self::verify_opening(
            //     &addr_M_eval_points[i], log_n, num_fri_queries, addr_fri_folding_arities.clone(), encoding_scheme, transcript, addr_A_d_commits[i])?);
            // addr_B_d_openings.push(Self::verify_opening(
            //     &addr_M_eval_points[i], log_n, num_fri_queries, addr_fri_folding_arities.clone(), encoding_scheme, transcript, addr_B_d_commits[i])?);
            // addr_C_d_openings.push(Self::verify_opening(
            //     &addr_M_eval_points[i], log_n, num_fri_queries, addr_fri_folding_arities.clone(), encoding_scheme, transcript, addr_C_d_commits[i])?);
        
        
        }

        // compute the products of each addr_M_d within the argument
        let addr_A_openings_product = (0..d).fold(K::ONE, |acc, i| acc * addr_M_openings[i][0]);
        let addr_B_openings_product = (0..d).fold(K::ONE, |acc, i| acc * addr_M_openings[i][1]);
        let addr_C_openings_product = (0..d).fold(K::ONE, |acc, i| acc * addr_M_openings[i][2]);

        let eq_r_at_r_cycle = eq_r_eval(&r_cycle, &r_cycle_prime);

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