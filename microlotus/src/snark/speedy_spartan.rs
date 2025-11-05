use crate::{
    field::{Field, extension_field::ExtensionField},
    sumcheck::sumcheck::check_round_msg_consistency_quartic,
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::{Error, tensor_expand, fold_mle_low_to_high, inner_product, lerp}},
    iopp::{merkle_tree::{MerkleTree, KeccakDigest}, random_foldable_code::RandomFoldableCode},
    snark::{shout_batched::SHOUTReadCheckBatched, preprocessor::PreprocessedCircuit},
    pcs::pcs::PCSProver,
    profile,
};

/// SpeedySpartan SNARK prover trait
#[allow(non_snake_case)]
pub trait SpeedySpartanProver<'a, F, K, MT, PCS> 
where 
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<'a, K, MT>,
{
    fn commit(
        witness: Vec<K>,
        inv_log_rate: usize,
        random_foldable_code: &'a RandomFoldableCode<K>,
        transcript: &mut ProverTranscript<K>,
        num_fri_queries: usize,
    ) -> Self; 

    fn prove_opening( 
        eval_claim: K,
        mle: Vec<K>, 
        eval_point: &Vec<K>,
        pcs_prover: PCS,
        transcript: &mut ProverTranscript<K>,
    ) -> Result<(), Error>;

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_opening(
        eval_point: &Vec<K>,
        log_n: usize,
        num_fri_queries: usize,
        encoding_scheme: &RandomFoldableCode<K>,
        transcript: &mut VerifierTranscript<K>,
        commitment: KeccakDigest
    ) -> Result<K, Error>;

    fn zerocheck_round_message(z_A: &[K], z_B: &[K], z_C: &[K], q_m: &[K], eq_tau: &[K]) -> Vec<K> {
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
    
    // #[allow(non_snake_case)]
    // fn prove_non_interactive(
    //     preprocessed_circuit: PreprocessedCircuit<'a, F, K, MT, PCS>,
    //     witness: &Vec<K>,
    //     pcs_witness: PCS,
    // ) -> Result<VerifierTranscript<K>, Error> {
    //     profile!("SpeedySpartanProver::prove_non_interactive");

    //     let mut transcript = preprocessed_circuit.transcript;

    //     let (A, B, C) = (preprocessed_circuit.A, preprocessed_circuit.B, preprocessed_circuit.C);
    //     let pcs_A = preprocessed_circuit.pcs_addr_A;
    //     let pcs_B = preprocessed_circuit.pcs_addr_B;
    //     let pcs_C = preprocessed_circuit.pcs_addr_C;

    //     let (m, n) = (A.len(), A[0].len()); // num constraints, num witness elms + io
    //     let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);

    //     // verifier samples tau challenge for circuit satisfiability zerocheck
    //     let tau = transcript.sample_field_vector(s);

    //     // zA, zB, zC are virtual mles representing the matrix vector products Az, Bz, Cz
    //     let mut zA = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + A[i][j] * witness[j])).collect::<Vec<K>>();
    //     let mut zB = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + B[i][j] * witness[j])).collect::<Vec<K>>();
    //     let mut zC = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + C[i][j] * witness[j])).collect::<Vec<K>>();

    //     let mut eq_tau_fold = tensor_expand(&tau);
    //     let mut q_m_fold = preprocessed_circuit.q_m;

    //     // Invoking the zerocheck protocol on f(x) eq_tau(x) = c demonstrates that the circuit is valid at every gate. 
    //     let mut r = Vec::with_capacity(s);
    //     let mut claim = K::ZERO;
    //     for i in 0..s {
    //         // compute the round message and write to transcript
    //         let g = Self::zerocheck_round_message(&zA, &zB, &zC, &q_m_fold, &eq_tau_fold);
    //         transcript.write_field_vec(&g);
            
    //         // sample challenge
    //         r.push(transcript.sample_field_vector(1)[0]);

    //         // check round message consistency and set the expected claim for the next round
    //         claim = check_round_msg_consistency_quartic(&g, claim, r[i]);

    //         // fold each mle
    //         fold_mle_low_to_high(&mut zA, r[i]);
    //         fold_mle_low_to_high(&mut zB, r[i]);
    //         fold_mle_low_to_high(&mut zC, r[i]);
    //         fold_mle_low_to_high(&mut q_m_fold, r[i]);
    //         fold_mle_low_to_high(&mut eq_tau_fold, r[i]);
    //     }

    //     // write vA, vB, vC to transcript
    //     transcript.write_field_elm(zA[0]); // vA <- ~zA(r)
    //     transcript.write_field_elm(zB[0]); // vB <- ~zB(r)
    //     transcript.write_field_elm(zC[0]); // vC <- ~zC(r)

    //     let (addr_A, addr_B, addr_C) = (
    //         preprocessed_circuit.addr_A, preprocessed_circuit.addr_B, preprocessed_circuit.addr_C);

    //     // Next, engage in SHOUT protocol for read checking
    //     let shout_batched = SHOUTReadCheckBatched::new(
    //         addr_A.clone(), addr_B.clone(), addr_C.clone(), s_prime, s, witness.clone(), zA[0], zB[0], zC[0], r
    //     );

    //     let (
    //         r_address, 
    //         r_cycle, 
    //         addr_A_at_r_address_cycle, 
    //         addr_B_at_r_address_cycle, 
    //         addr_C_at_r_address_cycle, 
    //         witness_at_r_address
    //     ) = shout_batched.prove_non_interactive(&mut transcript)?;
        
    //     let mut r_addr_cycle = r_address.clone();
    //     r_addr_cycle.extend(r_cycle.clone());

    //     // TODO can the addr_M openings somehow be batched?
    //     Self::prove_opening(addr_A_at_r_address_cycle, addr_A, &r_addr_cycle, pcs_A, &mut transcript)?;
    //     Self::prove_opening(addr_B_at_r_address_cycle, addr_B, &r_addr_cycle, pcs_B, &mut transcript)?;
    //     Self::prove_opening(addr_C_at_r_address_cycle, addr_C, &r_addr_cycle, pcs_C, &mut transcript)?;
    //     Self::prove_opening(witness_at_r_address, witness.to_vec(), &r_address, pcs_witness, &mut transcript)?;

    //     Ok(transcript.to_verifier())
    // }


    #[allow(non_snake_case)]
    fn prove_non_interactive(
        c: PreprocessedCircuit<'a, F, K, MT, PCS>,
        witness: &Vec<K>,
        pcs_witness: PCS,
    ) -> Result<VerifierTranscript<K>, Error> {
        profile!("SpeedySpartanProver::prove_non_interactive");

        // retrieve parameters from preprocessed circuit
        let mut transcript = c.transcript;
        let (addr_A, addr_B, addr_C, mut q_m) = (c.addr_A, c.addr_B, c.addr_C, c.q_m);
        let (m, n, d) = (c.m, c.n, c.d); // num constraints, num witness elms + io
        let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);

        // zA, zB, zC are virtual mles representing the matrix vector products Az, Bz, Cz
        let mut zA = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + addr_A[i*n + j] * witness[j])).collect::<Vec<K>>();
        let mut zB = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + addr_B[i*n + j] * witness[j])).collect::<Vec<K>>();
        let mut zC = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + addr_C[i*n + j] * witness[j])).collect::<Vec<K>>();

        // verifier samples tau challenge for circuit satisfiability zerocheck
        let tau = transcript.sample_field_vector(s);
        let mut eq_tau = tensor_expand(&tau);

        // Invoking the zerocheck protocol on f(x) eq_tau(x) = c demonstrates that the circuit is valid at every gate. 
        let mut r = Vec::with_capacity(s);
        let mut claim = K::ZERO;
        for i in 0..s {
            // compute the round message and write to transcript
            let g = Self::zerocheck_round_message(&zA, &zB, &zC, &q_m, &eq_tau);
            transcript.write_field_vec(&g);
            
            // sample challenge
            r.push(transcript.sample_field_vector(1)[0]);

            // check round message consistency and set the expected claim for the next round
            claim = check_round_msg_consistency_quartic(&g, claim, r[i]);

            // fold each mle
            fold_mle_low_to_high(&mut zA, r[i]);
            fold_mle_low_to_high(&mut zB, r[i]);
            fold_mle_low_to_high(&mut zC, r[i]);
            fold_mle_low_to_high(&mut q_m, r[i]);
            fold_mle_low_to_high(&mut eq_tau, r[i]);
        }

        // write vA, vB, vC to transcript
        transcript.write_field_elm(zA[0]); // vA <- ~zA(r)
        transcript.write_field_elm(zB[0]); // vB <- ~zB(r)
        transcript.write_field_elm(zC[0]); // vC <- ~zC(r)

        // Next, engage in SHOUT protocol for read checking
        let shout_batched = SHOUTReadCheckBatched::new(
            addr_A.clone(), addr_B.clone(), addr_C.clone(), s_prime, s, witness.clone(), zA[0], zB[0], zC[0], r
        );

        // addr polynomials opened at (r_addr, r_cycle), witness opened at r_addr
        let (r_address, r_cycle, addr_A_opening, addr_B_opening, addr_C_opening, witness_opening) = 
            shout_batched.prove_non_interactive(&mut transcript)?;

        transcript.write_field_elm(addr_A_opening);
        transcript.write_field_elm(addr_B_opening);
        transcript.write_field_elm(addr_C_opening);
        
        // prove openings
        Self::prove_opening(witness_opening, witness.to_vec(), &r_address, pcs_witness, &mut transcript)?;

        let r_address_chunks = r_address_chunks_lsb::<K>(&r_address, s_prime, d);

        // point to open for each addr_M_i poly
        let mut addr_M_eval_points = Vec::with_capacity(d);
        for i in 0..d {
            // concat r_cycle first, then the i-th r_address chunk (cycle-first ordering)
            let mut eval_point = r_cycle.clone();
            eval_point.extend(&r_address_chunks[i]);
            addr_M_eval_points.push(eval_point);
        }

        // TODO at some point replace this with something more succinct, if possible in the sumcheck computation
        let eq_r_addr_i_cycle = (0..d).map(|i| tensor_expand(&addr_M_eval_points[i])).collect::<Vec<_>>();
        let addr_A_d_openings = (0..d).map(|i| inner_product(&eq_r_addr_i_cycle[i], &c.addr_A_d[i])).collect::<Vec<_>>();
        let addr_B_d_openings = (0..d).map(|i| inner_product(&eq_r_addr_i_cycle[i], &c.addr_B_d[i])).collect::<Vec<_>>();
        let addr_C_d_openings = (0..d).map(|i| inner_product(&eq_r_addr_i_cycle[i], &c.addr_C_d[i])).collect::<Vec<_>>();
        
        // validate_addr_opening_general_d(addr_A_opening, &c.addr_A_d, &r_cycle, &r_address, m, s_prime, d);
        // validate_addr_opening_general_d(addr_B_opening, &c.addr_B_d, &r_cycle, &r_address, m, s_prime, d);
        // validate_addr_opening_general_d(addr_C_opening, &c.addr_C_d, &r_cycle, &r_address, m, s_prime, d);

        // for i in 0..d {
        //     Self::prove_opening(addr_A_d_openings[i], c.addr_A_d[i].clone(), &addr_M_eval_points[i], c.pcs_addr_A_d[i].clone(), &mut transcript)?;
        //     Self::prove_opening(addr_B_d_openings[i], c.addr_B_d[i].clone(), &addr_M_eval_points[i], c.pcs_addr_B_d[i].clone(), &mut transcript)?;
        //     Self::prove_opening(addr_C_d_openings[i], c.addr_C_d[i].clone(), &addr_M_eval_points[i], c.pcs_addr_C_d[i].clone(), &mut transcript)?;
        // }

        Ok(transcript.to_verifier())
    }

    // #[allow(non_snake_case)]
    // fn verify_non_interactive(
    //     preprocessed_circuit: PreprocessedCircuit<'a, F, K, MT, PCS>,
    //     transcript: &mut VerifierTranscript<K>,
    //     num_fri_queries: usize,
    //     encoding_scheme: &RandomFoldableCode<K>,
    // ) -> Result<(), Error> {
    //     profile!("speedy_spartan::verify_non_interactive");
    
    //     let (m, n) = (preprocessed_circuit.A.len(), preprocessed_circuit.A[0].len());  // num constraints, num witness elms + io
    //     let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);
    
    //     // read the commitments made during the preprocessing phase
    //     let addr_A_commit = PCS::read_commitment(transcript)?;
    //     let addr_B_commit = PCS::read_commitment(transcript)?;
    //     let addr_C_commit = PCS::read_commitment(transcript)?;

    //     // read the witness committed to by the prover
    //     let witness_commit = PCS::read_commitment(transcript)?;
    
    //     // read sampled tau from transcript
    //     let tau = transcript.sample_field_vector(s);
    //     let eq_tau = tensor_expand(&tau);
    
    //     // retrieve round msgs and challenges from transcript for initial sumcheck
    //     let mut r = Vec::with_capacity(s);
    
    //     // verify the zerocheck proof from the transcript
    //     let mut c = K::ZERO;
    //     for i in 0..s {
    //         let round_msg = transcript.read_field_vec();
    //         r.push(transcript.sample_field_vector(1)[0]);
    //         c = check_round_msg_consistency_quartic(&round_msg, c, r[i]);
    //     }
    
    //     // read vA, vB, vC from transcript
    //     let vA = transcript.read_field_elm();
    //     let vB = transcript.read_field_elm();
    //     let vC = transcript.read_field_elm();
    
    //     // query the q wiring polynomials and eq_tau at r
    //     let eq_r = tensor_expand(&r);
    //     let vm = inner_product(&eq_r, &preprocessed_circuit.q_m);
    //     let e = inner_product(&eq_r, &eq_tau);
    
    //     // verify the zerocheck claim is consistent with the circuit wiring
    //     assert_eq!(c, e * ((K::ONE - vm) * (vA + vB - vC) + vm * (vA * vB - vC)));

    //     // Perform shout read checking for each matrix M
    //     let (claim, r_address, r_cycle, batching_scalars) = 
    //         SHOUTReadCheckBatched::verify_non_interactive(s_prime, s, vA, vB, vC, transcript)?;

    //     let mut r_cycle_address = r_address.clone();
    //     r_cycle_address.extend(&r_cycle);

    //     // Verify the openings for each matrix M
    //     let addr_A_opening = Self::verify_opening(
    //         &r_cycle_address, s + s_prime, num_fri_queries, encoding_scheme, transcript, addr_A_commit)?;
    //     let addr_B_opening = Self::verify_opening(
    //         &r_cycle_address, s + s_prime, num_fri_queries, encoding_scheme, transcript, addr_B_commit)?;
    //     let addr_C_opening = Self::verify_opening(
    //         &r_cycle_address, s + s_prime, num_fri_queries, encoding_scheme, transcript, addr_C_commit)?;
    //     let z_opening = Self::verify_opening(
    //         &r_address, s_prime, num_fri_queries, encoding_scheme, transcript, witness_commit)?;

    //     let eq_r_cycle = tensor_expand(&r_cycle);
    //     let eq_r_at_r_cycle = inner_product(&eq_r, &eq_r_cycle);
        
    //     assert_eq!(
    //         claim, 
    //         eq_r_at_r_cycle * (
    //             batching_scalars[0] * addr_A_opening +
    //             batching_scalars[1] * addr_B_opening +
    //             batching_scalars[2] * addr_C_opening
    //         ) * z_opening
    //     );
    
    //     Ok(())
    // }


    #[allow(non_snake_case)]
    fn verify_non_interactive(
        circuit: PreprocessedCircuit<'a, F, K, MT, PCS>,
        transcript: &mut VerifierTranscript<K>,
        num_fri_queries: usize,
        encoding_scheme: &RandomFoldableCode<K>,
    ) -> Result<(), Error> {
        profile!("speedy_spartan::verify_non_interactive");
    
        let (m, n) = (circuit.m, circuit.n);  // num constraints, num witness elms + io
        let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);
        let d = circuit.d;

        // read the commitments made to each of the d addr_A_i, addr_B_i, addr_C_i polynomials
        let addr_A_d_commits = (0..d).map(|_| PCS::read_commitment(transcript).unwrap()).collect::<Vec<_>>();
        let addr_B_d_commits = (0..d).map(|_| PCS::read_commitment(transcript).unwrap()).collect::<Vec<_>>();
        let addr_C_d_commits = (0..d).map(|_| PCS::read_commitment(transcript).unwrap()).collect::<Vec<_>>();
    
        // read the witness committed to by the prover
        let witness_commit = PCS::read_commitment(transcript)?;
    
        // read sampled tau from transcript
        let tau = transcript.sample_field_vector(s);
        let eq_tau = tensor_expand(&tau);
    
        // retrieve round msgs and challenges from transcript for initial sumcheck
        let mut r = Vec::with_capacity(s);
    
        // verify the zerocheck proof from the transcript
        let mut c = K::ZERO;
        for i in 0..s {
            let round_msg = transcript.read_field_vec();
            r.push(transcript.sample_field_vector(1)[0]);
            c = check_round_msg_consistency_quartic(&round_msg, c, r[i]);
        }
    
        // read vA, vB, vC from transcript
        let vA = transcript.read_field_elm();
        let vB = transcript.read_field_elm();
        let vC = transcript.read_field_elm();
    
        // query the q wiring polynomials and eq_tau at r
        let eq_r = tensor_expand(&r);
        let vm = inner_product(&eq_r, &circuit.q_m);
        let e = inner_product(&eq_r, &eq_tau);
    
        // verify the zerocheck claim is consistent with the circuit wiring
        assert_eq!(c, e * ((K::ONE - vm) * (vA + vB - vC) + vm * (vA * vB - vC)));

        // Perform shout read checking for each matrix M
        let (claim, r_address, r_cycle, batching_scalars) = 
            SHOUTReadCheckBatched::verify_non_interactive(s_prime, s, vA, vB, vC, transcript)?;


        // TODO these need to be associated with the addr_M_d openings
        let addr_A_opening_transcript = transcript.read_field_elm();
        let addr_B_opening_transcript = transcript.read_field_elm();
        let addr_C_opening_transcript = transcript.read_field_elm();

        let mut r_cycle_address = r_address.clone();
        r_cycle_address.extend(&r_cycle);

        // Verify openings
        let z_opening = Self::verify_opening(
            &r_address, s_prime, num_fri_queries, encoding_scheme, transcript, witness_commit)?;

        let r_address_chunks = r_address_chunks_lsb::<K>(&r_address, s_prime, d);

        // point to open for each addr_M_i poly
        let mut addr_M_eval_points = Vec::with_capacity(d);
        for i in 0..d {
            // concat r_cycle first, then the i-th r_address chunk (cycle-first ordering)
            let mut eval_point = r_cycle.clone();
            eval_point.extend(&r_address_chunks[i]);
            addr_M_eval_points.push(eval_point);
        }

        // // ! this may need to be a sumcheck?
        // validate_addr_opening_general_d(addr_A_opening_transcript, &circuit.addr_A_d, &r_cycle, &r_address, m, s_prime, d);
        // validate_addr_opening_general_d(addr_B_opening_transcript, &circuit.addr_B_d, &r_cycle, &r_address, m, s_prime, d);
        // validate_addr_opening_general_d(addr_C_opening_transcript, &circuit.addr_C_d, &r_cycle, &r_address, m, s_prime, d);

        // let mut addr_A_d_openings = Vec::with_capacity(d);
        // let mut addr_B_d_openings = Vec::with_capacity(d);
        // let mut addr_C_d_openings = Vec::with_capacity(d);

        // let log_n = addr_M_eval_points[0].len();
        // for i in 0..d {
        //     addr_A_d_openings.push(Self::verify_opening(
        //         &addr_M_eval_points[i], log_n, num_fri_queries, encoding_scheme_address, transcript, addr_A_d_commits[i])?);
        //     addr_B_d_openings.push(Self::verify_opening(
        //         &addr_M_eval_points[i], log_n, num_fri_queries, encoding_scheme_address, transcript, addr_B_d_commits[i])?);
        //     addr_C_d_openings.push(Self::verify_opening(
        //         &addr_M_eval_points[i], log_n, num_fri_queries, encoding_scheme_address, transcript, addr_C_d_commits[i])?);
        // }

        // // TODO: there needs to be a check here that the above openings are related to the 
        // // TODO: values that came from the transcript
        
        // let eq_r_at_r_cycle = inner_product(&eq_r, &tensor_expand(&r_cycle));
        // assert_eq!(
        //     claim, 
        //     eq_r_at_r_cycle * (
        //         batching_scalars[0] * addr_A_opening_transcript + 
        //         batching_scalars[1] * addr_B_opening_transcript + 
        //         batching_scalars[2] * addr_C_opening_transcript
        //     ) * z_opening);

        Ok(())
    }
}



// split r_address into d chunks aligned with shout sumcheck access pattern
pub fn r_address_chunks_lsb<F: Field>(r_address: &[F], log_k: usize, d: usize) -> Vec<Vec<F>> {
    debug_assert_eq!(r_address.len(), log_k);
    debug_assert!(log_k % d == 0);
    r_address.chunks(log_k / d).rev().map(|chunk| chunk.to_vec()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        core::utils::{tensor_expand, inner_product, fold_mle_low_to_high, flatten_matrix},
        snark::{shout::SHOUTReadCheck, speedy_spartan_basefold::SpeedySpartanBasefold},
        compiler::{circuit::example_circuit_log_k_4_valid},
        sumcheck::sumcheck::check_round_msg_consistency_quadratic,
        iopp::merkle_tree::MerkleTreeKeccak,
        pcs::basefold::Basefold,
        pcs::ring_switching::{lift_subfield_matrix_elements, lift_unpacked_mle_coeffs},
    };

    type F = FermatPrimeField;
    type K = FermatTower<F>;
    type MT = MerkleTreeKeccak;

    #[test]
    fn test_speedy_spartan_circuit_algebra() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_circuit_log_k_4_valid::<F, K>();

        // preprocessing results
        let (A, B, C) = (
            lift_subfield_matrix_elements(&circuit.A), 
            lift_subfield_matrix_elements(&circuit.B), 
            lift_subfield_matrix_elements(&circuit.C)
        );
        let q_m = lift_unpacked_mle_coeffs(&circuit.q_m);

        let (addr_A, addr_B, addr_C) = (flatten_matrix(&A), flatten_matrix(&B), flatten_matrix(&C));

        let (m, n) = (A.len(), A[0].len()); // num constraints, num witness elms + io
        assert!(m.is_power_of_two());
        assert!(n.is_power_of_two());
        let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);

        // The prover purports a witness/lookup table satisfying the circuit
        let witness = lift_unpacked_mle_coeffs(&circuit.z);

        // The verifier samples \tau, and sends to the prover
        let tau = (0..s).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_tau = tensor_expand(&tau);

        // virtual polynomials zA, zB, zC are the mle of Az, Bz, Cz
        let zA = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + A[i][j] * witness[j])).collect::<Vec<K>>();
        let zB = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + B[i][j] * witness[j])).collect::<Vec<K>>();
        let zC = (0..m).map(|i| (0..n).fold(K::ZERO, |acc, j| acc + C[i][j] * witness[j])).collect::<Vec<K>>();
            
        // sumcheck challenges
        let r = (0..s).map(|_| K::random(&mut rng)).collect::<Vec<K>>();
        let eq_r = tensor_expand(&r); 

        // manually check the zerocheck claim for circuit satisfiability is actually zero across the domain
        let mut claim = K::ZERO;
        for x in 0..(1 << s) {
            claim += eq_tau[x] * ((K::ONE - q_m[x]) * (zA[x] + zB[x] - zC[x]) + q_m[x] * (zA[x] * zB[x] - zC[x]));
        }
        assert_eq!(claim, K::ZERO);

        let (mut zA_fold, mut zB_fold, mut zC_fold) = (zA.clone(), zB.clone(), zC.clone());
        let mut q_m_fold = q_m.clone();
        let mut eq_tau_fold = eq_tau.clone();

        for i in 0..s {
            let g = SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>>::zerocheck_round_message(&zA_fold, &zB_fold, &zC_fold, &q_m_fold, &eq_tau_fold);
            claim = check_round_msg_consistency_quartic(&g, claim, r[i]);

            fold_mle_low_to_high(&mut zA_fold, r[i]);
            fold_mle_low_to_high(&mut zB_fold, r[i]);
            fold_mle_low_to_high(&mut zC_fold, r[i]);
            fold_mle_low_to_high(&mut q_m_fold, r[i]);
            fold_mle_low_to_high(&mut eq_tau_fold, r[i]);
        }

        // prover sends vA <- ~zA(r), vB <- ~zB(r), vC <- ~zC(r)
        let vA = inner_product(&eq_r, &zA);
        let vB = inner_product(&eq_r, &zB);
        let vC = inner_product(&eq_r, &zC);

        // verifier computes vl <- ~q_l(r), vr <- ~q_r(r), vo <- ~q_o(r), vm <- ~q_m(r), vc <- ~q_c(r)
        // and checks that c = e (vl * vA + vr * vB + vo * vC + vm * vA * vB + vc)
        // where e = eq(r, \tau)
        let vm = inner_product(&eq_r, &q_m);
        let e = inner_product(&eq_r, &eq_tau);

        // c is the final sumcheck claim, f(r) * eq(r, \tau)
        let c = eq_tau_fold[0] * (
            (K::ONE - q_m_fold[0]) * (zA_fold[0] + zB_fold[0] - zC_fold[0]) + q_m_fold[0] * (zA_fold[0] * zB_fold[0] - zC_fold[0])
        );

        assert_eq!(c, e * ((K::ONE - vm) * (vA + vB - vC) + vm * (vA * vB - vC)));

        // Test that the algebra for SHOUT sumcheck vM = eq(r, j) * addr_M(k, j) * z(k) for M in {A,B,C}
        let (mut rhsA, mut rhsB, mut rhsC) = (K::ZERO, K::ZERO, K::ZERO);
        for j in 0..m {
            for k in 0..n {
                rhsA += eq_r[j] * addr_A[j*n + k] * witness[k];
                rhsB += eq_r[j] * addr_B[j*n + k] * witness[k];
                rhsC += eq_r[j] * addr_C[j*n + k] * witness[k];
            }
        }
        assert_eq!(vA, rhsA);
        assert_eq!(vB, rhsB);
        assert_eq!(vC, rhsC);

        let mut witness_fold = witness.clone();
        let mut addr_A_fold = addr_A.clone();
        let mut eq_r_fold = eq_r.clone();
        let r_address: Vec<K> = (0..s_prime).map(|_| K::random(&mut rng)).collect();
        let r_cycle: Vec<K> = (0..s).map(|_| K::random(&mut rng)).collect();

        // first log(K) rounds
        let mut claim_A = vA;
        for i in 0..s_prime {
            let g = SHOUTReadCheck::round_message_k_variables(&eq_r_fold, &addr_A_fold, &witness_fold);
            claim_A = check_round_msg_consistency_quadratic(&g, claim_A, r_address[i]);

            fold_mle_low_to_high(&mut witness_fold, r_address[i]);
            fold_mle_low_to_high(&mut addr_A_fold, r_address[i]);
        }

        // after the first log(K) rounds, the lookup table should be folded completely
        // the addr_A polynomial should be half the vars and should match the eq
        assert_eq!(witness_fold.len(), 1);
        assert_eq!(addr_A_fold.len(), 1 << s_prime);
        assert_eq!(eq_r.len(), addr_A_fold.len());

        for i in 0..s {
            let g = SHOUTReadCheck::round_message_j_variables(&eq_r_fold, &addr_A_fold, &witness_fold);
            claim_A = check_round_msg_consistency_quadratic(&g, claim_A, r_cycle[i]);

            fold_mle_low_to_high(&mut eq_r_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut addr_A_fold, r_cycle[i]);
        }

        // everything has been folded completely
        assert_eq!(eq_r_fold.len(), 1);     // eq_r(r_cycle)
        assert_eq!(addr_A_fold.len(), 1);   // addr_A(r_address, r_cycle)
        assert_eq!(witness_fold.len(), 1);  // lookup_table(r_address)

        let eq_r_cycle = tensor_expand(&r_cycle);
        let eq_r_address = tensor_expand(&r_address);

        let mut r_cycle_concat_r_address = r_address.clone();
        r_cycle_concat_r_address.extend(&r_cycle);

        let eq_r_concat_r_cycle_r_address = tensor_expand(&r_cycle_concat_r_address);

        let eq_r_at_r_cycle  = inner_product(&eq_r, &eq_r_cycle); //eq_r_fold[0];
        let addr_A_at_r_address_r_cycle = inner_product(&addr_A, &eq_r_concat_r_cycle_r_address);
        let lookup_table_at_r_address = inner_product(&witness, &eq_r_address);

        let true_final_claim = eq_r_at_r_cycle * addr_A_at_r_address_r_cycle * lookup_table_at_r_address;

        let final_claim = eq_r_fold[0] * addr_A_fold[0] * witness_fold[0];
        assert_eq!(claim_A, final_claim);
        assert_eq!(final_claim, true_final_claim);
    }
}