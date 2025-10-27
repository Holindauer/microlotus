use crate::{
    field::{Field, extension_field::ExtensionField},
    sumcheck::sumcheck::check_round_msg_consistency_quartic,
    core::{transcript::{ProverTranscript, VerifierTranscript}, utils::{Error, tensor_expand, fold_mle_low_to_high, inner_product, lerp}},
    iopp::{merkle_tree::{MerkleTree, KeccakDigest}, random_foldable_code::RandomFoldableCode},
    snark::{shout_batched::SHOUTReadCheckBatched, preprocessor::PreprocessedCircuit, shout::r_address_chunks_lsb},
    pcs::pcs::PCSProver,
    profile,
};
use crate::sumcheck::sumcheck::check_round_msg_consistency_quadratic;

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

    /// The polynomial f(x) =  q_l(x) * z_A(x) + q_r(x) * z_B(x) + q_o(x) * z_C(x) + q_m(x) * z_A(x) * z_B(x) + q_c(x)
    /// is degree <= 3 in each variable due to the multiplication gate, which multiplies 3 multilinears q_m * z_A * z_B
    /// This means to uniquely define the sumcheck round message, the prover needs to send at least 4 coefficients 
    /// to the verifier. However, since this is a zerocheck, the entire product is multiplied by eq_tau(x), resulting
    /// in the overall degree being quartic, requiring 5 coefficients.
    /// 
    /// The univariate round message g, cannot be the pointwise product of mle coefficients, because the combination
    /// is only linear in terms of each multiplicative term. To avoid cross product shenanigans, we need to multiply
    /// intenral to the round message computation at each pair, then create the linear combination of terms.
    ///
    /// The round message polynomial is returned as a vector univariate lagrange coefficients
    /// 
    /// currently set up for low to high folding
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

        let eq_r = tensor_expand(&r);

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
        
        validate_addr_opening_general_d(addr_A_opening, &c.addr_A_d, &witness, &eq_r, &r_cycle, &r_address, m, s_prime, d);
        validate_addr_opening_general_d(addr_B_opening, &c.addr_B_d, &witness, &eq_r, &r_cycle, &r_address, m, s_prime, d);
        validate_addr_opening_general_d(addr_C_opening, &c.addr_C_d, &witness, &eq_r, &r_cycle, &r_address, m, s_prime, d);

        for i in 0..d {
            Self::prove_opening(addr_A_d_openings[i], c.addr_A_d[i].clone(), &addr_M_eval_points[i], c.pcs_addr_A_d[i].clone(), &mut transcript)?;
            Self::prove_opening(addr_B_d_openings[i], c.addr_B_d[i].clone(), &addr_M_eval_points[i], c.pcs_addr_B_d[i].clone(), &mut transcript)?;
            Self::prove_opening(addr_C_d_openings[i], c.addr_C_d[i].clone(), &addr_M_eval_points[i], c.pcs_addr_C_d[i].clone(), &mut transcript)?;
        }

        // Note: We verify the SHOUT opening locally using the correct sum-of-products formula.
        // The verifier will also check the relationship between individual d-dimensional openings and combined openings.

        Ok(transcript.to_verifier())
    }

    #[allow(non_snake_case)]
    fn verify_non_interactive_arithmetic(
        circuit: PreprocessedCircuit<'a, F, K, MT, PCS>,
        transcript: &mut VerifierTranscript<K>,
        num_fri_queries: usize,
        encoding_scheme_witness: &RandomFoldableCode<K>,
        encoding_scheme_address: &RandomFoldableCode<K>,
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
            &r_address, s_prime, num_fri_queries, encoding_scheme_witness, transcript, witness_commit)?;

        let r_address_chunks = r_address_chunks_lsb::<K>(&r_address, s_prime, d);

        // point to open for each addr_M_i poly
        let mut addr_M_eval_points = Vec::with_capacity(d);
        for i in 0..d {
            // concat r_cycle first, then the i-th r_address chunk (cycle-first ordering)
            let mut eval_point = r_cycle.clone();
            eval_point.extend(&r_address_chunks[i]);
            addr_M_eval_points.push(eval_point);
        }

        let mut addr_A_d_openings = Vec::with_capacity(d);
        let mut addr_B_d_openings = Vec::with_capacity(d);
        let mut addr_C_d_openings = Vec::with_capacity(d);

        let log_n = addr_M_eval_points[0].len();
        for i in 0..d {
            addr_A_d_openings.push(Self::verify_opening(
                &addr_M_eval_points[i], log_n, num_fri_queries, encoding_scheme_address, transcript, addr_A_d_commits[i])?);
            addr_B_d_openings.push(Self::verify_opening(
                &addr_M_eval_points[i], log_n, num_fri_queries, encoding_scheme_address, transcript, addr_B_d_commits[i])?);
            addr_C_d_openings.push(Self::verify_opening(
                &addr_M_eval_points[i], log_n, num_fri_queries, encoding_scheme_address, transcript, addr_C_d_commits[i])?);
        }

        // TODO: there needs to be a check here that the above openings are related to the 
        // TODO: values that came from the transcript
        
        let eq_r_at_r_cycle = inner_product(&eq_r, &tensor_expand(&r_cycle));
        assert_eq!(
            claim, 
            eq_r_at_r_cycle * (
                batching_scalars[0] * addr_A_opening_transcript + 
                batching_scalars[1] * addr_B_opening_transcript + 
                batching_scalars[2] * addr_C_opening_transcript
            ) * z_opening);

        Ok(())
    }
}

fn validate_addr_opening_general_d<F: Field>(
    addr_opening_claim: F,           // SHOUT's addr_M_opening for one M
    addr_M_d: &Vec<Vec<F>>,          // d chunks of addr_M, flattened row-wise
    tilde_val: &Vec<F>,              // witness/lookup table (not used for this local check)
    eq_r: &Vec<F>,                   // eq_r over cycle vars (from zerocheck) -- not used here
    r_cycle: &Vec<F>,                // cycle challenges (length s)
    r_address: &Vec<F>,              // address challenges (length s')
    t_rows: usize,                   // m = number of constraint rows = 2^s
    log_k: usize,                    // s' = log K
    d: usize                         // number of chunks
){
    let eq_r_cycle = tensor_expand(&r_cycle);
    assert_eq!(eq_r_cycle.len(), t_rows);

    // Split r_address into d chunks (LSB order)
    let r_address_chunks = r_address_chunks_lsb::<F>(r_address, log_k, d);

    let m_radix = 1 << (log_k / d);

    // addr_open(r_addr, r_cycle) = Σ_j eq_{r_cycle}(j) * Π_i <addr_{M,i}(·, j), eq_{r_addr_i}>
    let mut addr_open = F::ZERO;
    for j_idx in 0..t_rows {
        let mut row_prod = F::ONE;

        for i in 0..d {
            let row = &addr_M_d[i][j_idx * m_radix .. (j_idx + 1) * m_radix];

            // <row(·), eq_{r_addr_i}>
            let ip = (0..m_radix).fold(F::ZERO, |acc, u| {
                let w = r_address_chunks[i].iter().enumerate().fold(F::ONE, |wacc, (b, &rb)| {
                    let bit = ((u >> b) & 1) == 1; // lsb first
                    wacc * if bit { rb } else { F::ONE - rb }
                });
                acc + row[u] * w
            });

            row_prod = row_prod * ip;
        }

        addr_open = addr_open + eq_r_cycle[j_idx] * row_prod;
    }

    // Local check: just the addr_open component (no z(r_addr), no eq_r(r_cycle))
    assert_eq!(addr_opening_claim, addr_open);
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        core::utils::{tensor_expand, inner_product, fold_mle_low_to_high, flatten_matrix},
        snark::{shout::SHOUTReadCheck, speedy_spartan_basefold::SpeedySpartanBasefold, circuit::example_circuit_valid},
        sumcheck::sumcheck::check_round_msg_consistency_quadratic,
        iopp::merkle_tree::MerkleTreeKeccak,
        pcs::basefold::Basefold,
    };

    type F = FermatPrimeField;
    type K = FermatTower<F>;
    type MT = MerkleTreeKeccak;

    #[test]
    fn test_speedy_spartan_arithmetic_circuit_algebra() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_circuit_valid::<K>();

        // preprocessing results
        let (A, B, C) = (circuit.A, circuit.B, circuit.C);
        let q_m = circuit.q_m;

        let (addr_A, addr_B, addr_C) = (flatten_matrix(&A), flatten_matrix(&B), flatten_matrix(&C));

        let (m, n) = (A.len(), A[0].len()); // num constraints, num witness elms + io
        assert!(m.is_power_of_two());
        assert!(n.is_power_of_two());
        let (s, s_prime) = (m.ilog2() as usize, n.ilog2() as usize);

        // The prover purports a witness/lookup table satisfying the circuit
        let witness = circuit.z;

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