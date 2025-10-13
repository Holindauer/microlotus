use crate::{
    field::Field,
    circuit::Circuit,
    sumcheck::{check_round_msg_consistency_quadratic, check_round_msg_consistency_quartic},
    transcript::{ProverTranscript, VerifierTranscript},
    utils::{flatten_matrix, Error, tensor_expand, fold_mle_low_to_high, inner_product, eq_r_eval},
    merkle_tree::{MerkleTree, KeccakDigest},
    random_foldable_code::RandomFoldableCode,
    shout::{round_message_k_variables, round_message_j_variables},
    basefold::{check_fri_sumcheck_consistency, Basefold, BasefoldProver, verify_basefold_non_interactive_proof_commitments_already_read}
};


#[allow(non_snake_case)]
pub struct SpeedySpartanProver<'a, F, MT> // TODO, add HighToLow folding
where   
    F: Field,
    MT: MerkleTree,
{
    circuit: Circuit<F>, // TODO, do we need to give ownership here?
    basefold_witness: Basefold<'a, F, MT>,
    basefold_A: Basefold<'a, F, MT>,
    basefold_B: Basefold<'a, F, MT>,
    basefold_C: Basefold<'a, F, MT>,
    witness: Vec<F>,
    addr_A: Vec<F>,
    addr_B: Vec<F>,
    addr_C: Vec<F>,
}

#[allow(non_snake_case)]
impl<'a, F, MT> SpeedySpartanProver<'a, F, MT>
where   
    F: Field,
    MT: MerkleTree,
{
    /// Makes a FRI commitment to the witness and the address polynomials in shout
    /// The q_l, q_r, q_o, q_m, q_c, addr_M, M polynomials/matrices are created 
    /// during the preprocessing phase, and are available to both the prover and 
    /// verifier. The prover will only need to open the witness and the address 
    /// polynomials during the SNARK proof, the verifier can compute the remaining 
    /// polynomail queries without interacion.
    pub fn new(
        circuit: Circuit<F>, 
        inv_log_rate: usize,
        random_foldable_code_witness: &'a RandomFoldableCode<F>,
        random_foldable_code_address: &'a RandomFoldableCode<F>,
        transcript: &mut ProverTranscript<F>,
        num_fri_queries: usize,
    ) -> Self {
        let witness = circuit.z.clone(); // TODO, w may need update for explicit io handling
        let addr_A = flatten_matrix(&circuit.A);
        let addr_B = flatten_matrix(&circuit.B);
        let addr_C = flatten_matrix(&circuit.C);

        // makes commitment internally
        let basefold_witness = Basefold::new_with_unknown_eval_claim(witness.len().ilog2() as usize, inv_log_rate, &witness, random_foldable_code_witness, transcript, num_fri_queries);

        let basefold_A = Basefold::new_with_unknown_eval_claim(addr_A.len().ilog2() as usize, inv_log_rate, &addr_A, random_foldable_code_address, transcript, num_fri_queries);
        let basefold_B = Basefold::new_with_unknown_eval_claim(addr_B.len().ilog2() as usize, inv_log_rate, &addr_B, random_foldable_code_address, transcript, num_fri_queries);
        let basefold_C = Basefold::new_with_unknown_eval_claim(addr_C.len().ilog2() as usize, inv_log_rate, &addr_C, random_foldable_code_address, transcript, num_fri_queries);

        Self { circuit, basefold_witness, basefold_A, basefold_B, basefold_C, witness, addr_A, addr_B, addr_C }
    }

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
    #[allow(non_snake_case)]
    pub fn zerocheck_round_message(
        z_A: &[F], z_B: &[F], z_C: &[F],
        q_l: &[F], q_r: &[F], q_o: &[F], q_m: &[F], q_c: &[F],
        eq_tau: &[F]
    ) -> Vec<F> {
        let n_half = z_A.len() >> 1;

        let (mut g0, mut g1, mut g2, mut g3, mut g4) = (F::ZERO, F::ZERO, F::ZERO, F::ZERO, F::ZERO);
        let (two, three, four) = (F::ONE + F::ONE, F::ONE + F::ONE + F::ONE, F::ONE + F::ONE + F::ONE + F::ONE);
        for i in 0..n_half {

            let (lo_idx, hi_idx) = (2*i, 2*i + 1);

            // get lagrange coefficientss of each mle at hypercube vertices 2i and 2i+1 (hi/lo pairs)
            let (z_A_lo, z_A_hi) = (z_A[lo_idx], z_A[hi_idx]);
            let (z_B_lo, z_B_hi) = (z_B[lo_idx], z_B[hi_idx]);
            let (z_C_lo, z_C_hi) = (z_C[lo_idx], z_C[hi_idx]);
            let (q_l_lo, q_l_hi) = (q_l[lo_idx], q_l[hi_idx]);
            let (q_r_lo, q_r_hi) = (q_r[lo_idx], q_r[hi_idx]);
            let (q_o_lo, q_o_hi) = (q_o[lo_idx], q_o[hi_idx]);
            let (q_m_lo, q_m_hi) = (q_m[lo_idx], q_m[hi_idx]);
            let (q_c_lo, q_c_hi) = (q_c[lo_idx], q_c[hi_idx]);
            let (eq_tau_lo, eq_tau_hi) = (eq_tau[lo_idx], eq_tau[hi_idx]);

            // Form the multiplicative terms of f independently, then combine linearly
            //
            // f(x) =  q_l(x) * z_A(x) + q_r(x) * z_B(x) + q_o(x) * z_C(x) + q_m(x) * z_A(x) * z_B(x) + q_c(x)
            //
            // computing evaluations at 0,1 is straightforward because the mle is in fixed canonical basis
            //
            // to compute the evaluations at 2,3, which are off the cube, we must interpolate each mle at 
            // the challenge value, then combine the product of each to form the full evaluation

            // g_left(x) = \sum_{x \in \{0, 1\}} q_l(z, x) * z_A(z, x)            
            let g_left_at_0 = q_l_lo * z_A_lo;
            let g_left_at_1 = q_l_hi * z_A_hi;
            let g_left_at_2 = (q_l_lo + two * (q_l_hi - q_l_lo)) * (z_A_lo + two * (z_A_hi - z_A_lo)); // degree <= 2 
            let g_left_at_3 = (q_l_lo + three * (q_l_hi - q_l_lo)) * (z_A_lo + three * (z_A_hi - z_A_lo));
            let g_left_at_4 = (q_l_lo + four * (q_l_hi - q_l_lo)) * (z_A_lo + four * (z_A_hi - z_A_lo));

            // g_right(x) = \sum_{x \in \{0, 1\}} q_r(z, x) * z_B(z, x)
            let g_right_at_0 = q_r_lo * z_B_lo;
            let g_right_at_1 = q_r_hi * z_B_hi;
            let g_right_at_2 = (q_r_lo + two * (q_r_hi - q_r_lo)) * (z_B_lo + two * (z_B_hi - z_B_lo)); // degree <= 2 
            let g_right_at_3 = (q_r_lo + three * (q_r_hi - q_r_lo)) * (z_B_lo + three * (z_B_hi - z_B_lo));
            let g_right_at_4 = (q_r_lo + four * (q_r_hi - q_r_lo)) * (z_B_lo + four * (z_B_hi - z_B_lo));

            // g_out(x) = \sum_{x \in \{0, 1\}} q_o(z, x) * z_C(z, x)
            let g_out_at_0 = q_o_lo * z_C_lo;
            let g_out_at_1 = q_o_hi * z_C_hi;
            let g_out_at_2 = (q_o_lo + two * (q_o_hi - q_o_lo)) * (z_C_lo + two * (z_C_hi - z_C_lo)); // degree <= 2 
            let g_out_at_3 = (q_o_lo + three * (q_o_hi - q_o_lo)) * (z_C_lo + three * (z_C_hi - z_C_lo));
            let g_out_at_4 = (q_o_lo + four * (q_o_hi - q_o_lo)) * (z_C_lo + four * (z_C_hi - z_C_lo));

            // g_mult(x) = \sum_{x \in \{0, 1\}} q_m(z, x) * z_A(z, x) * z_B(z, x)
            let g_mult_at_0 = q_m_lo * z_A_lo * z_B_lo;
            let g_mult_at_1 = q_m_hi * z_A_hi * z_B_hi;
            let g_mult_at_2 = (q_m_lo + two * (q_m_hi - q_m_lo)) * (z_A_lo + two * (z_A_hi - z_A_lo)) * (z_B_lo + two * (z_B_hi - z_B_lo)); // degree <= 3
            let g_mult_at_3 = (q_m_lo + three * (q_m_hi - q_m_lo)) * (z_A_lo + three * (z_A_hi - z_A_lo)) * (z_B_lo + three * (z_B_hi - z_B_lo));
            let g_mult_at_4 = (q_m_lo + four * (q_m_hi - q_m_lo)) * (z_A_lo + four * (z_A_hi - z_A_lo)) * (z_B_lo + four * (z_B_hi - z_B_lo));

            // g_const(x) = \sum_{x \in \{0, 1\}} q_c(z, x)
            let g_const_at_0 = q_c_lo; 
            let g_const_at_1 = q_c_hi;
            let g_const_at_2 = q_c_lo + two * (q_c_hi - q_c_lo); // degree <= 1
            let g_const_at_3 = q_c_lo + three * (q_c_hi - q_c_lo); 
            let g_const_at_4 = q_c_lo + four * (q_c_hi - q_c_lo);

            // g_eq_tau(x) = \sum_{x \in \{0, 1\}} eq_tau(z, x)
            let g_eq_tau_at_0 = eq_tau_lo;
            let g_eq_tau_at_1 = eq_tau_hi;
            let g_eq_tau_at_2 = eq_tau_lo + two * (eq_tau_hi - eq_tau_lo); // degree <= 1
            let g_eq_tau_at_3 = eq_tau_lo + three * (eq_tau_hi - eq_tau_lo);
            let g_eq_tau_at_4 = eq_tau_lo + four * (eq_tau_hi - eq_tau_lo);

            // The overall g(x) is the linear combination g_left(x) + g_right(x) + g_out(x) + g_mult(x) + g_const(x)
            // once we have constructed the mutliplicative terms, then we can combine them linearly
            g0 += g_eq_tau_at_0 * (g_left_at_0 + g_right_at_0 + g_out_at_0 + g_mult_at_0 + g_const_at_0);
            g1 += g_eq_tau_at_1 * (g_left_at_1 + g_right_at_1 + g_out_at_1 + g_mult_at_1 + g_const_at_1);
            g2 += g_eq_tau_at_2 * (g_left_at_2 + g_right_at_2 + g_out_at_2 + g_mult_at_2 + g_const_at_2);
            g3 += g_eq_tau_at_3 * (g_left_at_3 + g_right_at_3 + g_out_at_3 + g_mult_at_3 + g_const_at_3);
            g4 += g_eq_tau_at_4 * (g_left_at_4 + g_right_at_4 + g_out_at_4 + g_mult_at_4 + g_const_at_4);
        }

        vec![g0, g1, g2, g3, g4]
    }

    #[allow(non_snake_case)]
    pub fn prove_non_interactive(&mut self, transcript: &mut ProverTranscript<F>) -> Result<(), Error> {

        let m = self.circuit.A.len();     // num constraints
        let n = self.circuit.A[0].len();  // num witness elms + io
        let s = m.ilog2() as usize;
        let s_prime = n.ilog2() as usize;

        // prover commits to witness and address polynomials
        // self.commit(transcript)?;

        // verifier samples tau challenge for circuit satisfiability zerocheck
        let tau = transcript.sample_field_vector(s);
        let eq_tau = tensor_expand(&tau);

        // zerocheck protocol on f(x) eq_tau(x) = c
        // the circuit is satisfied at every row, ie the wiring for the provers witness 
        // correctly produces zero across all rows
        //
        // sumcheck claim:
        // 0 = \sum_{x \in \{0,1\}^s} f(x) * eq(x, \tau)
        // f(x) = q_l(x)*zA(x) + q_r(x)*zB(x) + q_o(x)*zC(x) + q_m(x)*zA(x)*zB(x) + q_c(x)
        //
        // reducing to eval claim f(r) * eq(r, \tau) = c 

        // zA, zB, zC are mle representation of the matrix vector products Az, Bz, Cz
        let mut zA_fold = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + self.circuit.A[i][j] * self.witness[j])).collect::<Vec<F>>();
        let mut zB_fold = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + self.circuit.B[i][j] * self.witness[j])).collect::<Vec<F>>();
        let mut zC_fold = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + self.circuit.C[i][j] * self.witness[j])).collect::<Vec<F>>();

        let (mut q_l_fold, mut q_r_fold, mut q_o_fold, mut q_m_fold, mut q_c_fold) = (
            self.circuit.q_l.clone(), 
            self.circuit.q_r.clone(), 
            self.circuit.q_o.clone(), 
            self.circuit.q_m.clone(), 
            self.circuit.q_c.clone()
        );
        let mut eq_tau_fold = eq_tau.clone();

        // The prover attempts to convince the verifier that the circuit is valid,
        // This means that the sumcheck claim is 0
        let mut claim = F::ZERO;

        // sumcheck on eq_tau(x) * f(x) = c
        let mut r = Vec::with_capacity(s);
        for i in 0..s {
            // compute the round message and write to transcript
            let g = SpeedySpartanProver::<F, MT>::zerocheck_round_message(
                &zA_fold, &zB_fold, &zC_fold, 
                &q_l_fold, &q_r_fold, &q_o_fold, &q_m_fold, &q_c_fold,
                &eq_tau_fold
            );
            transcript.write_field_vec(&g);
            
            // sample challenge
            r.push(transcript.sample_field_vector(1)[0]);

            // check round message consistency and set the expected claim for the next round
            claim = check_round_msg_consistency_quartic(&g, claim, r[i]);

            // fold each mle
            fold_mle_low_to_high(&mut zA_fold, r[i]);
            fold_mle_low_to_high(&mut zB_fold, r[i]);
            fold_mle_low_to_high(&mut zC_fold, r[i]);
            fold_mle_low_to_high(&mut q_l_fold, r[i]);
            fold_mle_low_to_high(&mut q_r_fold, r[i]);
            fold_mle_low_to_high(&mut q_o_fold, r[i]);
            fold_mle_low_to_high(&mut q_m_fold, r[i]);
            fold_mle_low_to_high(&mut q_c_fold, r[i]);
            fold_mle_low_to_high(&mut eq_tau_fold, r[i]);
        }

        // write vA, vB, vC to transcript
        transcript.write_field_elm(zA_fold[0]); // vA <- ~zA(r)
        transcript.write_field_elm(zB_fold[0]); // vB <- ~zB(r)
        transcript.write_field_elm(zC_fold[0]); // vC <- ~zC(r)

        // Next, engage in SHOUT protocol for read checking
        let mut lookup_table_fold = self.witness.clone();
        let mut addr_A_fold = self.addr_A.clone();
        let mut addr_B_fold = self.addr_B.clone();
        let mut addr_C_fold = self.addr_C.clone();
        let mut eq_r_fold = tensor_expand(&r);

        let mut r_address = Vec::with_capacity(s_prime);
        let mut r_cycle = Vec::with_capacity(s_prime);

        // first log(K) rounds
        let mut claim_A = zA_fold[0];
        let mut claim_B = zB_fold[0];
        let mut claim_C = zC_fold[0];
        for i in 0..s_prime {
            // write round msgs to transcript
            let g_A = round_message_k_variables(&eq_r_fold, &addr_A_fold, &lookup_table_fold);
            let g_B = round_message_k_variables(&eq_r_fold, &addr_B_fold, &lookup_table_fold);
            let g_C = round_message_k_variables(&eq_r_fold, &addr_C_fold, &lookup_table_fold);
            transcript.write_field_vec(&g_A);
            transcript.write_field_vec(&g_B);
            transcript.write_field_vec(&g_C);

            // sample challenge
            r_address.push(transcript.sample_field_vector(1)[0]);

            // check round msg consistency
            claim_A = check_round_msg_consistency_quadratic(&g_A, claim_A, r_address[i]);
            claim_B = check_round_msg_consistency_quadratic(&g_B, claim_B, r_address[i]);
            claim_C = check_round_msg_consistency_quadratic(&g_C, claim_C, r_address[i]);

            fold_mle_low_to_high(&mut lookup_table_fold, r_address[i]);
            fold_mle_low_to_high(&mut addr_A_fold, r_address[i]);
            fold_mle_low_to_high(&mut addr_B_fold, r_address[i]);
            fold_mle_low_to_high(&mut addr_C_fold, r_address[i]);
        }
        for i in 0..s {
            // write round msgs to transcript
            let g_A = round_message_j_variables(&eq_r_fold, &addr_A_fold, &lookup_table_fold);
            let g_B = round_message_j_variables(&eq_r_fold, &addr_B_fold, &lookup_table_fold);
            let g_C = round_message_j_variables(&eq_r_fold, &addr_C_fold, &lookup_table_fold);
            transcript.write_field_vec(&g_A);
            transcript.write_field_vec(&g_B);
            transcript.write_field_vec(&g_C);

            // sample challenge
            r_cycle.push(transcript.sample_field_vector(1)[0]);

            // check round msg consistency
            claim_A = check_round_msg_consistency_quadratic(&g_A, claim_A, r_cycle[i]);
            claim_B = check_round_msg_consistency_quadratic(&g_B, claim_B, r_cycle[i]);
            claim_C = check_round_msg_consistency_quadratic(&g_C, claim_C, r_cycle[i]);

            fold_mle_low_to_high(&mut eq_r_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut addr_A_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut addr_B_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut addr_C_fold, r_cycle[i]);
        }

        // concatenate r_address and r_cycle
        let mut r_addres_cycle = r_address.clone();
        r_addres_cycle.extend(r_cycle);
        let eq_r_addres_cycle = tensor_expand(&r_addres_cycle);

        let eq_r_address = tensor_expand(&r_address);

        // TODO probabably a good idea to write the eval claims to the transcript and include them here as the 
        // TODO eval claims so the verifier doesnt need to handle the witness directly...
        // basefold proofs of polynomial evals
        self.basefold_witness.set_eval_claim(lookup_table_fold[0], self.witness.clone(), eq_r_address);
        self.basefold_A.set_eval_claim(addr_A_fold[0], self.addr_A.clone(), eq_r_addres_cycle.clone());
        self.basefold_B.set_eval_claim(addr_B_fold[0], self.addr_B.clone(), eq_r_addres_cycle.clone());
        self.basefold_C.set_eval_claim(addr_C_fold[0], self.addr_C.clone(), eq_r_addres_cycle);

        // run basefold proofs
        self.basefold_witness.prove_non_interactive(transcript)?;
        self.basefold_A.prove_non_interactive(transcript)?;
        self.basefold_B.prove_non_interactive(transcript)?;
        self.basefold_C.prove_non_interactive(transcript)?;

        Ok(())
    }
}

#[allow(non_snake_case)]
pub fn verify_non_interactive<F: Field>(
    circuit: &Circuit<F>,
    transcript: &mut VerifierTranscript<F>,
    num_fri_queries: usize,
    encoding_scheme_witness: &RandomFoldableCode<F>,
    encoding_scheme_address: &RandomFoldableCode<F>,
) -> Result<(), Error> {
    let m = circuit.A.len();     // num constraints
    let n = circuit.A[0].len();  // num witness elms + io
    let s = m.ilog2() as usize;
    let s_prime = n.ilog2() as usize;

    let witness_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());
    let addr_A_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());
    let addr_B_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());
    let addr_C_commit = KeccakDigest(transcript.read_bytes().try_into().unwrap());

    // read sampled tau from transcript
    let tau = transcript.sample_field_vector(s);
    let eq_tau = tensor_expand(&tau);

    // retrive round msgs and challenges from transcript for initial sumcheck
    let mut round_msgs = Vec::with_capacity(s);
    let mut r = Vec::with_capacity(s);
    for _ in 0..s {
        round_msgs.push(transcript.read_field_vec());
        r.push(transcript.sample_field_vector(1)[0]);
    }

    // read vA, vB, vC from transcript
    let vA = transcript.read_field_elm();
    let vB = transcript.read_field_elm();
    let vC = transcript.read_field_elm();

    let eq_r = tensor_expand(&r);
    let vl = inner_product(&eq_r, &circuit.q_l);
    let vr = inner_product(&eq_r, &circuit.q_r);
    let vo = inner_product(&eq_r, &circuit.q_o);
    let vm = inner_product(&eq_r, &circuit.q_m);
    let vc = inner_product(&eq_r, &circuit.q_c);
    let e = inner_product(&eq_r, &eq_tau);

    // verify the zerocheck
    let mut c = F::ZERO;
    for i in 0..s {
        c = check_round_msg_consistency_quartic(&round_msgs[i], c, r[i]);
    }

    assert_eq!(c, e * (vl * vA + vr * vB + vo * vC + vm * vA * vB + vc));

    let mut round_msgs_A_k = Vec::with_capacity(s_prime);
    let mut round_msgs_B_k = Vec::with_capacity(s_prime);
    let mut round_msgs_C_k = Vec::with_capacity(s_prime);
    let mut round_msgs_A_j = Vec::with_capacity(s);
    let mut round_msgs_B_j = Vec::with_capacity(s);
    let mut round_msgs_C_j = Vec::with_capacity(s);
    let mut r_address = Vec::with_capacity(s_prime);
    let mut r_cycle = Vec::with_capacity(s_prime);

    // inital log(K) rounds
    for _ in 0..s_prime {
        round_msgs_A_k.push(transcript.read_field_vec());
        round_msgs_B_k.push(transcript.read_field_vec());
        round_msgs_C_k.push(transcript.read_field_vec());
        r_address.push(transcript.sample_field_vector(1)[0]);
    }
    // next log(T) rounds
    for _ in 0..s {
        round_msgs_A_j.push(transcript.read_field_vec());
        round_msgs_B_j.push(transcript.read_field_vec());
        round_msgs_C_j.push(transcript.read_field_vec());
        r_cycle.push(transcript.sample_field_vector(1)[0]);
    }
    
    // Next verify the SHOUT proof 
    let mut claim_A = vA;
    let mut claim_B = vB;
    let mut claim_C = vC;
    for i in 0..s_prime { // inital log(K) rounds
        claim_A = check_round_msg_consistency_quadratic(&round_msgs_A_k[i], claim_A, r_address[i]);
        claim_B = check_round_msg_consistency_quadratic(&round_msgs_B_k[i], claim_B, r_address[i]);
        claim_C = check_round_msg_consistency_quadratic(&round_msgs_C_k[i], claim_C, r_address[i]);
    }
    for i in 0..s { // next log(T) rounds
        claim_A = check_round_msg_consistency_quadratic(&round_msgs_A_j[i], claim_A, r_cycle[i]);
        claim_B = check_round_msg_consistency_quadratic(&round_msgs_B_j[i], claim_B, r_cycle[i]);
        claim_C = check_round_msg_consistency_quadratic(&round_msgs_C_j[i], claim_C, r_cycle[i]);
    }

    // concatentate r_cycle and r_address to get full shout challenges
    let mut r_cycle_address = r_address.clone();
    r_cycle_address.extend(&r_cycle);

    let eq_r_cycle = tensor_expand(&r_cycle);
    let eq_r_address = tensor_expand(&r_address);
    let eq_r_cycle_address = tensor_expand(&r_cycle_address);
    let eq_r_at_r_cycle  = inner_product(&eq_r, &eq_r_cycle);

    let addr_A = flatten_matrix(&circuit.A);
    let addr_B = flatten_matrix(&circuit.B);
    let addr_C = flatten_matrix(&circuit.C);

    // Comptue the evaluations of the addr_A, addr_B, addr_C polynomials at the shout challenges
    // TODO does the verifier need to derive these from the above calculations? It seems like maybe we shouldnt compute the directly
    // TODO here, especially given the witness is used here...
    let addr_A_at_r_address_r_cycle = inner_product(&addr_A, &eq_r_cycle_address);
    let addr_B_at_r_address_r_cycle = inner_product(&addr_B, &eq_r_cycle_address); // TODO probably a good idea to read these?So
    let addr_C_at_r_address_r_cycle = inner_product(&addr_C, &eq_r_cycle_address);
    let lookup_table_at_r_address = inner_product(&circuit.z, &eq_r_address);


    let (final_fri_oracle_witness, final_sumcheck_claim_witness, basefold_challenges_witness) = verify_basefold_non_interactive_proof_commitments_already_read(
        lookup_table_at_r_address, 
        circuit.z.len().ilog2() as usize, 
        num_fri_queries, 
        encoding_scheme_witness, 
        // encoding_scheme_address,
        transcript, 
        witness_commit
    );

    // fri folds high to low atm so we need to reverse the challenges
    let mut rev_basefold_challenges: Vec<F> = basefold_challenges_witness.to_vec();
    rev_basefold_challenges.reverse();
    let eq_at_r = eq_r_eval(&r_address, &rev_basefold_challenges);

    // ! fix
    // check_fri_sumcheck_consistency(final_fri_oracle_witness, final_sumcheck_claim_witness, eq_at_r);



    
    let (final_fri_oracle_A, final_sumcheck_claim_A, basefold_challenges_A) = verify_basefold_non_interactive_proof_commitments_already_read(
        addr_A_at_r_address_r_cycle, 
        addr_A.len().ilog2() as usize, 
        num_fri_queries, 
        encoding_scheme_address, 
        transcript, 
        addr_A_commit
    );

    // fri folds high to low atm so we need to reverse the challenges
    let mut rev_basefold_challenges: Vec<F> = basefold_challenges_A.to_vec();
    rev_basefold_challenges.reverse();
    let eq_at_r = eq_r_eval(&r_cycle_address, &rev_basefold_challenges);

    // Verify the addr_A opening
    check_fri_sumcheck_consistency(final_fri_oracle_A, final_sumcheck_claim_A, eq_at_r);


    let (final_fri_oracle_B, final_sumcheck_claim_B, basefold_challenges_B) = verify_basefold_non_interactive_proof_commitments_already_read(
        addr_B_at_r_address_r_cycle, 
        addr_B.len().ilog2() as usize, 
        num_fri_queries, 
        encoding_scheme_address, 
        transcript, 
        addr_B_commit
    );

    // fri folds high to low atm so we need to reverse the challenges
    let mut rev_basefold_challenges: Vec<F> = basefold_challenges_B.to_vec();
    rev_basefold_challenges.reverse();
    let eq_at_r = eq_r_eval(&r_cycle_address, &rev_basefold_challenges);

    // Verify the addr_A opening
    check_fri_sumcheck_consistency(final_fri_oracle_B, final_sumcheck_claim_B, eq_at_r);

    let (final_fri_oracle_C, final_sumcheck_claim_C, basefold_challenges_C) = verify_basefold_non_interactive_proof_commitments_already_read(
        addr_C_at_r_address_r_cycle, 
        addr_C.len().ilog2() as usize, 
        num_fri_queries, 
        encoding_scheme_address, 
        transcript, 
        addr_C_commit
    );

    // fri folds high to low atm so we need to reverse the challenges
    let mut rev_basefold_challenges: Vec<F> = basefold_challenges_C.to_vec();
    rev_basefold_challenges.reverse();
    let eq_at_r = eq_r_eval(&r_cycle_address, &rev_basefold_challenges);

    // Verify the addr_A opening
    check_fri_sumcheck_consistency(final_fri_oracle_C, final_sumcheck_claim_C, eq_at_r);

    assert_eq!(claim_A, eq_r_at_r_cycle * addr_A_at_r_address_r_cycle * lookup_table_at_r_address);
    assert_eq!(claim_B, eq_r_at_r_cycle * addr_B_at_r_address_r_cycle * lookup_table_at_r_address);
    assert_eq!(claim_C, eq_r_at_r_cycle * addr_C_at_r_address_r_cycle * lookup_table_at_r_address);

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{rngs::StdRng, SeedableRng};
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        circuit::example_circuit,
        utils::{tensor_expand, inner_product, fold_mle_low_to_high, flatten_matrix},
        shout::{round_message_k_variables, round_message_j_variables},
        sumcheck::check_round_msg_consistency_quadratic,
        merkle_tree::MerkleTreeKeccak,
    };

    type F = FermatTower<FermatPrimeField>;
    type MT = MerkleTreeKeccak;

    const INV_LOG_RATE: usize = 1;
    const NUM_FRI_QUERIES: usize = 10;

    #[test]
    fn test_speedy_spartan_non_interactive() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_circuit::<F>();
        let mut prover_transcript = ProverTranscript::<F>::new(0u64);

        let fri_log_size = (circuit.A.len().ilog2() as usize) * 2; // Do we need 2 rfc instances here for both w and addr_M ?

        let encoding_scheme_address = RandomFoldableCode::new(fri_log_size, INV_LOG_RATE, &mut rng);
        let encoding_scheme_witness = RandomFoldableCode::new(fri_log_size / 2, INV_LOG_RATE, &mut rng);


        let mut prover = SpeedySpartanProver::<F, MerkleTreeKeccak>::new(
            circuit.clone(),
            INV_LOG_RATE, 
            &encoding_scheme_witness,
            &encoding_scheme_address,
            &mut prover_transcript,
            NUM_FRI_QUERIES
        );

        prover.prove_non_interactive(&mut prover_transcript).unwrap();

        let mut verifier_transcript = prover_transcript.to_verifier();
        verify_non_interactive
        (&circuit,
            &mut verifier_transcript, 
            NUM_FRI_QUERIES, 
            &encoding_scheme_witness,
            &encoding_scheme_address,
        ).unwrap();
    }

    #[allow(non_snake_case)]
    #[test]
    fn test_speedy_spartan_algebra() {
        let mut rng = StdRng::seed_from_u64(0u64);

        // ! pre-processing phase produces: 
        // - A,B,C matrices where each row is a one hot vector that
        //   indexes an element from the witness vector 
        // - q_l, q_r, q_o, q_m, q_c polynomials which determine the 
        //   wiring of the circuit. These polynomials select the type
        //   of operation to perform across the circuit
        // - addr_A, addr_B, addr_C vectors representing the mle of the 
        //   A, B, C matrices (flattened)
        let circuit = example_circuit::<F>();

        let A = circuit.A;
        let B = circuit.B;
        let C = circuit.C;

        let q_l = circuit.q_l;
        let q_r = circuit.q_r;
        let q_o = circuit.q_o;
        let q_m = circuit.q_m;
        let q_c = circuit.q_c;

        let addr_A = flatten_matrix(&A);
        let addr_B = flatten_matrix(&B);
        let addr_C = flatten_matrix(&C);

        let m = A.len();             // num constraints
        let n = A[0].len();  // num witness elms + io
        let s = m.ilog2() as usize;
        let s_prime = n.ilog2() as usize;

        // ! Online phase:

        // ! Step 1:
        // The prover purports a witness (lookup table) that satisfies the circuit
        let lookup_table = circuit.z;
        let n = lookup_table.len();  // num witness elms + io
        // TODO commit to the witness here

        // ! Step 2:
        // The verifier samples \tau, and sends to the prover
        let tau = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_tau = tensor_expand(&tau);        

        // ! Step 3:
        // The prover and verifier engage in a zerocheck protocol on f(x) to ensure that 
        // the circuit is satisfied at every row, ie the wiring for the provers witness 
        // correctly produces zero across all rows
        //
        // sumcheck claim:
        // 0 = \sum_{x \in \{0,1\}^s} f(x) * eq(x, \tau)
        //  f(x) =  q_l(x)*zA(x) + q_r(x)*zB(x) + q_o(x)*zC(x) + q_m(x)*zA(x)*zB(x) + q_c(x)
        //
        // This reduces to eval claim f(r) * eq(r, \tau) = c 

        // zA, zB, zC are mle of Az, Bz, Cz
        let zA = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + A[i][j] * lookup_table[j])).collect::<Vec<F>>();
        let zB = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + B[i][j] * lookup_table[j])).collect::<Vec<F>>();
        let zC = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + C[i][j] * lookup_table[j])).collect::<Vec<F>>();
            
        // sumcheck challenges
        let r = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_r = tensor_expand(&r);

        // compute zerocheck claim
        let mut claim = F::ZERO;
        for x in 0..(1 << s) {
            claim +=  eq_tau[x] * (
                q_l[x] * zA[x] +
                q_r[x] * zB[x] +
                q_o[x] * zC[x] +
                q_m[x] * zA[x] * zB[x] +
                q_c[x]
            );
        }
        assert_eq!(claim, F::ZERO); // valid circuit is zero across domain

        let (mut zA_fold, mut zB_fold, mut zC_fold) = (zA.clone(), zB.clone(), zC.clone());
        let (mut q_l_fold, mut q_r_fold, mut q_o_fold, mut q_m_fold, mut q_c_fold) = (q_l.clone(), q_r.clone(), q_o.clone(), q_m.clone(), q_c.clone());
        let mut eq_tau_fold = eq_tau.clone();

        // compute z_A(r), z_B(r), z_C(r), q_l(r), q_r(r), q_o(r), q_m(r), q_c(r)
        for i in 0..s {
            // compute the round message
            let g = SpeedySpartanProver::<F, MT>::zerocheck_round_message(
                &zA_fold, &zB_fold, &zC_fold, 
                &q_l_fold, &q_r_fold, &q_o_fold, &q_m_fold, &q_c_fold,
                &eq_tau_fold
            );
            claim = check_round_msg_consistency_quartic(&g, claim, r[i]);

            // fold each mle
            fold_mle_low_to_high(&mut zA_fold, r[i]);
            fold_mle_low_to_high(&mut zB_fold, r[i]);
            fold_mle_low_to_high(&mut zC_fold, r[i]);
            fold_mle_low_to_high(&mut q_l_fold, r[i]);
            fold_mle_low_to_high(&mut q_r_fold, r[i]);
            fold_mle_low_to_high(&mut q_o_fold, r[i]);
            fold_mle_low_to_high(&mut q_m_fold, r[i]);
            fold_mle_low_to_high(&mut q_c_fold, r[i]);
            fold_mle_low_to_high(&mut eq_tau_fold, r[i]);
        }
        for folded in [&eq_tau_fold, &zA_fold, &zB_fold, &zC_fold, &q_l_fold, &q_r_fold, &q_o_fold, &q_m_fold, &q_c_fold] {
            assert_eq!(folded.len(), 1);
        }

        // c is the final sumcheck claim, f(r) * eq(r, \tau)
        let c = eq_tau_fold[0] * (
            q_l_fold[0] * zA_fold[0] + 
            q_r_fold[0] * zB_fold[0] + 
            q_o_fold[0] * zC_fold[0] + 
            q_m_fold[0] * zA_fold[0] * zB_fold[0] + 
            q_c_fold[0]
        );

        // TODO verifier checks this...

        // ! Step 4: 
        // prover sends vA <- ~zA(r), vB <- ~zB(r), vC <- ~zC(r)
        let vA = inner_product(&eq_r, &zA);
        let vB = inner_product(&eq_r, &zB);
        let vC = inner_product(&eq_r, &zC);

        // ! Step 5:
        // verifier computes vl <- ~q_l(r), vr <- ~q_r(r), vo <- ~q_o(r), vm <- ~q_m(r), vc <- ~q_c(r)
        // and checks that c = e (vl * vA + vr * vB + vo * vC + vm * vA * vB + vc)
        // where e = eq(r, \tau)
        let vl = inner_product(&eq_r, &q_l);
        let vr = inner_product(&eq_r, &q_r);
        let vo = inner_product(&eq_r, &q_o);
        let vm = inner_product(&eq_r, &q_m);
        let vc = inner_product(&eq_r, &q_c);
        let e = inner_product(&eq_r, &eq_tau);

        assert_eq!(c, e * (vl * vA + vr * vB + vo * vC + vm * vA * vB + vc));

        // ! Step 6: SHOUT

        // sumcheck on vM = eq(r, j) * addr_M(k, j) * z(k) for M in {A,B,C}

        // Test that the sumcheck algebra works...
        let (mut rhsA, mut rhsB, mut rhsC) = (F::ZERO, F::ZERO, F::ZERO);
        for j in 0..m {
            for k in 0..n {
                rhsA += eq_r[j] * addr_A[j*n + k] * lookup_table[k];
                rhsB += eq_r[j] * addr_B[j*n + k] * lookup_table[k];
                rhsC += eq_r[j] * addr_C[j*n + k] * lookup_table[k];
            }
        }
        assert_eq!(vA, rhsA);
        assert_eq!(vB, rhsB);
        assert_eq!(vC, rhsC);

        let mut lookup_table_fold = lookup_table.clone();
        let mut addr_A_fold = addr_A.clone();
        let mut eq_r_fold = eq_r.clone();
        let r_address: Vec<F> = (0..s_prime).map(|_| F::random(&mut rng)).collect();
        let r_cycle: Vec<F> = (0..s_prime).map(|_| F::random(&mut rng)).collect();

        // first log(K) rounds
        let mut claim_A = vA;
        for i in 0..s_prime {
            println!("round {}", i);
            let g = round_message_k_variables(&eq_r_fold, &addr_A_fold, &lookup_table_fold);
            claim_A = check_round_msg_consistency_quadratic(&g, claim_A, r_address[i]);

            fold_mle_low_to_high(&mut lookup_table_fold, r_address[i]);
            fold_mle_low_to_high(&mut addr_A_fold, r_address[i]);
        }

        // after the first log(K) rounds, the lookup table should be folded completely
        // the addr_A polynomial should be half the vars and should match the eq
        assert_eq!(lookup_table_fold.len(), 1);
        assert_eq!(addr_A_fold.len(), 1 << s_prime);
        assert_eq!(eq_r.len(), addr_A_fold.len());

        for i in 0..s {
            let g = round_message_j_variables(&eq_r_fold, &addr_A_fold, &lookup_table_fold);
            claim_A = check_round_msg_consistency_quadratic(&g, claim_A, r_cycle[i]);

            fold_mle_low_to_high(&mut eq_r_fold, r_cycle[i]);
            fold_mle_low_to_high(&mut addr_A_fold, r_cycle[i]);
        }

        // everything has been folded completely
        assert_eq!(eq_r_fold.len(), 1);          // eq_r(r_cycle)
        assert_eq!(addr_A_fold.len(), 1);       // addr_A(r_address, r_cycle)
        assert_eq!(lookup_table_fold.len(), 1); // lookup_table(r_address)


        let eq_r_cycle = tensor_expand(&r_cycle);
        let eq_r_address = tensor_expand(&r_address);

        let mut r_cycle_concat_r_address = r_address.clone();
        r_cycle_concat_r_address.extend(&r_cycle);

        let eq_r_concat_r_cycle_r_address = tensor_expand(&r_cycle_concat_r_address);

        let eq_r_at_r_cycle  = inner_product(&eq_r, &eq_r_cycle); //eq_r_fold[0];
        let addr_A_at_r_address_r_cycle = inner_product(&addr_A, &eq_r_concat_r_cycle_r_address);
        let lookup_table_at_r_address = inner_product(&lookup_table, &eq_r_address);

        let true_final_claim = eq_r_at_r_cycle * addr_A_at_r_address_r_cycle * lookup_table_at_r_address;

        let final_claim = eq_r_fold[0] * addr_A_fold[0] * lookup_table_fold[0];
        assert_eq!(claim_A, final_claim);
        assert_eq!(final_claim, true_final_claim);
    }


    #[allow(non_snake_case)]
    #[test]
    fn test_speedy_spartan() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let circuit = example_circuit::<F>();

        // z is the multilinear extension of the witness and IO lookup table
        let z = circuit.z.clone();

        let m = circuit.A.len(); // num constraints
        let n = circuit.z.len(); // num witness elms + io

        let s = m.ilog2() as usize;
        let s_prime = n.ilog2() as usize;
        assert_eq!(z.len(), 1 << s_prime);
        
        // Make sure both axes are powers of two
        assert_eq!(m, 1 << s);
        assert_eq!(n, 1 << s_prime);
        
        // z_A, z_B, z_C are mle of Az, Bz, Cz
        let mut z_A = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + circuit.A[i][j] * z[j])).collect::<Vec<F>>();
        let mut z_B = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + circuit.B[i][j] * z[j])).collect::<Vec<F>>();
        let mut z_C = (0..m).map(|i| (0..n).fold(F::ZERO, |acc, j| acc + circuit.C[i][j] * z[j])).collect::<Vec<F>>();

        let mut q_l = circuit.q_l.clone();
        let mut q_r = circuit.q_r.clone();
        let mut q_o = circuit.q_o.clone();
        let mut q_m = circuit.q_m.clone();
        let mut q_c = circuit.q_c.clone();

        // verifier samples zerocheck challenge tau \in F^s
        let tau = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let mut eq_tau = tensor_expand(&tau);     

        // The polynomial f(x) =  q_l(x) * z_A(x) + q_r(x) * z_B(x) + q_o(x) * z_C(x) + q_m(x) * z_A(x) * z_B(x) + q_c(x)
        // is degree <= 3 in each variable due to the multiplication gate, which multiplies 3 multilinears q_m * z_A * z_B
        // This means to uniquely define the sumcheck round message, the prover needs to send at least 4 coefficients 
        // to the verifier.
        let mut initial_claim = F::ZERO;
        for x in 0..(1 << s) {
            initial_claim += eq_tau[x] * (
                q_l[x] * z_A[x] +
                q_r[x] * z_B[x] +
                q_o[x] * z_C[x] +
                q_m[x] * z_A[x] * z_B[x] +
                q_c[x]
            );
        }

        // The plonkish circuit is valid, so the initial claim should be 0
        assert_eq!(initial_claim, F::ZERO);   

        // folding challenges
        let r = (0..s).map(|_| F::random(&mut rng)).collect::<Vec<F>>();
        let eq_r = tensor_expand(&r);

        // compute the true evaluations of each mle comprising f
        let z_A_at_r = inner_product(&z_A, &eq_r);
        let z_B_at_r = inner_product(&z_B, &eq_r);
        let z_C_at_r = inner_product(&z_C, &eq_r);
        let q_l_at_r = inner_product(&q_l, &eq_r);
        let q_r_at_r = inner_product(&q_r, &eq_r);
        let q_o_at_r = inner_product(&q_o, &eq_r);
        let q_m_at_r = inner_product(&q_m, &eq_r);
        let q_c_at_r = inner_product(&q_c, &eq_r);
        
        // sanity check
        assert_eq!(F::ONE, eq_tau.iter().copied().fold(F::ZERO, |a,b| a + b));
        assert_eq!(F::ONE, eq_r.iter().copied().fold(F::ZERO, |a,b| a + b));

        // compute z_A(r), z_B(r), z_C(r), q_l(r), q_r(r), q_o(r), q_m(r), q_c(r)
        let mut claim = initial_claim;
        for i in 0..s {
            // compute the round message
            let g = SpeedySpartanProver::<F, MT>::zerocheck_round_message(
                &z_A, &z_B, &z_C, 
                &q_l, &q_r, &q_o, &q_m, &q_c,
                &eq_tau
            );
            claim = check_round_msg_consistency_quartic(&g, claim, r[i]);

            // fold each mle
            fold_mle_low_to_high(&mut z_A, r[i]);
            fold_mle_low_to_high(&mut z_B, r[i]);
            fold_mle_low_to_high(&mut z_C, r[i]);
            fold_mle_low_to_high(&mut q_l, r[i]);
            fold_mle_low_to_high(&mut q_r, r[i]);
            fold_mle_low_to_high(&mut q_o, r[i]);
            fold_mle_low_to_high(&mut q_m, r[i]);
            fold_mle_low_to_high(&mut q_c, r[i]);
            fold_mle_low_to_high(&mut eq_tau, r[i]);
        }
        for folded in [&eq_tau, &z_A, &z_B, &z_C, &q_l, &q_r, &q_o, &q_m, &q_c] {
            assert_eq!(folded.len(), 1);
        }

        // this combination is made of the direct evaluations of each mle at r
        let f_at_r_true = q_l_at_r * z_A_at_r + q_r_at_r * z_B_at_r + q_o_at_r * z_C_at_r + q_m_at_r * z_A_at_r * z_B_at_r + q_c_at_r;

        // this combination is the same combination of the purported evaluations of each mle at r 
        // of which the sumcheck prover spits out at the end of the protocol
        // 
        // In speedy spartan chapter 9, this is the c value the prover sends 
        let final_sumcheck_claim = q_l[0] * z_A[0] + q_r[0] * z_B[0] + q_o[0] * z_C[0] + q_m[0] * z_A[0] * z_B[0] + q_c[0];

        // check that the true evaluation of f at r matches the purported evaluation
        assert_eq!(
            f_at_r_true, 
            final_sumcheck_claim
        );

        // Also check the zerocheck claim f(tau) * eq(tau, r) = final_sumcheck_claim * eq(tau, r)
        // The speedy spartan verifier rejects the proof if this equality does not hold
        assert_eq!(f_at_r_true * eq_tau[0], final_sumcheck_claim * eq_tau[0]);
    }
}