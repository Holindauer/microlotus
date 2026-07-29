use crate::{
    core::{transcript::ProofTranscript, utils::Error},
    field::{Field, extension_field::ExtensionField},
    iopp::merkle_tree::MerkleTree,
    pcs::{
        basefold::{Basefold, BasefoldProof, verify_basefold},
        batched_basefold::{
            BatchedBasefold, BatchedBasefoldProof, verify_batched_basefold_opening,
        },
        hyperplonk_multi_open::{
            HyperPlonkMultiOpen, HyperPlonkMultiOpenBasefold, HyperPlonkMultiOpenBasefoldProof,
            verify_hyperplonk_multi_open_basefold,
        },
        pcs::{BatchedPCSProver, PCSProver, WitnessCommitmentPCS},
    },
    profile,
    speedyspartan::{
        SpeedySpartanParams, SpeedySpartanProver, SpeedySpartanShoutProof,
        SpeedySpartanZerocheckProof,
    },
    sumcheck::sumcheck::FoldDirection,
};
use std::marker::PhantomData;

#[allow(non_snake_case)]
#[derive(Clone)]
pub struct SpeedySpartanBasefold<F, K, MT, PCS, BatchedPCS>
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<K, MT>,
    BatchedPCS: BatchedPCSProver<K, MT>,
{
    pub basefold_witness: Basefold<K, MT>,
    pub witness_commitment: MT::Digest,
    _phantom: PhantomData<(PCS, BatchedPCS, F)>,
}

#[allow(non_snake_case)]
impl<F, K, MT, PCS, BatchedPCS> SpeedySpartanProver<F, K, MT, PCS, BatchedPCS>
    for SpeedySpartanBasefold<F, K, MT, PCS, BatchedPCS>
where
    F: Field,
    K: ExtensionField<F> + Field,
    MT: MerkleTree,
    PCS: PCSProver<K, MT, Proof = BasefoldProof<K, MT>> + WitnessCommitmentPCS<MT>,
    BatchedPCS: BatchedPCSProver<K, MT, Proof = BatchedBasefoldProof<K, MT>>,
{
    type WitnessOpeningProof = BasefoldProof<K, MT>;
    type BatchedOpeningProof = BatchedBasefoldProof<K, MT>;
    type MultiOpeningProof = HyperPlonkMultiOpenBasefoldProof<K, MT>;
    type Proof = SpeedySpartanProofBasefold<K, MT>;

    /// Makes a FRI commitment to the witness. Commitments to the circuit
    /// polynomials are handled during the preprocessing phase.
    fn commit(witness: Vec<K>, params: &SpeedySpartanParams<K>) -> Self {
        profile!("SpeedySpartanBasefold::commit");

        // commit to witness - single commitment only
        let mut basefold_witness = Basefold::<K, MT>::new(
            witness.len().ilog2() as usize,
            params.inv_log_rate,
            params.num_fri_queries,
            params.target_oracle_skip_arity,
        );

        let mut commit_transcript = ProofTranscript::<K>::new();
        basefold_witness
            .commit(&witness, &params.encoding_scheme, &mut commit_transcript)
            .unwrap();
        let witness_commitment = basefold_witness.initial_commitment();

        Self {
            basefold_witness,
            witness_commitment,
            _phantom: PhantomData,
        }
    }

    fn witness_commitment(&self) -> MT::Digest {
        self.witness_commitment.clone()
    }

    fn prove_opening(
        eval_claim: K,
        mle: Vec<K>,
        eval_point: &Vec<K>,
        pcs_prover: PCS,
        params: &SpeedySpartanParams<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<BasefoldProof<K, MT>, Error> {
        profile!("SpeedySpartanBasefold::prove_opening");

        let mut pcs_prover = pcs_prover;
        let eq_eval_point = crate::core::utils::tensor_expand(eval_point);

        // set eval claim internally in pcs prover, write claim to transcript
        pcs_prover.setup_sumcheck(eval_claim, mle, eq_eval_point);

        // prove eval claim
        pcs_prover.prove(&params.encoding_scheme, transcript)
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_opening(
        transcript: &mut ProofTranscript<K>,
        proof: &BasefoldProof<K, MT>,
        witness_commitment: &MT::Digest,
        eval_point: &Vec<K>,
        eval_claim: K,
        log_n: usize,
        params: &SpeedySpartanParams<K>,
    ) -> Result<(), Error> {
        profile!("SpeedySpartanBasefold::verify_opening");

        let oracle_skipping_arities = crate::iopp::fri::oracle_skip_by_target_increment(
            log_n,
            params.target_oracle_skip_arity,
        )
        .expect("invalid oracle skipping parameters");

        verify_basefold::<K, MT>(
            transcript,
            proof,
            witness_commitment,
            eval_claim,
            eval_point,
            &params.encoding_scheme,
            log_n,
            params.inv_log_rate,
            &oracle_skipping_arities,
            params.num_fri_queries,
            false,
        );
        Ok(())
    }

    fn prove_batched_opening(
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>,
        eval_point: &Vec<K>,
        pcs_prover: BatchedPCS,
        params: &SpeedySpartanParams<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<BatchedBasefoldProof<K, MT>, Error> {
        let mut pcs_prover = pcs_prover;
        let eq_eval_point = crate::core::utils::tensor_expand(eval_point);
        pcs_prover.set_eval_point(eval_point.clone());
        // set eval claim internally in pcs prover, write claim to transcript
        pcs_prover.setup_sumcheck(eval_claims, mles, eq_eval_point);
        pcs_prover.prove(&params.encoding_scheme, transcript)
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_batched_opening(
        transcript: &mut ProofTranscript<K>,
        proof: &BatchedBasefoldProof<K, MT>,
        unaggregated_poly_commitments: &[MT::Digest],
        eval_point: &Vec<K>,
        eval_claims: &[K],
        log_n: usize,
        params: &SpeedySpartanParams<K>,
    ) -> Result<(), Error> {
        transcript.absorb_field_vec(eval_claims);
        transcript.absorb_field_vec(eval_point);

        let lambda_powers = crate::pcs::batched_basefold::lambda_powers_from_transcript(
            transcript,
            eval_claims.len(),
        );
        let expected_aggregate_eval_claim =
            crate::pcs::batched_basefold::aggregate_eval_claim(&lambda_powers, eval_claims);

        let initial_aggregate_commitment =
            proof.batched_fri.aggregate_merkle_proofs[0].root().clone();
        transcript.absorb_bytes(MT::digest_to_bytes(&initial_aggregate_commitment).as_slice());

        let oracle_skipping_arities = crate::iopp::fri::oracle_skip_by_target_increment(
            log_n,
            params.target_oracle_skip_arity,
        )
        .unwrap();

        let (running_claim, fold_challenges) = verify_batched_basefold_opening(
            transcript,
            proof,
            expected_aggregate_eval_claim,
            unaggregated_poly_commitments,
            &lambda_powers,
            &params.encoding_scheme,
            log_n,
            params.inv_log_rate,
            &oracle_skipping_arities,
            params.num_fri_queries,
            eval_claims.len(),
        );

        // fri folds high to low atm so we need to reverse the challenges
        let mut challenges_in_variable_order = fold_challenges;
        challenges_in_variable_order.reverse();
        let eq_at_r = crate::core::utils::eq_r_eval(eval_point, &challenges_in_variable_order);
        crate::pcs::basefold::check_fri_sumcheck_consistency(
            proof.batched_fri.final_oracle,
            running_claim,
            eq_at_r,
        );
        Ok(())
    }

    fn prove_multi_opening(
        eval_claims: Vec<K>,
        mles: Vec<Vec<K>>,
        eval_points: Vec<Vec<K>>,
        batched_pcs_prover: BatchedPCS,
        params: &SpeedySpartanParams<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<HyperPlonkMultiOpenBasefoldProof<K, MT>, Error> {
        // setup multi open prover
        let hyperplonk_multi_open =
            HyperPlonkMultiOpenBasefold::<F, K, MT, BatchedBasefold<K, MT>>::new(
                &mles,
                &eval_points,
                &eval_claims,
                FoldDirection::HighToLow,
                transcript,
            );

        // prove multi open sumcheck
        let (sumcheck, multi_open_challenges) = hyperplonk_multi_open.prove_sumcheck(transcript)?;

        let log_n_polynomials = mles.len().ilog2() as usize;
        let mut point = multi_open_challenges.clone();
        point.reverse();
        let (_, a2) = point.split_at(log_n_polynomials);
        let eq_a2 = crate::core::utils::tensor_expand(a2);
        let evals_at_a2: Vec<K> = mles
            .iter()
            .map(|poly| crate::core::utils::inner_product(&eq_a2, poly))
            .collect();

        // prove sumcheck eval reduction
        let batched = HyperPlonkMultiOpenBasefold::prove_sumcheck_reduction_openings(
            multi_open_challenges,
            mles,
            batched_pcs_prover,
            &params.encoding_scheme,
            transcript,
        )?;

        Ok(HyperPlonkMultiOpenBasefoldProof {
            sumcheck,
            evals_at_a2,
            batched,
        })
    }

    // Returns the verified opening if successful, otherwise returns an error
    fn verify_multi_opening(
        transcript: &mut ProofTranscript<K>,
        proof: &HyperPlonkMultiOpenBasefoldProof<K, MT>,
        unaggregated_poly_commitments: &[MT::Digest],
        eval_points: &[Vec<K>],
        eval_claims: &[K],
        log_n: usize,
        params: &SpeedySpartanParams<K>,
    ) -> Result<(), Error> {
        verify_hyperplonk_multi_open_basefold::<F, K, MT>(
            transcript,
            proof,
            unaggregated_poly_commitments,
            eval_claims,
            eval_points,
            log_n,
            params.inv_log_rate,
            params.target_oracle_skip_arity,
            params.num_fri_queries,
            &params.encoding_scheme,
            false,
        );
        Ok(())
    }

    fn finish_proof(
        zerocheck: SpeedySpartanZerocheckProof<K>,
        shout: SpeedySpartanShoutProof<K>,
        witness: BasefoldProof<K, MT>,
        witness_eval_claim: K,
        batched_addr_proofs: Vec<BatchedBasefoldProof<K, MT>>,
        batched_addr_eval_claims: Vec<Vec<K>>,
        multi_open_proof: Option<HyperPlonkMultiOpenBasefoldProof<K, MT>>,
        multi_open_eval_claims: Vec<K>,
    ) -> Result<SpeedySpartanProofBasefold<K, MT>, Error> {
        Ok(SpeedySpartanProofBasefold {
            zerocheck,
            shout,
            witness,
            witness_eval_claim,
            batched_addr: batched_addr_proofs,
            batched_addr_eval_claims,
            multi_open: multi_open_proof,
            multi_open_eval_claims,
        })
    }

    fn zerocheck_proof(proof: &Self::Proof) -> &SpeedySpartanZerocheckProof<K> {
        &proof.zerocheck
    }

    fn shout_proof(proof: &Self::Proof) -> &SpeedySpartanShoutProof<K> {
        &proof.shout
    }

    fn witness_opening_proof(proof: &Self::Proof) -> &BasefoldProof<K, MT> {
        &proof.witness
    }

    fn witness_eval_claim(proof: &Self::Proof) -> K {
        proof.witness_eval_claim
    }

    fn batched_addr_len(proof: &Self::Proof) -> usize {
        proof.batched_addr.len()
    }

    fn batched_addr_proof(proof: &Self::Proof, i: usize) -> &BatchedBasefoldProof<K, MT> {
        &proof.batched_addr[i]
    }

    fn batched_addr_eval_claims(proof: &Self::Proof, i: usize) -> &[K] {
        &proof.batched_addr_eval_claims[i]
    }

    fn multi_opening_proof(
        proof: &Self::Proof,
    ) -> Option<(&HyperPlonkMultiOpenBasefoldProof<K, MT>, &[K])> {
        proof
            .multi_open
            .as_ref()
            .map(|p| (p, proof.multi_open_eval_claims.as_slice()))
    }
}

#[derive(Clone)]
pub enum SpeedySpartanAddrOpeningsBasefold<K: Field, MT: MerkleTree> {
    BatchedOpen(Vec<BatchedBasefoldProof<K, MT>>),
    MultiOpen(HyperPlonkMultiOpenBasefoldProof<K, MT>),
}

impl<K: Field, MT: MerkleTree> crate::core::proof_bytes::ProofBytes
    for SpeedySpartanAddrOpeningsBasefold<K, MT>
{
    fn write_proof(&self, out: &mut Vec<u8>) {
        use crate::core::proof_bytes::write_u32;
        match self {
            Self::BatchedOpen(proofs) => {
                write_u32(out, 0);
                write_u32(out, proofs.len() as u32);
                for proof in proofs {
                    proof.write_proof(out);
                }
            }
            Self::MultiOpen(proof) => {
                write_u32(out, 1);
                proof.write_proof(out);
            }
        }
    }
}

impl<K: Field + crate::core::proof::ProofEncodingField, MT: MerkleTree> crate::core::proof::Proof
    for SpeedySpartanAddrOpeningsBasefold<K, MT>
{
    crate::impl_proof_field_encoding!(K);

    fn read_from(reader: &mut crate::core::proof_bytes::ProofReader<'_>) -> Result<Self, Error> {
        match reader.read_u32()? {
            0 => {
                let mut proofs = Vec::new();
                for _ in 0..reader.read_u32()? as usize {
                    proofs.push(BatchedBasefoldProof::read_from(reader)?);
                }
                Ok(Self::BatchedOpen(proofs))
            }
            1 => Ok(Self::MultiOpen(
                HyperPlonkMultiOpenBasefoldProof::read_from(reader)?,
            )),
            tag => Err(format!("invalid SpeedySpartanAddrOpeningsBasefold tag {tag}").into()),
        }
    }

    fn proof_size_breakdown(&self) -> Vec<crate::core::proof::ProofSizeComponent> {
        use crate::core::proof::proof_component_with_breakdown;
        match self {
            Self::BatchedOpen(proofs) => proofs
                .iter()
                .enumerate()
                .map(|(i, proof)| proof_component_with_breakdown(format!("batched_{i}"), proof))
                .collect(),
            Self::MultiOpen(proof) => {
                vec![proof_component_with_breakdown("multi_open", proof)]
            }
        }
    }
}

#[derive(Clone)]
pub struct SpeedySpartanProofBasefold<K: Field, MT: MerkleTree> {
    pub zerocheck: SpeedySpartanZerocheckProof<K>,
    pub shout: SpeedySpartanShoutProof<K>,
    pub witness: BasefoldProof<K, MT>,
    pub witness_eval_claim: K,
    pub batched_addr: Vec<BatchedBasefoldProof<K, MT>>,
    pub batched_addr_eval_claims: Vec<Vec<K>>,
    pub multi_open: Option<HyperPlonkMultiOpenBasefoldProof<K, MT>>,
    pub multi_open_eval_claims: Vec<K>,
}

impl<K: Field, MT: MerkleTree> crate::core::proof_bytes::ProofBytes
    for SpeedySpartanProofBasefold<K, MT>
{
    fn write_proof(&self, out: &mut Vec<u8>) {
        use crate::core::proof_bytes::{write_field, write_field_slice, write_u32};
        self.zerocheck.write_proof(out);
        self.shout.write_proof(out);
        write_field(out, self.witness_eval_claim);
        self.witness.write_proof(out);
        write_u32(out, self.batched_addr.len() as u32);
        for (proof, claims) in self
            .batched_addr
            .iter()
            .zip(self.batched_addr_eval_claims.iter())
        {
            write_field_slice(out, claims);
            proof.write_proof(out);
        }
        write_u32(out, if self.multi_open.is_some() { 1 } else { 0 });
        if let Some(proof) = &self.multi_open {
            write_field_slice(out, &self.multi_open_eval_claims);
            proof.write_proof(out);
        }
    }
}

impl<K: Field + crate::core::proof::ProofEncodingField, MT: MerkleTree> crate::core::proof::Proof
    for SpeedySpartanProofBasefold<K, MT>
{
    crate::impl_proof_field_encoding!(K);

    fn read_from(reader: &mut crate::core::proof_bytes::ProofReader<'_>) -> Result<Self, Error> {
        let zerocheck = SpeedySpartanZerocheckProof::read_from(reader)?;
        let shout = SpeedySpartanShoutProof::read_from(reader)?;
        let witness_eval_claim = reader.read_field()?;
        let witness = BasefoldProof::read_from(reader)?;
        let mut batched_addr = Vec::new();
        let mut batched_addr_eval_claims = Vec::new();
        for _ in 0..reader.read_u32()? as usize {
            batched_addr_eval_claims.push(reader.read_field_slice()?);
            batched_addr.push(BatchedBasefoldProof::read_from(reader)?);
        }
        let (multi_open, multi_open_eval_claims) = if reader.read_u32()? != 0 {
            let claims = reader.read_field_slice()?;
            (
                Some(HyperPlonkMultiOpenBasefoldProof::read_from(reader)?),
                claims,
            )
        } else {
            (None, Vec::new())
        };
        Ok(Self {
            zerocheck,
            shout,
            witness,
            witness_eval_claim,
            batched_addr,
            batched_addr_eval_claims,
            multi_open,
            multi_open_eval_claims,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<crate::core::proof::ProofSizeComponent> {
        use crate::core::proof::{
            ProofSizeComponent, field_elements_breakdown, field_slice_breakdown,
            proof_component_with_breakdown,
        };
        let mut children = vec![
            proof_component_with_breakdown("zerocheck", &self.zerocheck),
            proof_component_with_breakdown("shout read-check", &self.shout),
            field_elements_breakdown::<K>("witness eval claim", 1),
            proof_component_with_breakdown("witness opening (basefold)", &self.witness),
        ];
        if !self.batched_addr.is_empty() {
            let batched: Vec<_> = self
                .batched_addr
                .iter()
                .zip(self.batched_addr_eval_claims.iter())
                .enumerate()
                .map(|(i, (proof, claims))| {
                    ProofSizeComponent::nested(
                        format!("addr chunk {i} batched opening"),
                        vec![
                            field_slice_breakdown::<K>("eval claims (A,B,C)", claims),
                            proof_component_with_breakdown("PCS opening", proof),
                        ],
                    )
                })
                .collect();
            children.push(ProofSizeComponent::nested(
                format!("batched addr openings ({} chunks)", self.batched_addr.len()),
                batched,
            ));
        }
        if let Some(proof) = &self.multi_open {
            children.push(ProofSizeComponent::nested(
                "hyperplonk multi-open (addr polys)",
                vec![
                    field_slice_breakdown::<K>("eval claims", &self.multi_open_eval_claims),
                    proof_component_with_breakdown("multi-open proof", proof),
                ],
            ));
        }
        children
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::proof_bytes::ProofBytes,
        field::{
            fermat::{Fp257, Fp65537},
            odd_prime_tower::OddPrimeTower16,
            trinomial_tower::{TrinomialTower8, TrinomialTower16},
        },
        iopp::{fri::DEFAULT_ORACLE_SKIP, merkle_tree::MerkleTreeKeccak},
        pcs::ring_switching::lift_unpacked_mle_coeffs,
        speedyspartan::compiler::circuit::{
            example_circuit_log_k_invalid, example_circuit_log_k_valid,
        },
        speedyspartan::{
            PCSBatchingStrategy,
            preprocessor::{PreprocessedCircuit, preprocess_circuit_basefold},
        },
    };
    use rand::{SeedableRng, rngs::StdRng};

    type MT = MerkleTreeKeccak;

    const INV_LOG_RATE: usize = 1;
    const NUM_FRI_QUERIES: usize = 10;
    const LOG_N_GATES: usize = 4;
    const VALID: bool = true;
    const INVALID: bool = false;
    const MULTI_OPEN: PCSBatchingStrategy = PCSBatchingStrategy::MultiOpen;
    const BATCH_OPEN: PCSBatchingStrategy = PCSBatchingStrategy::BatchedOpen;

    fn run_snark<F: Field, K: Field + ExtensionField<F>>(
        log_n_gates: usize,
        valid: bool,
        d: usize,
        pcs_batching_strategy: PCSBatchingStrategy,
    ) {
        let circuit = match valid {
            true => example_circuit_log_k_valid::<F, K>(log_n_gates),
            false => example_circuit_log_k_invalid::<F, K>(log_n_gates),
        };

        let mut rng = StdRng::seed_from_u64(0u64);
        let params = SpeedySpartanParams::<K> {
            inv_log_rate: INV_LOG_RATE,
            num_fri_queries: NUM_FRI_QUERIES,
            target_oracle_skip_arity: DEFAULT_ORACLE_SKIP,
            pcs_batching_strategy,
            encoding_scheme: crate::iopp::random_foldable_codes::RandomFoldableCode::new(
                ((log_n_gates * log_n_gates) / d) + 2,
                INV_LOG_RATE,
                &mut rng,
            ),
            d,
        };

        let lifted_witness = lift_unpacked_mle_coeffs(&circuit.z);

        // preprocess
        let preprocessed_circuit: PreprocessedCircuit<
            F,
            K,
            MT,
            Basefold<K, MT>,
            BatchedBasefold<K, MT>,
        > = preprocess_circuit_basefold::<F, K, MT, Basefold<K, MT>>(circuit, params.clone())
            .unwrap();

        // commit
        let prover =
            SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::commit(
                lifted_witness.clone(),
                &params,
            );

        let witness_commitment = prover.witness_commitment();
        // prove
        let proof =
            SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::prove(
                preprocessed_circuit.clone(),
                &lifted_witness,
                prover.basefold_witness,
                witness_commitment.clone(),
            )
            .unwrap();

        // save/load the proof before verifying the in memory proof
        let _proof_bytes = proof.proof_size_bytes();

        // verify the in memory proof
        let mut transcript = ProofTranscript::<K>::new();
        SpeedySpartanBasefold::<F, K, MT, Basefold<K, MT>, BatchedBasefold<K, MT>>::verify(
            &preprocessed_circuit,
            &proof,
            witness_commitment,
            &preprocessed_circuit.public_inputs,
            &params,
            &mut transcript,
        )
        .unwrap();
    }

    /// trinomial tower16, fp257, multi open, valid circuit, d=1
    #[test]
    fn test_speedy_spartan_d1_basefold_multi_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 1, MULTI_OPEN);
    }

    /// trinomial tower16, fp257, batch open, valid circuit, d=1
    #[test]
    fn test_speedy_spartan_d1_basefold_batch_open_trinomial_tower16_fp257_valid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, VALID, 1, BATCH_OPEN);
    }

    /// trinomial tower16, fp257, multi open, invalid circuit, d=1
    #[test]
    #[should_panic]
    fn test_speedy_spartan_d1_basefold_multi_open_trinomial_tower16_fp257_invalid() {
        run_snark::<Fp257, TrinomialTower16<Fp257>>(LOG_N_GATES, INVALID, 1, MULTI_OPEN);
    }
}
