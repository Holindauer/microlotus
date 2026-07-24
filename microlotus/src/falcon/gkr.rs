#[cfg(feature = "parallel")]
use crate::core::utils::PAR_THRESHOLD;
use crate::{
    core::{
        proof::{
            Proof, ProofEncodingField, ProofSizeComponent, field_elements_breakdown,
            proof_component_with_breakdown, sumcheck_round_msgs_breakdown,
        },
        proof_bytes::{ProofBytes, ProofReader},
        transcript::ProofTranscript,
        utils::{
            Error, eq_r_eval, eval_prev_mle, fold_mle_low_to_high, inner_product, tensor_expand,
        },
    },
    falcon::constants::{GKR_ROUND_MSG_LEN, LOG_J, NUM_ACC_LIMBS, NUM_LOOKUP_LIMBS},
    field::{
        falcon::Fp12289,
        field::Field,
        tower::odd_prime::{OddPrimeTowerExtension, OddPrimeTowerSubfield},
    },
    profile,
    sumcheck::sumcheck::check_round_msg_quadratic,
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// Terminal opening claims returned by verify, including FS-derived points.
#[derive(Clone, Debug)]
pub struct FalconGkrClaims<K: Field> {
    pub input_point: Vec<K>,
    pub input_claim: K,
    pub carry_claims: Vec<(usize, Vec<K>, K)>, // (layer_idx, point, value)
}

#[derive(Clone, Debug)]
pub struct FalconGkrAddLayerProof<K: Field> {
    pub round_msgs: Vec<Vec<K>>,
    pub prev_layer_eval: K,
}

impl<K: Field> ProofBytes for FalconGkrAddLayerProof<K> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        crate::core::proof_bytes::write_field_matrix(out, &self.round_msgs);
        crate::core::proof_bytes::write_field(out, self.prev_layer_eval);
    }
}

impl<K: Field + ProofEncodingField> Proof for FalconGkrAddLayerProof<K> {
    crate::impl_proof_field_encoding!(K);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        Ok(Self {
            round_msgs: reader.read_field_matrix()?,
            prev_layer_eval: reader.read_field()?,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        vec![
            sumcheck_round_msgs_breakdown::<K>("add-layer rounds", &self.round_msgs)
                .with_note("quadratic GKR layer reduction"),
            field_elements_breakdown::<K>("prev_layer_eval", 1),
        ]
    }
}

impl<K: Field> FalconGkrAddLayerProof<K> {
    pub fn proof_size_bytes(&self) -> usize {
        ProofBytes::proof_size_bytes(self)
    }
}

#[derive(Clone, Debug)]
pub struct FalconGkrCarryLayerProof<K: Field> {
    pub round_msgs: Vec<Vec<K>>,
    pub prev_accumulator_claim: K,
    pub carry_claim: K,
}

impl<K: Field> ProofBytes for FalconGkrCarryLayerProof<K> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        crate::core::proof_bytes::write_field_matrix(out, &self.round_msgs);
        crate::core::proof_bytes::write_field(out, self.prev_accumulator_claim);
        crate::core::proof_bytes::write_field(out, self.carry_claim);
    }
}

impl<K: Field + ProofEncodingField> Proof for FalconGkrCarryLayerProof<K> {
    crate::impl_proof_field_encoding!(K);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        Ok(Self {
            round_msgs: reader.read_field_matrix()?,
            prev_accumulator_claim: reader.read_field()?,
            carry_claim: reader.read_field()?,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        vec![
            sumcheck_round_msgs_breakdown::<K>("carry-layer rounds", &self.round_msgs)
                .with_note("quadratic carry propagation layer"),
            field_elements_breakdown::<K>("terminal claims (prev_acc, carry)", 2),
        ]
    }
}

impl<K: Field> FalconGkrCarryLayerProof<K> {
    pub fn proof_size_bytes(&self) -> usize {
        ProofBytes::proof_size_bytes(self)
    }
}

#[derive(Clone, Debug)]
pub enum FalconGkrLayerProof<K: Field> {
    Add(FalconGkrAddLayerProof<K>),
    Carry(FalconGkrCarryLayerProof<K>),
}

impl<K: Field> ProofBytes for FalconGkrLayerProof<K> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        match self {
            Self::Add(layer) => {
                out.push(0);
                layer.write_proof(out);
            }
            Self::Carry(layer) => {
                out.push(1);
                layer.write_proof(out);
            }
        }
    }
}

impl<K: Field + ProofEncodingField> Proof for FalconGkrLayerProof<K> {
    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        match reader.read_u8()? {
            0 => Ok(Self::Add(FalconGkrAddLayerProof::read_from(reader)?)),
            1 => Ok(Self::Carry(FalconGkrCarryLayerProof::read_from(reader)?)),
            tag => Err(format!("invalid FalconGkrLayerProof tag {tag}").into()),
        }
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        match self {
            Self::Add(layer) => vec![
                ProofSizeComponent::leaf("layer tag", 1).with_note("0 = add layer"),
                proof_component_with_breakdown("add layer", layer),
            ],
            Self::Carry(layer) => vec![
                ProofSizeComponent::leaf("layer tag", 1).with_note("1 = carry layer"),
                proof_component_with_breakdown("carry layer", layer),
            ],
        }
    }
}

impl<K: Field> FalconGkrLayerProof<K> {
    pub fn proof_size_bytes(&self) -> usize {
        ProofBytes::proof_size_bytes(self)
    }
}

/// GKR layer-reduction proof. Round messages and layer terminal eval claims are
/// stored; Fiat-Shamir challenge points are recoverable from the transcript.
#[derive(Clone, Debug)]
pub struct FalconGkrProof<K: Field> {
    pub output_claim: K,
    pub layer_proofs: Vec<FalconGkrLayerProof<K>>,
}

impl<K: Field> ProofBytes for FalconGkrProof<K> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        crate::core::proof_bytes::write_field(out, self.output_claim);
        crate::core::proof_bytes::write_u32(out, self.layer_proofs.len() as u32);
        for layer in &self.layer_proofs {
            layer.write_proof(out);
        }
    }
}

impl<K: Field + ProofEncodingField> Proof for FalconGkrProof<K> {
    crate::impl_proof_field_encoding!(K);

    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        let output_claim = reader.read_field()?;
        let mut layer_proofs = Vec::new();
        for _ in 0..reader.read_u32()? as usize {
            layer_proofs.push(FalconGkrLayerProof::read_from(reader)?);
        }
        Ok(Self {
            output_claim,
            layer_proofs,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        let mut children = vec![field_elements_breakdown::<K>("output_claim", 1)];
        for (i, layer) in self.layer_proofs.iter().enumerate() {
            children.push(ProofSizeComponent::nested(
                format!("layer {i}"),
                layer.proof_size_breakdown(),
            ));
        }
        children
    }
}

impl<K: Field> FalconGkrProof<K> {
    pub fn proof_size_bytes(&self) -> usize {
        ProofBytes::proof_size_bytes(self)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FalconGkrLayerType {
    Input,
    Add,
    Carry,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FalconGkrParams {
    pub q: usize,
    pub radix: usize,
    pub beta_squared: usize,
    pub n: usize,
    pub num_signatures: usize,
    pub mu: usize,
    pub k_decomp: usize,
    pub k_acc: usize,
    pub add_layers_per_carry: usize,
    pub num_add_layers: usize,
    pub num_carry_layers: usize,
}

impl FalconGkrParams {
    pub fn new(
        q: usize,
        radix: usize,
        beta_squared: usize,
        n: usize,
        num_signatures: usize,
    ) -> Self {
        profile!("FalconGkrParams::new");

        assert!(1 < radix && radix < q);
        assert!(beta_squared < q * q);
        assert!(n.is_power_of_two());
        assert!(num_signatures.is_power_of_two());

        // log_2 of N, n
        let nu = n.ilog2() as usize;
        let mu = num_signatures.ilog2() as usize;

        // For n = 2^ν there are 2n squared-coefficient inputs, so exactly ν + 1
        // pairwise-add layers are required to reduce them to one value.
        let num_add_layers = nu + 1;

        // The public squared-magnitude lookup table covers every Falcon field
        // residue (centered coefficient). Its maximum output is therefore the
        // square of the largest centered magnitude, not β².
        // The GKR accumulator must support the worst-case sum of 2n such table
        // outputs; the eventual norm predicate (outside GKR soundness today)
        // proves that the final accumulated value is below β².
        let max_centered_coeff = (q - 1) / 2;
        let max_lookup_value = (max_centered_coeff as u128) * (max_centered_coeff as u128);

        let k_decomp = radix_limbs(max_lookup_value, radix);

        let max_accumulator_value = (2 * n) as u128 * max_lookup_value;

        let k_acc = radix_limbs(max_accumulator_value, radix);

        assert_eq!(k_decomp, NUM_LOOKUP_LIMBS);
        assert_eq!(k_acc, NUM_ACC_LIMBS);
        assert_eq!(k_acc, k_decomp + 1);

        // determine the maximum number of times we can add F_q element which are
        // at most B-1 without a modular reduction. We want this to be >= 2 in
        // order to perform the add tree. If this assert fails, set B lower.
        let max_adds_no_carry = (q - 1) / (radix - 1);
        assert!(max_adds_no_carry >= 2);

        // The number of pairwise add layers that can be performed before a carry
        // must be invoked to prevent modular reduction.
        let add_layers_per_carry = max_adds_no_carry.ilog2() as usize;

        let num_carry_layers = num_add_layers.div_ceil(add_layers_per_carry);

        Self {
            q,
            radix,
            beta_squared,
            n,
            num_signatures,
            mu,
            k_decomp,
            k_acc,
            add_layers_per_carry,
            num_add_layers,
            num_carry_layers,
        }
    }

    /// Ordered circuit layer types, starting with [`FalconGkrLayerType::Input`].
    ///
    /// Layer 0 is the input. The final add layer is always followed by a
    /// carry layer, even when its add group is not full.
    pub fn layer_types(&self) -> Vec<FalconGkrLayerType> {
        profile!("FalconGkrParams::layer_types");

        let mut types = Vec::with_capacity(self.num_add_layers + self.num_carry_layers + 1);
        types.push(FalconGkrLayerType::Input);

        let mut adds_since_carry = 0;
        for add_idx in 0..self.num_add_layers {
            types.push(FalconGkrLayerType::Add);
            adds_since_carry += 1;

            // add a carry layer if needed or final layer
            let requires_carry = adds_since_carry == self.add_layers_per_carry;
            let is_final_add = add_idx + 1 == self.num_add_layers;
            if requires_carry || is_final_add {
                types.push(FalconGkrLayerType::Carry);
                adds_since_carry = 0;
            }
        }

        types
    }

    /// Circuit-layer indices at which pairwise adds occur.
    #[cfg(test)]
    fn add_layers(&self) -> Vec<usize> {
        self.layer_types()
            .iter()
            .enumerate()
            .filter_map(|(i, layer_type)| {
                matches!(layer_type, FalconGkrLayerType::Add).then_some(i)
            })
            .collect()
    }

    /// Circuit-layer indices at which carry propagation occurs.
    #[cfg(test)]
    fn carry_layers(&self) -> Vec<usize> {
        self.layer_types()
            .iter()
            .enumerate()
            .filter_map(|(i, layer_type)| {
                matches!(layer_type, FalconGkrLayerType::Carry).then_some(i)
            })
            .collect()
    }
}

/// Values for one GKR circuit layer, witness indexed as [signature][coeff][limb].
#[derive(Clone, Debug)]
pub struct FalconGkrLayer<F: Field = Fp12289> {
    pub layer_type: FalconGkrLayerType,
    pub values: Vec<Vec<Vec<F>>>,
    pub carries: Option<Vec<Vec<Vec<F>>>>,
}

#[derive(Clone, Debug)]
pub struct FalconGkrWitness<F: Field = Fp12289> {
    pub layers: Vec<FalconGkrLayer<F>>,
    /// Per-layer coefficient-position counts: input has `2n`; each add halves; carry keeps.
    pub position_lengths: Vec<usize>,
}

impl<F: OddPrimeTowerSubfield> FalconGkrWitness<F> {
    pub fn generate_witness(params: &FalconGkrParams, a0: &[F], a1: &[F], a2: &[F]) -> Self {
        profile!("FalconGkrWitness::generate_witness");

        // get layer types determined on parameters
        let layer_types = params.layer_types();
        let position_lengths = Self::layer_position_lengths(params);
        let mut layers = Vec::with_capacity(layer_types.len());

        // add input layer (limb decompositions)
        layers.push(Self::input_layer(params, a0, a1, a2));

        // generate outputs of each layer
        for &layer_type in &layer_types[1..] {
            let prev = &layers.last().unwrap().values;
            let next = match layer_type {
                FalconGkrLayerType::Add => Self::apply_add_layer(params, prev),
                FalconGkrLayerType::Carry => Self::apply_carry_layer(params, prev),
                FalconGkrLayerType::Input => unreachable!("input only at layer 0"),
            };
            layers.push(next);
        }

        Self {
            layers,
            position_lengths,
        }
    }

    /// Per-layer position lengths: input has `2n` slots; each add halves; carry keeps.
    pub fn layer_position_lengths(params: &FalconGkrParams) -> Vec<usize> {
        let types = params.layer_types();
        let mut pos = Vec::with_capacity(types.len());
        pos.push(2 * params.n);
        for &ty in &types[1..] {
            let prev = *pos.last().unwrap();
            pos.push(match ty {
                FalconGkrLayerType::Add => {
                    assert!(prev % 2 == 0, "add layer requires even position count");
                    prev / 2
                }
                FalconGkrLayerType::Carry => prev,
                FalconGkrLayerType::Input => unreachable!("input only at layer 0"),
            });
        }
        pos
    }

    /// Reconstructs squared l2 norm from topmost layer (over u128).
    pub fn final_squared_norms(&self, radix: usize) -> Vec<u128> {
        profile!("FalconGkrWitness::final_squared_norms");

        let output = &self.layers.last().expect("non-empty GKR witness").values;
        output
            .iter()
            .map(|signature| {
                assert_eq!(signature.len(), 1);
                signature[0]
                    .iter()
                    .rev()
                    .fold(0u128, |i, limb| i * radix as u128 + limb.to_u64() as u128)
            })
            .collect()
    }

    // builds the input layer from limb decomposition vectors
    fn input_layer(params: &FalconGkrParams, a0: &[F], a1: &[F], a2: &[F]) -> FalconGkrLayer<F> {
        profile!("input_layer_from_lookups");

        let n = params.n;

        // Layout: for each σ, coeffs are s0(σ, ·) ‖ s1(σ, ·).
        let mut values = Vec::with_capacity(params.num_signatures);
        for sigma in 0..params.num_signatures {
            let mut signature_values = Vec::with_capacity(2 * n);
            let signature_base = sigma * 2 * n;
            for position in 0..(2 * n) {
                let lookup_index = signature_base + position;
                signature_values.push(vec![
                    a0[lookup_index],
                    a1[lookup_index],
                    a2[lookup_index],
                    F::ZERO,
                ]);
            }
            values.push(signature_values);
        }

        FalconGkrLayer {
            layer_type: FalconGkrLayerType::Input,
            values,
            carries: None,
        }
    }

    /// Pairwise digit-add layer: each output is the sum of two neighboring elements in the input.
    fn apply_add_layer(params: &FalconGkrParams, prev: &[Vec<Vec<F>>]) -> FalconGkrLayer<F> {
        profile!("apply_add_layer");

        // output
        let mut values = Vec::with_capacity(prev.len());

        // iterate over each signature in the previous layer
        for signature in prev {
            assert_eq!(signature.len() % 2, 0);
            let mut next_signature = Vec::with_capacity(signature.len() / 2);

            // neighboring digit fold
            for pair in signature.chunks_exact(2) {
                let mut sum = Vec::with_capacity(params.k_acc);
                for limb_index in 0..params.k_acc {
                    // sum over matching limbs, for the pair
                    let value = pair[0][limb_index].to_u64() as usize
                        + pair[1][limb_index].to_u64() as usize;
                    assert!(value < params.q, "add layer reduced modulo q");
                    sum.push(F::from_canonical_u64(value as u64));
                }
                next_signature.push(sum);
            }
            values.push(next_signature);
        }

        FalconGkrLayer {
            layer_type: FalconGkrLayerType::Add,
            values,
            carries: None,
        }
    }

    /// Carry layer: normalize each limb tuple low-to-high by radix `B`.
    fn apply_carry_layer(params: &FalconGkrParams, prev: &[Vec<Vec<F>>]) -> FalconGkrLayer<F> {
        profile!("apply_carry_layer");

        // output layer has carries applied
        let mut values = Vec::with_capacity(prev.len());

        // carry values are computed for each signature
        let mut carry_values = Vec::with_capacity(prev.len());

        // iterate over each signature in the previous layer
        for signature in prev {
            let mut next_signature = Vec::with_capacity(signature.len());
            let mut signature_carries = Vec::with_capacity(signature.len());

            for limbs in signature {
                let mut normalized = Vec::with_capacity(params.k_acc);
                let mut carries = Vec::with_capacity(params.k_acc);
                let mut carry_in = 0usize;

                for &limb in limbs {
                    // carry quantities are the quantity needed to add to the next limb
                    // which is the factor of the radix that must be subtracted from the current limb
                    let value = limb.to_u64() as usize + carry_in;
                    let carry_out = value / params.radix;
                    normalized.push(F::from_canonical_u64((value % params.radix) as u64));
                    carries.push(F::from_canonical_u64(carry_out as u64));
                    carry_in = carry_out;
                }

                assert_eq!(carry_in, 0, "accumulator requires another limb");
                next_signature.push(normalized);
                signature_carries.push(carries);
            }

            values.push(next_signature);
            carry_values.push(signature_carries);
        }

        FalconGkrLayer {
            layer_type: FalconGkrLayerType::Carry,
            values,
            carries: Some(carry_values),
        }
    }
}

// determines the number of radix-B limbs to represent a max value
fn radix_limbs(mut max_value: u128, radix: usize) -> usize {
    let radix = radix as u128;
    let mut limbs = 1;
    while max_value >= radix {
        max_value /= radix;
        limbs += 1;
    }
    limbs
}

/// Prove layer reductions and return terminal input and carry opening claims.
impl<K: Field> FalconGkrProof<K> {
    pub fn prove<F>(
        params: &FalconGkrParams,
        witness: &FalconGkrWitness<F>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<FalconGkrProof<K>, Error>
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("FalconGkrProof::prove");

        let mut carry_claims = Vec::new();
        let mut layer_proofs = Vec::new();

        // TODO this is a bit of a hacky way to get this GKR prover working before
        // the full circuit is defined. The final layer is the collection of
        // l2 norms that are claimed to be computed by the circuit. This means
        // we have N l2 norms computed for each signature (each in limb decomposed form).
        // we ideally want this circuit to output a bit (pass v fail) for all signatures
        // at once. But for now, we will just sample a challenge point and open the
        // final layer over the challenge point. Note that this challenge point being
        // sampled is intended to be used for the final layer of computed l2 norms.
        // and this eval is over the sigma and j variables.
        let r_j = transcript.squeeze_field_vector(LOG_J);
        let r_sigma = transcript.squeeze_field_vector(params.mu);
        let mut current_point = [r_j.as_slice(), r_sigma.as_slice()].concat();
        let output_layer_idx = witness.layers.len() - 1;
        let final_vals = flatten_gkr_layer_base(&witness.layers[output_layer_idx].values, params);
        let mut current_claim = inner_product(
            &tensor_expand(&current_point),
            &final_vals.iter().copied().map(K::lift).collect::<Vec<_>>(),
        );
        let output_claim = current_claim;
        transcript.absorb_field_elm(current_claim);

        // iterate from the final layer to the input layer
        // final evaluation claim is wrt the input layer
        for previous_layer_idx in (0..witness.layers.len() - 1).rev() {
            let previous_layer = &witness.layers[previous_layer_idx];
            let current_layer = &witness.layers[previous_layer_idx + 1];

            match current_layer.layer_type {
                FalconGkrLayerType::Add => {
                    // add layers reduce witness size by half
                    debug_assert_eq!(
                        previous_layer.values[0].len(),
                        2 * current_layer.values[0].len()
                    );

                    let (next_claim, next_point, layer_proof) = Self::prove_add_sumcheck(
                        params,
                        previous_layer,
                        &current_point,
                        current_claim,
                        transcript,
                    );
                    current_claim = next_claim;
                    current_point = next_point;
                    layer_proofs.push(layer_proof);
                }
                FalconGkrLayerType::Carry => {
                    // carry layers do not reduce witness size
                    debug_assert_eq!(
                        previous_layer.values[0].len(),
                        current_layer.values[0].len()
                    );

                    let (next_claim, next_point, carry_claim, layer_proof) =
                        Self::prove_carry_sumcheck(
                            params,
                            previous_layer,
                            current_layer,
                            &current_point,
                            current_claim,
                            transcript,
                        );
                    current_claim = next_claim;
                    current_point = next_point;
                    // Carry claim branches into an auxiliary opening; the
                    // accumulator claim continues as `current_claim`.
                    carry_claims.push((previous_layer_idx + 1, current_point.clone(), carry_claim));
                    layer_proofs.push(layer_proof);
                }
                FalconGkrLayerType::Input => unreachable!("input is only layer 0"),
            }
        }

        Ok(FalconGkrProof {
            output_claim,
            layer_proofs,
        })
    }

    pub fn verify<F>(
        params: &FalconGkrParams,
        proof: &FalconGkrProof<K>,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<FalconGkrClaims<K>, Error>
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        profile!("FalconGkrProof::verify");

        let layer_types = params.layer_types();
        let pos_lens = FalconGkrWitness::<F>::layer_position_lengths(params);
        let num_layers = layer_types.len();
        let mut carry_claims = Vec::new();

        // TODO this is a bit of a hacky way to get this GKR verifier working before
        // the full circuit is defined. The final layer is the collection of
        // l2 norms that are claimed to be computed by the circuit. This means
        // we have N l2 norms computed for each signature (each in limb decomposed form).
        // we ideally want this circuit to output a bit (pass v fail) for all signatures
        // at once. But for now, we will just sample a challenge point and open the
        // final layer over the challenge point. Note that this challenge point being
        // sampled is intended to be used for the final layer of computed l2 norms.
        // and this eval is over the sigma and j variables.
        let r_j = transcript.squeeze_field_vector(LOG_J);
        let r_sigma = transcript.squeeze_field_vector(params.mu);
        let mut current_point = [r_j.as_slice(), r_sigma.as_slice()].concat();

        let mut current_claim = proof.output_claim;
        transcript.absorb_field_elm(proof.output_claim);

        // iterate from the input layer to the final layer
        // final evaluation claim is wrt the input layer
        for (previous_layer_idx, layer_proof) in (0..num_layers - 1)
            .rev()
            .zip(proof.layer_proofs.iter())
        {
            let current_layer_type = layer_types[previous_layer_idx + 1];
            let previous_position_count = pos_lens[previous_layer_idx];
            let previous_layer_len = params.k_acc * params.num_signatures * previous_position_count;
            let num_sumcheck_rounds = previous_layer_len.ilog2() as usize;

            match current_layer_type {
                FalconGkrLayerType::Add => {
                    let FalconGkrLayerProof::Add(layer_proof) = layer_proof else {
                        return Err("falcon GKR: expected add layer proof".into());
                    };
                    let FalconGkrAddLayerProof {
                        round_msgs,
                        prev_layer_eval,
                    } = layer_proof;
                    (current_claim, current_point) = Self::verify_add_sumcheck(
                        params,
                        &current_point,
                        current_claim,
                        num_sumcheck_rounds,
                        round_msgs,
                        *prev_layer_eval,
                        transcript,
                    )?;
                }
                FalconGkrLayerType::Carry => {
                    let FalconGkrLayerProof::Carry(layer_proof) = layer_proof else {
                        return Err("falcon GKR: expected carry layer proof".into());
                    };
                    let FalconGkrCarryLayerProof {
                        round_msgs,
                        prev_accumulator_claim,
                        carry_claim,
                    } = layer_proof;
                    let carry_claim_val;
                    (current_claim, current_point, carry_claim_val) =
                        Self::verify_carry_sumcheck::<F>(
                            params,
                            &current_point,
                            current_claim,
                            num_sumcheck_rounds,
                            round_msgs,
                            *prev_accumulator_claim,
                            *carry_claim,
                            transcript,
                        )?;
                    // carry claims are auxiliary eval claims beyond the final GKR claim
                    carry_claims.push((
                        previous_layer_idx + 1,
                        current_point.clone(),
                        carry_claim_val,
                    ));
                }
                FalconGkrLayerType::Input => unreachable!("input is only layer 0"),
            }
        }

        Ok(FalconGkrClaims {
            input_point: current_point,
            input_claim: current_claim,
            carry_claims,
        })
    }

    fn prove_add_sumcheck<F>(
        params: &FalconGkrParams,
        prev_layer: &FalconGkrLayer<F>,
        curr_point: &[K],
        curr_claim: K,
        transcript: &mut ProofTranscript<K>,
    ) -> (K, Vec<K>, FalconGkrLayerProof<K>)
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        // retrieve the input to this layer (output of previous layer) and lift to the extension field
        let mut layer_input = flatten_gkr_layer_base(&prev_layer.values, params)
            .into_iter()
            .map(K::lift)
            .collect::<Vec<K>>();

        let shared_prefix_len = LOG_J + params.mu;

        let mut folded_wiring = add_wiring_predicate_evals(curr_point, shared_prefix_len);

        let num_sumcheck_rounds = layer_input.len().ilog2() as usize;

        let mut challenges = Vec::with_capacity(num_sumcheck_rounds);
        let mut round_msgs = Vec::with_capacity(num_sumcheck_rounds);
        let mut claim = curr_claim;

        for _ in 0..num_sumcheck_rounds {
            let round_msg = round_msg_add(&folded_wiring, &layer_input);

            round_msgs.push(round_msg.to_vec());
            transcript.absorb_field_vec(&round_msg);

            let challenge = transcript.squeeze_field_elm();

            // compute next round claim
            claim = check_round_msg_quadratic(&round_msg, claim, challenge);

            // bind MLE vars
            fold_mle_low_to_high(&mut folded_wiring, challenge);
            fold_mle_low_to_high(&mut layer_input, challenge);

            challenges.push(challenge);
        }

        let prev_layer_eval = layer_input[0];

        transcript.absorb_field_elm(prev_layer_eval);

        (
            prev_layer_eval,
            challenges,
            FalconGkrLayerProof::Add(FalconGkrAddLayerProof {
                round_msgs,
                prev_layer_eval,
            }),
        )
    }

    fn prove_carry_sumcheck<F>(
        params: &FalconGkrParams,
        previous_layer: &FalconGkrLayer<F>,
        current_layer: &FalconGkrLayer<F>,
        current_point: &[K],
        current_claim: K,
        transcript: &mut ProofTranscript<K>,
    ) -> (K, Vec<K>, K, FalconGkrLayerProof<K>)
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        // retrieve the input to this layer (output of previous layer) and lift to the extension field
        let mut layer_input = flatten_gkr_layer_base(&previous_layer.values, params)
            .into_iter()
            .map(K::lift)
            .collect::<Vec<K>>();

        // retrieve carry values for this layer and lift to the extension field
        let mut folded_carry = flatten_gkr_layer_base(
            current_layer
                .carries
                .as_ref()
                .expect("carry layer stores carries"),
            params,
        )
        .into_iter()
        .map(K::lift)
        .collect::<Vec<K>>();

        let radix = K::lift(F::from_canonical_u64(params.radix as u64));

        // compute wiring predicate tables
        let (mut folded_equality_weight, mut folded_shift_weight) = (
            tensor_expand(current_point),
            carry_wiring_predicate_evals(current_point, LOG_J),
        );

        let num_sumcheck_rounds = layer_input.len().ilog2() as usize;
        let mut previous_point = Vec::with_capacity(num_sumcheck_rounds);
        let mut round_msgs = Vec::with_capacity(num_sumcheck_rounds);
        let mut running_claim = current_claim;

        // prove sumcheck rounds
        for _ in 0..num_sumcheck_rounds {
            let round_msg = round_msg_carry(
                &layer_input,
                &folded_carry,
                &folded_equality_weight,
                &folded_shift_weight,
                radix,
            );

            round_msgs.push(round_msg.to_vec());
            transcript.absorb_field_vec(&round_msg);

            let round_challenge = transcript.squeeze_field_elm();

            running_claim =
                check_round_msg_quadratic(&round_msg, running_claim, round_challenge);

            fold_mle_low_to_high(&mut layer_input, round_challenge);
            fold_mle_low_to_high(&mut folded_carry, round_challenge);
            fold_mle_low_to_high(&mut folded_equality_weight, round_challenge);
            fold_mle_low_to_high(&mut folded_shift_weight, round_challenge);

            previous_point.push(round_challenge);
        }
        let previous_accumulator_claim = layer_input[0];
        let carry_claim = folded_carry[0];

        transcript.absorb_field_elm(previous_accumulator_claim);
        transcript.absorb_field_elm(carry_claim);

        (
            previous_accumulator_claim,
            previous_point,
            carry_claim,
            FalconGkrLayerProof::Carry(FalconGkrCarryLayerProof {
                round_msgs,
                prev_accumulator_claim: previous_accumulator_claim,
                carry_claim,
            }),
        )
    }

    fn verify_add_sumcheck(
        params: &FalconGkrParams,
        current_point: &[K],
        mut claim: K,
        num_sumcheck_rounds: usize,
        round_msgs: &[Vec<K>],
        prev_layer_eval: K,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(K, Vec<K>), Error> {
        let shared_prefix_len = LOG_J + params.mu;
        let child_bit_index = shared_prefix_len;
        let mut previous_point = Vec::with_capacity(num_sumcheck_rounds);

        // verify sumcheck rounds
        for round_msg in round_msgs {
            assert_eq!(round_msg.len(), GKR_ROUND_MSG_LEN);
            transcript.absorb_field_vec(round_msg);
            let round_challenge = transcript.squeeze_field_elm();
            claim = check_round_msg_quadratic(round_msg, claim, round_challenge);
            previous_point.push(round_challenge);
        }

        // W_add(r, ρ) = eq(r⁽⁰⁾, ρ) + eq(r⁽¹⁾, ρ), where the child bit is
        // inserted at `child_bit_index` (only that coordinate differs).
        let insert_bit = |bit: K| {
            current_point[..child_bit_index]
                .iter()
                .copied()
                .chain(std::iter::once(bit))
                .chain(current_point[child_bit_index..].iter().copied())
                .collect()
        };

        // check consistency of final sc claim with eval claims
        let left_point: Vec<K> = insert_bit(K::ZERO);
        let right_point: Vec<K> = insert_bit(K::ONE);
        let wiring_at_previous_point =
            eq_r_eval(&left_point, &previous_point) + eq_r_eval(&right_point, &previous_point);
        let previous_claim = prev_layer_eval;
        transcript.absorb_field_elm(prev_layer_eval);

        assert_eq!(claim, wiring_at_previous_point * previous_claim);

        Ok((previous_claim, previous_point))
    }

    fn verify_carry_sumcheck<F>(
        params: &FalconGkrParams,
        current_point: &[K],
        mut claim: K,
        num_sumcheck_rounds: usize,
        round_msgs: &[Vec<K>],
        prev_accumulator_claim: K,
        carry_claim: K,
        transcript: &mut ProofTranscript<K>,
    ) -> Result<(K, Vec<K>, K), Error>
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        let radix = K::lift(F::from_canonical_u64(params.radix as u64));
        let mut previous_point = Vec::with_capacity(num_sumcheck_rounds);

        // verify sumcheck rounds
        for round_msg in round_msgs {
            assert_eq!(round_msg.len(), GKR_ROUND_MSG_LEN);
            transcript.absorb_field_vec(round_msg);
            let round_challenge = transcript.squeeze_field_elm();
            claim = check_round_msg_quadratic(round_msg, claim, round_challenge);
            previous_point.push(round_challenge);
        }

        let previous_accumulator_claim = prev_accumulator_claim;
        let carry_claim_val = carry_claim;
        transcript.absorb_field_elm(prev_accumulator_claim);
        transcript.absorb_field_elm(carry_claim);

        // check consistency of final sc claim with eval claims
        let eq_r = eq_r_eval(current_point, &previous_point);
        let shift_w_r = eval_prev_mle(&current_point[..LOG_J], &previous_point[..LOG_J])
            * eq_r_eval(&current_point[LOG_J..], &previous_point[LOG_J..]);

        assert_eq!(
            claim,
            eq_r * (previous_accumulator_claim - radix * carry_claim_val) + shift_w_r * carry_claim_val
        );

        Ok((previous_accumulator_claim, previous_point, carry_claim_val))
    }
}

/// In GKR, we start at the output and work backwards to the input. For any particular circuit
/// layer, the forward circuit has an input/previous-layer witness of size 2^n and an
/// output/current-layer witness of size 2^(n-1) for a 2-fan-in gate. So, in the GKR sumcheck
/// order, the witness for the current round (size 2^(n-1)) is 2x smaller than the witness for
/// the next round down (size 2^n).
///
/// If we want to express the wiring for a 2-fan-in gate which folds neighboring input values
/// with addition, first observe that the challenge point provided for the current layer has
/// n-1 elements, but the next layer down is an MLE in n elements.
///
/// Let the witness for the current layer be ~Val_i(x_1, ..., x_{n-1}), and the witness for the
/// next layer down is ~Val_{i+1}(y_1, ..., y_n). To express ~Val_i in terms of ~Val_{i+1}, we
/// fix the first variable of the coefficient-index portion (the child bit inserted after
/// `limb || sigma`, i.e. at `shared_prefix_len`) to 0 and 1 and linearly combine
///
/// ~Val_{i}(x_1, ..., x_{n-1}) = ~Val_{i+1}(0, x_1, ..., x_{n-1}) + ~Val_{i+1}(1, x_1, ..., x_{n-1})
///
///
/// Which can also be expressed
///
///
/// ~Val_{i}(x_1, ..., x_{n-1}) =
///     \sum_y Val_{i+1}(y_1, ..., y_n) * (~eq(<0, x_1, ..., x_{n-1}>, y) + ~eq(<1, x_1, ..., x_{n-1}>, y))
///
/// The linear combination of eqs is the wiring predicate for the add layer
///
/// add_i(y) = (~eq(<0, x_1, ..., x_{n-1}>, y) + ~eq(<1, x_1, ..., x_{n-1}>, y))
///
/// The challenge provided by the previous layer is r \in K^{n-1}. So, we can represent the
/// wiring predicate in this fashion by inserting a 0 and 1 into r, bringing it up to n elements
/// and taking the tensor expansion of those elements to product the two eq tables in the linear
/// combination. In our case, we only want to accumulate neighboring values of the coefficient
/// index, so we apply this to the coefficient index variables only.
///
/// This can also be thought of as a simpler way to construct ~eq(r, x) + ~next(r, x)
fn add_wiring_predicate_evals<K: Field>(current_point: &[K], shared_prefix_len: usize) -> Vec<K> {
    let insert_bit = |bit: K| {
        current_point[..shared_prefix_len]
            .iter()
            .copied()
            .chain(std::iter::once(bit))
            .chain(current_point[shared_prefix_len..].iter().copied())
            .collect::<Vec<K>>()
    };
    let left_eq = tensor_expand(&insert_bit(K::ZERO));
    let right_eq = tensor_expand(&insert_bit(K::ONE));
    left_eq
        .into_iter()
        .zip(right_eq)
        .map(|(l, r)| l + r)
        .collect()
}

/// Carry propagation does not change the witness size after it is applied.
///
/// ~Val_i(j, sigma, i) =
///     ~Val_{i+1}(j, sigma, i)
///     - radix * ~C(j, sigma, i)
///     + ~PartialDownShift(C)(j, sigma, i)
///
/// Where the downshift is applied to the j variable of the carry vector ~C.
/// The only nontrivial shifted wiring predicate needed is the prev MLE multiplied by the
/// eq for the remaining variables. The same-index terms use the ordinary eq predicate.
///
/// ~PartialDownShift(C)(j', sigma', i') =
///     \sum_{j, sigma, i} prev(j', j)
///         * eq((sigma', i'), (sigma, i))
///         * C(j, sigma, i)
///
/// At j' = 0, prev(j', j) is zero for every j, so the first limb has no incoming carry.
fn carry_wiring_predicate_evals<K: Field>(r: &[K], log_j: usize) -> Vec<K> {
    // extract the j variables from the point, as well as the rest
    let r_j = &r[..log_j];
    let r_rest = &r[log_j..];

    // eq of the non-j variables
    let eq_rest = tensor_expand(r_rest);

    // length of the j variables
    let j_len = 1 << log_j;

    // evals of prev across the j variables
    let w_js: Vec<K> = (0..j_len)
        .map(|j| eval_prev_mle(r_j, &bits_le(j, log_j)))
        .collect();

    // product of the prev mle and the eq and prev
    let mut weight = vec![K::ZERO; j_len * eq_rest.len()];
    let fill_block = |block: &mut [K], e: K| {
        for j in 0..j_len {
            block[j] = w_js[j] * e;
        }
    };
    weight
        .chunks_mut(j_len)
        .zip(eq_rest.iter())
        .for_each(|(block, &e)| fill_block(block, e));

    weight
}

/// Degree-2 round msg for ~Val(r, x) = ~val(.) * (~eq(r, x) + ~next(r, x))
fn round_msg_add<K: Field>(wiring: &[K], previous_layer_values: &[K]) -> [K; GKR_ROUND_MSG_LEN] {
    assert_eq!(wiring.len(), previous_layer_values.len());
    assert!(wiring.len().is_power_of_two());

    let (mut g0, mut g1, mut g2) = (K::ZERO, K::ZERO, K::ZERO);
    for pair_index in 0..(wiring.len() / 2) {
        let idx0 = 2 * pair_index;
        let idx1 = idx0 + 1;

        let eq0 = wiring[idx0];
        let eq1 = wiring[idx1];
        let eq2 = eq1 + (eq1 - eq0);

        let val0 = previous_layer_values[idx0];
        let val1 = previous_layer_values[idx1];
        let val2 = val1 + (val1 - val0);

        g0 += eq0 * val0;
        g1 += eq1 * val1;
        g2 += eq2 * val2;
    }

    [g0, g1, g2]
}

/// Degree-2 round message for
///
/// ~Val_i(j, sigma, i) =
///     ~Val_{i+1}(j, sigma, i)
///     - radix * ~C(j, sigma, i)
///     + ~PartialDownShift(C)(j, sigma, i)
fn round_msg_carry<K: Field>(
    accumulator: &[K],
    carry: &[K],
    equality_weight: &[K],
    shift_weight: &[K],
    radix: K,
) -> [K; GKR_ROUND_MSG_LEN] {
    assert_eq!(accumulator.len(), carry.len());
    assert_eq!(accumulator.len(), equality_weight.len());
    assert_eq!(accumulator.len(), shift_weight.len());
    assert!(accumulator.len().is_power_of_two());

    let mut g0 = K::ZERO;
    let mut g1 = K::ZERO;
    let mut g2 = K::ZERO;

    for pair_index in 0..(accumulator.len() / 2) {
        let idx0 = 2 * pair_index;
        let idx1 = idx0 + 1;

        let acc0 = accumulator[idx0];
        let acc1 = accumulator[idx1];
        let acc2 = acc1 + (acc1 - acc0);

        let carry0 = carry[idx0];
        let carry1 = carry[idx1];
        let carry2 = carry1 + (carry1 - carry0);

        let eq0 = equality_weight[idx0];
        let eq1 = equality_weight[idx1];
        let eq2 = eq1 + (eq1 - eq0);

        let shift0 = shift_weight[idx0];
        let shift1 = shift_weight[idx1];
        let shift2 = shift1 + (shift1 - shift0);

        g0 += eq0 * (acc0 - radix * carry0) + shift0 * carry0;
        g1 += eq1 * (acc1 - radix * carry1) + shift1 * carry1;
        g2 += eq2 * (acc2 - radix * carry2) + shift2 * carry2;
    }

    [g0, g1, g2]
}

pub fn flatten_gkr_layer_base<F: OddPrimeTowerSubfield>(
    values: &[Vec<Vec<F>>],
    params: &FalconGkrParams,
) -> Vec<F> {
    let n_sigma = values.len();
    let n_pos = values[0].len();
    let k = params.k_acc;
    let mut out = vec![F::ZERO; k * n_sigma * n_pos];
    for (pos, block) in out.chunks_mut(k * n_sigma).enumerate() {
        for sigma in 0..n_sigma {
            let row = &values[sigma][pos];
            assert_eq!(row.len(), k);
            block[k * sigma..k * (sigma + 1)].copy_from_slice(row);
        }
    }
    out
}

fn bits_le<K: Field>(value: usize, nbits: usize) -> Vec<K> {
    (0..nbits)
        .map(|b| {
            if (value >> b) & 1 == 1 {
                K::ONE
            } else {
                K::ZERO
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::transcript::ProofTranscript,
        falcon::{
            algebraic_check::load_from_test_vectors,
            constants::{
                BETA_SQUARED, FALCON_Q, FALCON_RING_DEGREE, LOG_J, NUM_ACC_LIMBS, NUM_LOOKUP_LIMBS,
                RADIX,
            },
            logup::{build_logup_reads, s_at},
            lookup_table::{build_decomp_squared_norm_lookup_tables, squared_norm_decomp},
        },
        field::{
            FalconOddPrimeTower8, extension_field::ExtensionField, falcon::Fp12289, field::Field,
        },
    };
    use rand::{SeedableRng, rngs::StdRng};

    type K = FalconOddPrimeTower8;
    const TEST_N: usize = 32;

    fn falcon_squared_l2_norm<F: OddPrimeTowerSubfield>(s0: &[F], s1: &[F]) -> u128 {
        s0.iter()
            .chain(s1)
            .map(|coefficient| {
                let raw = coefficient.to_u64();
                let magnitude = raw.min(F::MODULUS_U64 - raw) as u128;
                magnitude * magnitude
            })
            .sum()
    }

    /// Add layer: `V_current(r) = ∑_v (eq(r‖0, v) + eq(r‖1, v)) · V_previous(v)`.
    #[test]
    fn test_add_layer_wiring() {
        type F = Fp12289;
        let mut rng = StdRng::seed_from_u64(0xADD_F01D);

        const PREV_LOG_LEN: usize = 8;
        let previous: Vec<F> = (0..(1 << PREV_LOG_LEN))
            .map(|_| F::random(&mut rng))
            .collect();
        // Child bit is LSB when `shared_prefix_len = 0`, so neighbors are (2p, 2p+1).
        let current: Vec<F> = (0..(previous.len() / 2))
            .map(|p| previous[2 * p] + previous[2 * p + 1])
            .collect();
        let current_ext: Vec<K> = current.iter().copied().map(K::lift).collect();
        let previous_ext: Vec<K> = previous.iter().copied().map(K::lift).collect();

        for _ in 0..32 {
            let r: Vec<K> = (0..(PREV_LOG_LEN - 1))
                .map(|_| K::random(&mut rng))
                .collect();
            let wiring = add_wiring_predicate_evals(&r, 0);
            assert_eq!(
                inner_product(&tensor_expand(&r), &current_ext),
                inner_product(&wiring, &previous_ext)
            );
        }
    }

    #[test]
    fn test_falcon_gkr_params_and_lookup_witness() {
        let max_lookup_value = ((FALCON_Q as usize - 1) / 2).pow(2);
        assert_eq!(
            radix_limbs(max_lookup_value as u128, RADIX),
            NUM_LOOKUP_LIMBS
        );
        assert_eq!(
            radix_limbs(
                (2 * FALCON_RING_DEGREE) as u128 * max_lookup_value as u128,
                RADIX,
            ),
            NUM_ACC_LIMBS
        );

        let witness = load_from_test_vectors(TEST_N);
        let params = FalconGkrParams::new(
            FALCON_Q as usize,
            RADIX,
            BETA_SQUARED,
            witness.ring_degree,
            witness.num_signers,
        );

        assert_eq!(params.k_decomp, NUM_LOOKUP_LIMBS);
        assert_eq!(params.k_acc, NUM_ACC_LIMBS);

        let s0 = witness
            .s0
            .iter()
            .flat_map(|r| r.iter().copied())
            .collect::<Vec<_>>();
        let s1 = witness
            .s1
            .iter()
            .flat_map(|r| r.iter().copied())
            .collect::<Vec<_>>();
        assert_eq!(s0.len(), params.num_signatures * params.n);

        let (t0, t1, t2) = build_decomp_squared_norm_lookup_tables();
        let (a0, a1, a2, _m) =
            build_logup_reads(&s0, &s1, witness.ring_degree, &t0, &t1, &t2).unwrap();
        assert_eq!(a0.len(), 2 * params.num_signatures * params.n);

        for i in 0..a0.len() {
            let si = s_at(&s0, &s1, witness.ring_degree, i);
            assert_eq!([a0[i], a1[i], a2[i]], squared_norm_decomp(si),);
        }

        let gkr_witness = FalconGkrWitness::generate_witness(&params, &a0, &a1, &a2);
        assert_eq!(gkr_witness.layers.len(), 14);
        assert_eq!(gkr_witness.layers[0].layer_type, FalconGkrLayerType::Input);
        for &layer in &params.add_layers() {
            assert_eq!(
                gkr_witness.layers[layer].layer_type,
                FalconGkrLayerType::Add
            );
        }
        for &layer in &params.carry_layers() {
            assert_eq!(
                gkr_witness.layers[layer].layer_type,
                FalconGkrLayerType::Carry
            );
            assert!(gkr_witness.layers[layer].carries.is_some());
        }

        let expected_squared_norms: Vec<u128> = witness
            .s0
            .iter()
            .zip(&witness.s1)
            .map(|(s0, s1)| falcon_squared_l2_norm(s0, s1))
            .collect();
        let gkr_squared_norms = gkr_witness.final_squared_norms(params.radix);

        assert_eq!(gkr_squared_norms, expected_squared_norms);
        assert!(
            gkr_squared_norms
                .iter()
                .all(|&norm| norm < params.beta_squared as u128)
        );
    }

    #[test]
    fn test_falcon_gkr_reduction_without_witness_on_verifier() {
        let witness = load_from_test_vectors(TEST_N);
        let params = FalconGkrParams::new(
            FALCON_Q as usize,
            RADIX,
            BETA_SQUARED,
            witness.ring_degree,
            witness.num_signers,
        );

        let s0 = witness
            .s0
            .iter()
            .flat_map(|r| r.iter().copied())
            .collect::<Vec<_>>();
        let s1 = witness
            .s1
            .iter()
            .flat_map(|r| r.iter().copied())
            .collect::<Vec<_>>();
        let (t0, t1, t2) = build_decomp_squared_norm_lookup_tables();
        let (a0, a1, a2, _m) =
            build_logup_reads(&s0, &s1, witness.ring_degree, &t0, &t1, &t2).unwrap();
        let gkr_witness = FalconGkrWitness::generate_witness(&params, &a0, &a1, &a2);

        let mut prover_transcript = ProofTranscript::<K>::new();
        let proved = FalconGkrProof::prove(&params, &gkr_witness, &mut prover_transcript).unwrap();

        assert_eq!(
            proved.layer_proofs.len(),
            params.num_add_layers + params.num_carry_layers,
        );

        let mut verifier_transcript = ProofTranscript::new();
        let verified = FalconGkrProof::verify::<Fp12289>(
            &params,
            &proved,
            &mut verifier_transcript,
        )
        .unwrap();
        assert_eq!(
            verified.carry_claims.len(),
            params.num_carry_layers,
            "one carry opening per carry layer"
        );
        assert_eq!(
            verified.input_point.len(),
            LOG_J + params.mu + params.num_add_layers
        );
        check_reduction_witness_bindings(&params, &gkr_witness, &verified).unwrap();

        // Flattening helper matches witness layout used by openings.
        let flat0 = flatten_gkr_layer_base(&gkr_witness.layers[0].values, &params);
        assert_eq!(
            flat0.len(),
            params.k_acc * params.num_signatures * 2 * params.n
        );
    }

    /// Check input and carry openings in `reduction` against the witness MLEs.
    fn check_reduction_witness_bindings<F, K>(
        params: &FalconGkrParams,
        witness: &FalconGkrWitness<F>,
        reduction: &FalconGkrClaims<K>,
    ) -> Result<(), Error>
    where
        F: OddPrimeTowerSubfield,
        K: OddPrimeTowerExtension<F>,
    {
        let input_vals = flatten_gkr_layer_base(&witness.layers[0].values, params);
        let input_eval = inner_product(
            &tensor_expand(&reduction.input_point),
            &input_vals.iter().copied().map(K::lift).collect::<Vec<_>>(),
        );
        if input_eval != reduction.input_claim {
            return Err("gkr input claim mismatch".into());
        }
        for &(layer_idx, ref point, value) in &reduction.carry_claims {
            let vals = flatten_gkr_layer_base(
                witness.layers[layer_idx]
                    .carries
                    .as_ref()
                    .expect("carry layer stores carries"),
                params,
            );
            let got = inner_product(
                &tensor_expand(point),
                &vals.iter().copied().map(K::lift).collect::<Vec<_>>(),
            );
            if got != value {
                return Err(format!("gkr carry opening mismatch at layer {layer_idx}").into());
            }
        }
        Ok(())
    }
}
