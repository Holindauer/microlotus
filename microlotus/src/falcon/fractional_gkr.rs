#[cfg(feature = "parallel")]
use crate::core::utils::PAR_THRESHOLD;
use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, fold_mle_high_to_low, lerp, tensor_expand},
    },
    field::field::Field,
    profile,
    sumcheck::sumcheck::{check_round_msg_cubic, deg3_inv6},
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// Rational sum projective addition operands
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct ProjectiveChildren<K: Field> {
    pub p_left: K,
    pub p_right: K,
    pub q_left: K,
    pub q_right: K,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct FractionalGkrLayerProof<K: Field> {
    pub round_msgs: Vec<[K; 4]>,
    pub p_left: K,
    pub p_right: K,
    pub q_left: K,
    pub q_right: K,
}

/// Projective fractional-sum GKR for LogUp*.
///
/// Bottom-layer values `(P[i], Q[i])` represent fractions `P[i]/Q[i]`. Each
/// binary gate computes projective addition:
///
/// ```text
/// parent.P = left.P * right.Q + right.P * left.Q
/// parent.Q = left.Q * right.Q
/// ```
///
/// so `parent.P/parent.Q = left.P/left.Q + right.P/right.Q`. The proof checks
/// that the tree root numerator is zero, then reduces parent claims down to
/// bottom-layer evaluations `(input_p_claim, input_q_claim)` at `input_point`.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct FractionalGkrProof<K: Field> {
    pub top: ProjectiveChildren<K>,
    pub local_layers: Vec<FractionalGkrLayerProof<K>>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FractionalGkrClaims<K: Field> {
    pub input_point: Vec<K>,
    pub input_p_claim: K,
    pub input_q_claim: K,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ProjectiveNode<K: Field> {
    p: K,
    q: K,
}

/// Evaluation claim on one circuit layer: `P(point) = p_claim`, `Q(point) = q_claim`.
/// Point is high-to-low fold order: `point[0]` is folded first (MSB).
struct LayerClaim<K: Field> {
    point: Vec<K>,
    p_claim: K,
    q_claim: K,
}

struct LayerReduction<K: Field> {
    proof: FractionalGkrLayerProof<K>,
    next_claim: LayerClaim<K>,
}

impl<K: Field> FractionalGkrProof<K> {
    pub fn prove(
        transcript: &mut ProofTranscript<K>,
        p_bottom: Vec<K>,
        q_bottom: Vec<K>,
        input_log: usize,
    ) -> Result<(Self, FractionalGkrClaims<K>), Error> {
        profile!("FractionalGkrProof::prove");

        // generate witness layers
        let layers = build_projective_tree(p_bottom, q_bottom);

        // Absorb length-2 layer, check root P/Q, sample mu_top → initial claim.
        let top_layer = layers.last().unwrap();
        let top = ProjectiveChildren {
            p_left: top_layer[0].p,
            p_right: top_layer[1].p,
            q_left: top_layer[0].q,
            q_right: top_layer[1].q,
        };
        transcript.absorb_field_elm(top.p_left);
        transcript.absorb_field_elm(top.p_right);
        transcript.absorb_field_elm(top.q_left);
        transcript.absorb_field_elm(top.q_right);

        let p_top = top.p_left * top.q_right + top.p_right * top.q_left;
        let q_top = top.q_left * top.q_right;

        assert_eq!(p_top, K::ZERO, "fractional GKR numerator is nonzero");
        assert_ne!(q_top, K::ZERO, "fractional GKR denominator product is zero");

        // sample challenge for top level claim
        let mu_top = transcript.squeeze_field_elm();
        let mut claim = LayerClaim {
            point: vec![mu_top],
            p_claim: lerp(top.p_left, top.p_right, mu_top),
            q_claim: lerp(top.q_left, top.q_right, mu_top),
        };

        // Prove each layer of the GKR circuit
        let mut local_layers = Vec::with_capacity(input_log);
        for child_layer in layers.iter().rev().skip(1) {
            let reduction = prove_layer(child_layer, claim, transcript)?;
            local_layers.push(reduction.proof);
            claim = reduction.next_claim;
        }

        // Sumcheck challenges are stored high-to-low; reverse so `input_point`
        // matches the usual low-to-high MLE / `tensor_expand` convention.
        let mut input_point = claim.point;
        input_point.reverse();

        Ok((
            Self { top, local_layers },
            FractionalGkrClaims {
                input_point,
                input_p_claim: claim.p_claim,
                input_q_claim: claim.q_claim,
            },
        ))
    }

    pub fn verify(
        transcript: &mut ProofTranscript<K>,
        proof: &Self,
        input_log: usize,
    ) -> FractionalGkrClaims<K> {
        profile!("FractionalGkrProof::verify");

        assert_eq!(proof.local_layers.len(), input_log);

        let top = &proof.top;
        transcript.absorb_field_elm(top.p_left);
        transcript.absorb_field_elm(top.p_right);
        transcript.absorb_field_elm(top.q_left);
        transcript.absorb_field_elm(top.q_right);

        let p_top = top.p_left * top.q_right + top.p_right * top.q_left;
        let q_top = top.q_left * top.q_right;
        assert_eq!(p_top, K::ZERO, "fractional GKR numerator is nonzero");
        assert_ne!(q_top, K::ZERO, "fractional GKR denominator product is zero");

        let mu_top = transcript.squeeze_field_elm();
        let mut claim = LayerClaim {
            point: vec![mu_top],
            p_claim: lerp(top.p_left, top.p_right, mu_top),
            q_claim: lerp(top.q_left, top.q_right, mu_top),
        };
        for layer in &proof.local_layers {
            claim = verify_layer(layer, claim, transcript);
        }

        let mut input_point = claim.point;
        input_point.reverse();

        FractionalGkrClaims {
            input_point,
            input_p_claim: claim.p_claim,
            input_q_claim: claim.q_claim,
        }
    }
}

pub(crate) fn active_prefix_weight<K: Field>(common_point: &[K], native_log: usize) -> K {
    common_point[native_log..]
        .iter()
        .fold(K::ONE, |acc, r| acc * (K::ONE - *r))
}

/// Build the projective addition tree. Entry 0 is the bottom layer; the last
/// entry has length 2 (the two children of the implicit root).
fn build_projective_tree<K: Field>(
    p_bottom: Vec<K>,
    q_bottom: Vec<K>,
) -> Vec<Vec<ProjectiveNode<K>>> {
    profile!("fractional_gkr_build_layers");

    let mut layers = vec![
        p_bottom
            .into_iter()
            .zip(q_bottom)
            .map(|(p, q)| ProjectiveNode { p, q })
            .collect::<Vec<_>>(),
    ];

    while layers.last().unwrap().len() > 2 {
        let child = layers.last().unwrap();
        let half = child.len() / 2;

        let parent = {
            #[cfg(feature = "parallel")]
            {
                if half >= PAR_THRESHOLD {
                    child
                        .par_chunks_exact(2)
                        .map(|pair| ProjectiveNode {
                            p: pair[0].p * pair[1].q + pair[1].p * pair[0].q,
                            q: pair[0].q * pair[1].q,
                        })
                        .collect()
                } else {
                    let mut parent = Vec::with_capacity(half);
                    for i in 0..half {
                        let left = child[2 * i];
                        let right = child[2 * i + 1];
                        parent.push(ProjectiveNode {
                            p: left.p * right.q + right.p * left.q,
                            q: left.q * right.q,
                        });
                    }
                    parent
                }
            }
            #[cfg(not(feature = "parallel"))]
            {
                let mut parent = Vec::with_capacity(half);
                for i in 0..half {
                    let left = child[2 * i];
                    let right = child[2 * i + 1];
                    parent.push(ProjectiveNode {
                        p: left.p * right.q + right.p * left.q,
                        q: left.q * right.q,
                    });
                }
                parent
            }
        };

        layers.push(parent);
    }
    layers
}

/// One layer of the GKR reduction: prove that `current_claim` on the parent
/// layer follows from the given child layer via projective addition gates.
fn prove_layer<K: Field>(
    child_layer: &[ProjectiveNode<K>],
    current_claim: LayerClaim<K>,
    transcript: &mut ProofTranscript<K>,
) -> Result<LayerReduction<K>, Error> {
    profile!("fractional_gkr_prove_projective_layer");

    let parent_len = child_layer.len() / 2;
    let num_rounds = parent_len.ilog2() as usize;
    assert_eq!(current_claim.point.len(), num_rounds);

    // A. Materialize sibling child tables over the parent hypercube index `x`.
    let mut p_left = Vec::with_capacity(parent_len);
    let mut p_right = Vec::with_capacity(parent_len);
    let mut q_left = Vec::with_capacity(parent_len);
    let mut q_right = Vec::with_capacity(parent_len);
    for x in 0..parent_len {
        p_left.push(child_layer[2 * x].p);
        p_right.push(child_layer[2 * x + 1].p);
        q_left.push(child_layer[2 * x].q);
        q_right.push(child_layer[2 * x + 1].q);
    }

    // B. Equality table for `current_claim.point` in high-to-low fold order.
    //    `point[0]` is the first folded variable (= MSB of the table index).
    //    `tensor_expand` places challenges[0] at the LSB, so reverse first.
    let mut eq_table = eq_table_for_high_to_low_folds(&current_claim.point);

    // C. Batch P and Q claims with lambda.
    let lambda = transcript.squeeze_field_elm();
    let mut running_claim = current_claim.p_claim + lambda * current_claim.q_claim;
    let inv6 = deg3_inv6::<K>();

    // Sumcheck rounds
    let mut round_msgs = Vec::with_capacity(num_rounds);
    let mut rho = Vec::with_capacity(num_rounds);
    for _ in 0..num_rounds {
        // compute and absorb round message
        let g = round_msg_cubic_direct(&p_left, &p_right, &q_left, &q_right, &eq_table, lambda);
        transcript.absorb_field_vec(&g);

        // sample challenge
        let r_j = transcript.squeeze_field_elm();

        // compute next round claim
        running_claim = check_round_msg_cubic(&g, running_claim, r_j, inv6);

        // bind variables
        #[cfg(feature = "parallel")]
        if p_left.len() >= PAR_THRESHOLD {
            rayon::join(
                || {
                    rayon::join(
                        || fold_mle_high_to_low(&mut p_left, r_j),
                        || fold_mle_high_to_low(&mut p_right, r_j),
                    )
                },
                || {
                    rayon::join(
                        || {
                            rayon::join(
                                || fold_mle_high_to_low(&mut q_left, r_j),
                                || fold_mle_high_to_low(&mut q_right, r_j),
                            )
                        },
                        || fold_mle_high_to_low(&mut eq_table, r_j),
                    )
                },
            );
        } else {
            fold_mle_high_to_low(&mut p_left, r_j);
            fold_mle_high_to_low(&mut p_right, r_j);
            fold_mle_high_to_low(&mut q_left, r_j);
            fold_mle_high_to_low(&mut q_right, r_j);
            fold_mle_high_to_low(&mut eq_table, r_j);
        }
        #[cfg(not(feature = "parallel"))]
        {
            fold_mle_high_to_low(&mut p_left, r_j);
            fold_mle_high_to_low(&mut p_right, r_j);
            fold_mle_high_to_low(&mut q_left, r_j);
            fold_mle_high_to_low(&mut q_right, r_j);
            fold_mle_high_to_low(&mut eq_table, r_j);
        }

        round_msgs.push(g);
        rho.push(r_j);
    }

    let children = ProjectiveChildren {
        p_left: p_left[0],
        p_right: p_right[0],
        q_left: q_left[0],
        q_right: q_right[0],
    };
    let expected = eq_table[0]
        * (children.p_left * children.q_right
            + children.p_right * children.q_left
            + lambda * children.q_left * children.q_right);

    debug_assert_eq!(running_claim, expected);

    // F. Fold left/right children into the next-layer claim.
    transcript.absorb_field_elm(children.p_left);
    transcript.absorb_field_elm(children.p_right);
    transcript.absorb_field_elm(children.q_left);
    transcript.absorb_field_elm(children.q_right);

    let mu = transcript.squeeze_field_elm();
    rho.push(mu);

    Ok(LayerReduction {
        proof: FractionalGkrLayerProof {
            round_msgs,
            p_left: children.p_left,
            p_right: children.p_right,
            q_left: children.q_left,
            q_right: children.q_right,
        },
        next_claim: LayerClaim {
            point: rho,
            p_claim: lerp(children.p_left, children.p_right, mu),
            q_claim: lerp(children.q_left, children.q_right, mu),
        },
    })
}

fn verify_layer<K: Field>(
    layer: &FractionalGkrLayerProof<K>,
    current_claim: LayerClaim<K>,
    transcript: &mut ProofTranscript<K>,
) -> LayerClaim<K> {
    profile!("fractional_gkr_verify_projective_layer");

    let num_rounds = layer.round_msgs.len();
    assert_eq!(current_claim.point.len(), num_rounds);

    let lambda = transcript.squeeze_field_elm();
    let mut running_claim = current_claim.p_claim + lambda * current_claim.q_claim;
    let inv6 = deg3_inv6::<K>();

    let mut rho = Vec::with_capacity(num_rounds);
    for g in &layer.round_msgs {
        transcript.absorb_field_vec(g);
        let r_j = transcript.squeeze_field_elm();
        running_claim = check_round_msg_cubic(g, running_claim, r_j, inv6);
        rho.push(r_j);
    }

    let children = ProjectiveChildren {
        p_left: layer.p_left,
        p_right: layer.p_right,
        q_left: layer.q_left,
        q_right: layer.q_right,
    };

    // Verifier has no equality table; evaluate eq(point, rho) directly.
    let eq_weight = eq_eval_high_to_low(&current_claim.point, &rho);
    let expected = eq_weight
        * (children.p_left * children.q_right
            + children.p_right * children.q_left
            + lambda * children.q_left * children.q_right);
    assert_eq!(
        running_claim, expected,
        "fractional GKR terminal sumcheck relation failed"
    );

    transcript.absorb_field_elm(children.p_left);
    transcript.absorb_field_elm(children.p_right);
    transcript.absorb_field_elm(children.q_left);
    transcript.absorb_field_elm(children.q_right);

    let mu = transcript.squeeze_field_elm();
    rho.push(mu);

    LayerClaim {
        point: rho,
        p_claim: lerp(children.p_left, children.p_right, mu),
        q_claim: lerp(children.q_left, children.q_right, mu),
    }
}

fn eq_table_for_high_to_low_folds<K: Field>(point: &[K]) -> Vec<K> {
    let mut rev = point.to_vec();
    rev.reverse();
    tensor_expand(&rev)
}

fn eq_eval_high_to_low<K: Field>(point: &[K], rho: &[K]) -> K {
    let mut acc = K::ONE;
    for (round, &r_j) in rho.iter().enumerate() {
        let z = point.get(round).copied().unwrap_or(K::ZERO);
        if round < point.len() {
            acc *= lerp(K::ONE - z, z, r_j);
        } else {
            acc *= K::ONE - r_j;
        }
    }
    acc
}

/// Round message by evaluating the cubic univariate at `{0,1,2,3}`.
///
/// For each pair `(i, i+half)`:
///
/// ```text
/// g(t) += eq(t) * (
///     p_left(t) * q_right(t)
///   + p_right(t) * q_left(t)
///   + lambda * q_left(t) * q_right(t)
/// )
/// ```
///
/// with each coordinate affinely interpolated between the low/high halves.
fn round_msg_cubic_direct<K: Field>(
    p_left: &[K],
    p_right: &[K],
    q_left: &[K],
    q_right: &[K],
    eq: &[K],
    lambda: K,
) -> [K; 4] {
    profile!("fractional_gkr_round_msg_cubic_direct");

    debug_assert_eq!(p_left.len(), p_right.len());
    debug_assert_eq!(p_left.len(), q_left.len());
    debug_assert_eq!(p_left.len(), q_right.len());
    debug_assert_eq!(p_left.len(), eq.len());
    debug_assert!(p_left.len() >= 2 && p_left.len().is_power_of_two());

    let half = p_left.len() / 2;
    let two = K::ONE + K::ONE;
    let three = two + K::ONE;
    let ts = [K::ZERO, K::ONE, two, three];

    #[cfg(feature = "parallel")]
    if half >= PAR_THRESHOLD {
        return (0..half)
            .into_par_iter()
            .fold(
                || [K::ZERO; 4],
                |mut acc, i| {
                    for (t_idx, &t) in ts.iter().enumerate() {
                        let p_l = lerp(p_left[i], p_left[i + half], t);
                        let p_r = lerp(p_right[i], p_right[i + half], t);
                        let q_l = lerp(q_left[i], q_left[i + half], t);
                        let q_r = lerp(q_right[i], q_right[i + half], t);
                        let e = lerp(eq[i], eq[i + half], t);
                        let kernel = p_l * q_r + p_r * q_l + lambda * q_l * q_r;
                        acc[t_idx] += e * kernel;
                    }
                    acc
                },
            )
            .reduce(
                || [K::ZERO; 4],
                |mut a, b| {
                    for j in 0..4 {
                        a[j] += b[j];
                    }
                    a
                },
            );
    }

    let mut acc = [K::ZERO; 4];
    for i in 0..half {
        for (t_idx, &t) in ts.iter().enumerate() {
            let p_l = lerp(p_left[i], p_left[i + half], t);
            let p_r = lerp(p_right[i], p_right[i + half], t);
            let q_l = lerp(q_left[i], q_left[i + half], t);
            let q_r = lerp(q_right[i], q_right[i + half], t);
            let e = lerp(eq[i], eq[i + half], t);
            let kernel = p_l * q_r + p_r * q_l + lambda * q_l * q_r;
            acc[t_idx] += e * kernel;
        }
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::utils::{fold_mle_high_to_low, inner_product, tensor_expand};
    use rand::{SeedableRng, rngs::StdRng};

    type K = crate::field::FalconOddPrimeTower8;

    /// dubious prover lie technique for testing
    enum GkrMutate {
        None,
        TopPLeft,
        LayerChild,
        RoundMsg,
    }

    fn build_random_zero_sum_rational(rng: &mut StdRng, n: usize) -> (Vec<K>, Vec<K>) {
        let mut p = (0..n).map(|_| K::random(rng)).collect::<Vec<_>>();
        let q = (0..n)
            .map(|_| {
                loop {
                    let v = K::random(rng);
                    if v != K::ZERO {
                        return v;
                    }
                }
            })
            .collect::<Vec<_>>();
        let mut sum = K::ZERO;
        for i in 0..n {
            sum += p[i] * q[i].invert();
        }
        p[0] -= sum * q[0];
        (p, q)
    }

    fn build_zero_sum_bottom(rng: &mut StdRng, input_log: usize) -> (Vec<K>, Vec<K>) {
        let n = 1usize << input_log;
        let (p, q) = build_random_zero_sum_rational(rng, n);
        let mut p_bottom = p;
        p_bottom.extend(vec![K::ZERO; n]);
        let mut q_bottom = q;
        q_bottom.extend(vec![K::ONE; n]);
        (p_bottom, q_bottom)
    }

    fn run_fractional_gkr(input_log: usize, mutate: GkrMutate) {
        let mut rng = StdRng::seed_from_u64(5);
        let (p_bottom, q_bottom) = build_zero_sum_bottom(&mut rng, input_log);

        let mut transcript = ProofTranscript::new();
        let (mut proof, claims) = FractionalGkrProof::prove(
            &mut transcript,
            p_bottom.clone(),
            q_bottom.clone(),
            input_log,
        )
        .unwrap();

        match mutate {
            GkrMutate::None => {}
            GkrMutate::TopPLeft => proof.top.p_left += K::ONE,
            GkrMutate::LayerChild => {
                let layer = proof.local_layers.last_mut().unwrap();
                layer.p_left += K::ONE;
            }
            GkrMutate::RoundMsg => {
                let layer = proof.local_layers.last_mut().unwrap();
                layer.round_msgs.last_mut().unwrap()[0] += K::ONE;
            }
        }

        let mut verifier_transcript = ProofTranscript::new();
        let verifier_claims =
            FractionalGkrProof::verify(&mut verifier_transcript, &proof, input_log);

        assert_eq!(claims, verifier_claims);

        let eq = tensor_expand(&claims.input_point);
        assert_eq!(claims.input_p_claim, inner_product(&p_bottom, &eq));
        assert_eq!(claims.input_q_claim, inner_product(&q_bottom, &eq));
    }

    #[test]
    fn test_fractional_gkr_prove_verify_valid() {
        run_fractional_gkr(4, GkrMutate::None);
    }

    #[test]
    fn test_fractional_gkr_several_input_logs() {
        for log in [1usize, 2, 3, 5, 6] {
            run_fractional_gkr(log, GkrMutate::None);
        }
    }

    #[test]
    #[should_panic]
    fn test_fractional_gkr_rejects_mutated_top() {
        run_fractional_gkr(2, GkrMutate::TopPLeft);
    }

    #[test]
    #[should_panic]
    fn test_fractional_gkr_rejects_mutated_layer_child() {
        run_fractional_gkr(2, GkrMutate::LayerChild);
    }

    #[test]
    #[should_panic]
    fn test_fractional_gkr_rejects_mutated_round_msg() {
        run_fractional_gkr(2, GkrMutate::RoundMsg);
    }

    #[test]
    fn test_eq_table_is_reversed_tensor_expand() {
        let mut rng = StdRng::seed_from_u64(17);
        for n in 1..=5 {
            let point: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
            let table = eq_table_for_high_to_low_folds(&point);
            let mut rev = point.clone();
            rev.reverse();
            assert_eq!(table, tensor_expand(&rev));
        }
    }

    #[test]
    fn test_folded_eq_table_matches_direct_eval() {
        let mut rng = StdRng::seed_from_u64(19);
        for n_rounds in 1..=5 {
            let point: Vec<K> = (0..n_rounds).map(|_| K::random(&mut rng)).collect();
            let mut eq = eq_table_for_high_to_low_folds(&point);
            let mut rho = Vec::new();
            for _ in 0..n_rounds {
                let r = K::random(&mut rng);
                fold_mle_high_to_low(&mut eq, r);
                rho.push(r);
            }
            assert_eq!(eq.len(), 1);
            assert_eq!(eq[0], eq_eval_high_to_low(&point, &rho));
        }
    }

    #[test]
    fn test_deterministic_claims_agree_prover_verifier() {
        // Fixed seed / sizes: prover and verifier must derive identical terminal
        // claims (transcript + proof semantics unchanged by the clarity refactor).
        for &(seed, input_log) in &[(1u64, 1usize), (2, 3), (3, 5), (42, 4)] {
            let mut rng = StdRng::seed_from_u64(seed);
            let (p_bottom, q_bottom) = build_zero_sum_bottom(&mut rng, input_log);

            let mut prover_transcript = ProofTranscript::new();
            let (proof, prover_claims) = FractionalGkrProof::prove(
                &mut prover_transcript,
                p_bottom.clone(),
                q_bottom.clone(),
                input_log,
            )
            .unwrap();

            let mut verifier_transcript = ProofTranscript::new();
            let verifier_claims =
                FractionalGkrProof::verify(&mut verifier_transcript, &proof, input_log);

            assert_eq!(prover_claims, verifier_claims);
            assert_eq!(
                prover_claims.input_p_claim,
                inner_product(&p_bottom, &tensor_expand(&prover_claims.input_point))
            );
            assert_eq!(
                prover_claims.input_q_claim,
                inner_product(&q_bottom, &tensor_expand(&prover_claims.input_point))
            );
        }
    }
}
