#[cfg(feature = "parallel")]
use crate::core::utils::PAR_THRESHOLD;
use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, lerp, tensor_expand},
    },
    field::field::Field,
    profile,
    sumcheck::sumcheck::{check_round_msg_cubic, deg3_inv6},
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// Rational sum projective addition operands
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProjectiveChildren<K: Field> {
    pub p_left: K,
    pub p_right: K,
    pub q_left: K,
    pub q_right: K,
}

#[derive(Clone, Debug, PartialEq, Eq)]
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
#[derive(Clone, Debug, PartialEq, Eq)]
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

/// Fused sumcheck state for one parent-hypercube index.
///
/// `u_left = p_left + λ·q_left` absorbs the batching challenge so the gate
/// kernel is `u_left·q_right + p_right·q_left`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FractionalRoundEntry<K: Field> {
    u_left: K,
    p_right: K,
    q_left: K,
    q_right: K,
    eq: K,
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

        if p_bottom.len() != q_bottom.len() {
            return Err(format!(
                "fractional GKR: p_bottom.len()={} != q_bottom.len()={}",
                p_bottom.len(),
                q_bottom.len()
            )
            .into());
        }
        if p_bottom.len() < 2 {
            return Err("fractional GKR: bottom layer length must be >= 2".into());
        }
        if !p_bottom.len().is_power_of_two() {
            return Err(format!(
                "fractional GKR: bottom layer length {} is not a power of two",
                p_bottom.len()
            )
            .into());
        }
        let expected_bottom_len = 1usize << (input_log + 1);
        if p_bottom.len() != expected_bottom_len {
            return Err(format!(
                "fractional GKR: bottom length {} disagrees with input_log={} (expected {})",
                p_bottom.len(),
                input_log,
                expected_bottom_len
            )
            .into());
        }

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
        debug_assert_eq!(local_layers.len(), input_log);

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

/// Affine evaluations of `a(t) = low + t·(high − low)` at `t ∈ {0,1,2,3}` using
/// only additions/subtractions (no generic field multiplication by `t`).
#[inline(always)]
fn affine_evals_0_1_2_3<K: Field>(low: K, high: K) -> [K; 4] {
    let two_high = high + high;
    let at_two = two_high - low;
    // 3·high − 2·low = (2·high − low) + high − low
    let at_three = at_two + high - low;
    [low, high, at_two, at_three]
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

    // C. Batch P and Q claims with lambda (same transcript position as before:
    // no absorb/squeeze occurs between sibling construction and this squeeze).
    let lambda = transcript.squeeze_field_elm();
    let mut running_claim = current_claim.p_claim + lambda * current_claim.q_claim;
    let inv6 = deg3_inv6::<K>();

    // Equality table for `current_claim.point` in high-to-low fold order, then
    // merge into a single fused round-state vector and drop the separate table.
    let eq_table = eq_table_for_high_to_low_folds(&current_claim.point);
    debug_assert_eq!(eq_table.len(), parent_len);

    let mut entries = Vec::with_capacity(parent_len);
    for x in 0..parent_len {
        let left = child_layer[2 * x];
        let right = child_layer[2 * x + 1];
        entries.push(FractionalRoundEntry {
            u_left: left.p + lambda * left.q,
            p_right: right.p,
            q_left: left.q,
            q_right: right.q,
            eq: eq_table[x],
        });
    }
    drop(eq_table);

    // Sumcheck rounds
    let mut round_msgs = Vec::with_capacity(num_rounds);
    let mut rho = Vec::with_capacity(num_rounds);
    for _ in 0..num_rounds {
        let g = round_msg_cubic_fused(&entries);
        transcript.absorb_field_vec(&g);

        let r_j = transcript.squeeze_field_elm();
        running_claim = check_round_msg_cubic(&g, running_claim, r_j, inv6);

        fold_fractional_round_entries(&mut entries, r_j);

        round_msgs.push(g);
        rho.push(r_j);
    }

    debug_assert_eq!(entries.len(), 1);
    let entry = entries[0];
    let p_left = entry.u_left - lambda * entry.q_left;
    let children = ProjectiveChildren {
        p_left,
        p_right: entry.p_right,
        q_left: entry.q_left,
        q_right: entry.q_right,
    };
    let expected = entry.eq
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

/// Round message by evaluating the cubic univariate at `{0,1,2,3}` on fused
/// state (`u_left` already absorbs `λ`).
///
/// ```text
/// g(t) += eq(t) * (u_left(t) * q_right(t) + p_right(t) * q_left(t))
/// ```
fn round_msg_cubic_fused<K: Field>(entries: &[FractionalRoundEntry<K>]) -> [K; 4] {
    profile!("fractional_gkr_round_msg_cubic_direct");

    debug_assert!(entries.len() >= 2 && entries.len().is_power_of_two());
    let half = entries.len() / 2;

    #[cfg(feature = "parallel")]
    if half >= PAR_THRESHOLD {
        return (0..half)
            .into_par_iter()
            .fold(
                || [K::ZERO; 4],
                |mut acc, i| {
                    profile!("fractional gkr round msg hot loop");
                    accumulate_pair_msg(&entries[i], &entries[i + half], &mut acc);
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
        profile!("fractional gkr round msg hot loop");
        accumulate_pair_msg(&entries[i], &entries[i + half], &mut acc);
    }
    acc
}

#[inline(always)]
fn accumulate_pair_msg<K: Field>(
    lo: &FractionalRoundEntry<K>,
    hi: &FractionalRoundEntry<K>,
    acc: &mut [K; 4],
) {
    let u = affine_evals_0_1_2_3(lo.u_left, hi.u_left);
    let p_r = affine_evals_0_1_2_3(lo.p_right, hi.p_right);
    let q_l = affine_evals_0_1_2_3(lo.q_left, hi.q_left);
    let q_r = affine_evals_0_1_2_3(lo.q_right, hi.q_right);
    let e = affine_evals_0_1_2_3(lo.eq, hi.eq);
    for t in 0..4 {
        let kernel = u[t] * q_r[t] + p_r[t] * q_l[t];
        acc[t] += e[t] * kernel;
    }
}

fn fold_fractional_round_entries<K: Field>(entries: &mut Vec<FractionalRoundEntry<K>>, r: K) {
    profile!("fold_mle_high_to_low");

    let half = entries.len() / 2;
    debug_assert!(entries.len() >= 2 && entries.len().is_power_of_two());
    let (low, high) = entries.split_at_mut(half);

    #[cfg(feature = "parallel")]
    if half >= PAR_THRESHOLD {
        low.par_iter_mut()
            .zip(high.par_iter())
            .with_min_len(PAR_THRESHOLD / 4)
            .for_each(|(lo, hi)| {
                lo.u_left = lerp(lo.u_left, hi.u_left, r);
                lo.p_right = lerp(lo.p_right, hi.p_right, r);
                lo.q_left = lerp(lo.q_left, hi.q_left, r);
                lo.q_right = lerp(lo.q_right, hi.q_right, r);
                lo.eq = lerp(lo.eq, hi.eq, r);
            });
        entries.truncate(half);
        return;
    }

    for (lo, hi) in low.iter_mut().zip(high.iter()) {
        lo.u_left = lerp(lo.u_left, hi.u_left, r);
        lo.p_right = lerp(lo.p_right, hi.p_right, r);
        lo.q_left = lerp(lo.q_left, hi.q_left, r);
        lo.q_right = lerp(lo.q_right, hi.q_right, r);
        lo.eq = lerp(lo.eq, hi.eq, r);
    }
    entries.truncate(half);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::utils::{fold_mle_high_to_low, inner_product, tensor_expand};
    use rand::{SeedableRng, rngs::StdRng};

    type K = crate::field::FalconOddPrimeTower8;

    /// Reference round-message using generic `lerp` at `{0,1,2,3}` and the
    /// unoptimized three-mul gate kernel (for equivalence testing only).
    fn round_msg_cubic_reference<K: Field>(
        p_left: &[K],
        p_right: &[K],
        q_left: &[K],
        q_right: &[K],
        eq: &[K],
        lambda: K,
    ) -> [K; 4] {
        debug_assert_eq!(p_left.len(), p_right.len());
        debug_assert_eq!(p_left.len(), q_left.len());
        debug_assert_eq!(p_left.len(), q_right.len());
        debug_assert_eq!(p_left.len(), eq.len());
        debug_assert!(p_left.len() >= 2 && p_left.len().is_power_of_two());

        let half = p_left.len() / 2;
        let two = K::ONE + K::ONE;
        let three = two + K::ONE;
        let ts = [K::ZERO, K::ONE, two, three];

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

    #[test]
    fn test_affine_evals_match_lerp() {
        let mut rng = StdRng::seed_from_u64(11);
        let two = K::ONE + K::ONE;
        let three = two + K::ONE;
        let ts = [K::ZERO, K::ONE, two, three];
        for _ in 0..200 {
            let low = K::random(&mut rng);
            let high = K::random(&mut rng);
            let got = affine_evals_0_1_2_3(low, high);
            for j in 0..4 {
                assert_eq!(got[j], lerp(low, high, ts[j]));
            }
        }
    }

    #[test]
    fn test_lambda_rewrite_identity() {
        let mut rng = StdRng::seed_from_u64(13);
        for _ in 0..200 {
            let p_l = K::random(&mut rng);
            let p_r = K::random(&mut rng);
            let q_l = K::random(&mut rng);
            let q_r = K::random(&mut rng);
            let lambda = K::random(&mut rng);
            let u_l = p_l + lambda * q_l;
            let rewritten = u_l * q_r + p_r * q_l;
            let original = p_l * q_r + p_r * q_l + lambda * q_l * q_r;
            assert_eq!(rewritten, original);
        }
    }

    #[test]
    fn test_round_msg_fused_matches_reference() {
        let mut rng = StdRng::seed_from_u64(23);
        for &log_n in &[1usize, 2, 3, 4, 6, 8] {
            let n = 1usize << log_n;
            for _seed_off in 0..4 {
                let p_left: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
                let p_right: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
                let q_left: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
                let q_right: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
                let eq: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
                let lambda = K::random(&mut rng);

                let entries: Vec<FractionalRoundEntry<K>> = (0..n)
                    .map(|i| FractionalRoundEntry {
                        u_left: p_left[i] + lambda * q_left[i],
                        p_right: p_right[i],
                        q_left: q_left[i],
                        q_right: q_right[i],
                        eq: eq[i],
                    })
                    .collect();

                let fused = round_msg_cubic_fused(&entries);
                let reference =
                    round_msg_cubic_reference(&p_left, &p_right, &q_left, &q_right, &eq, lambda);
                assert_eq!(fused, reference, "mismatch at log_n={log_n}");
            }
        }
    }

    #[test]
    fn test_fused_fold_matches_separate_folds() {
        let mut rng = StdRng::seed_from_u64(29);
        for &log_n in &[1usize, 2, 3, 5, 7] {
            let n = 1usize << log_n;
            let mut p_left: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
            let mut p_right: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
            let mut q_left: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
            let mut q_right: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
            let mut eq: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
            let lambda = K::random(&mut rng);

            let mut entries: Vec<FractionalRoundEntry<K>> = (0..n)
                .map(|i| FractionalRoundEntry {
                    u_left: p_left[i] + lambda * q_left[i],
                    p_right: p_right[i],
                    q_left: q_left[i],
                    q_right: q_right[i],
                    eq: eq[i],
                })
                .collect();

            let num_folds = log_n;
            for _ in 0..num_folds {
                let r = K::random(&mut rng);
                // Separate fold of u = p + λq via folding p and q then recombining.
                fold_mle_high_to_low(&mut p_left, r);
                fold_mle_high_to_low(&mut p_right, r);
                fold_mle_high_to_low(&mut q_left, r);
                fold_mle_high_to_low(&mut q_right, r);
                fold_mle_high_to_low(&mut eq, r);
                fold_fractional_round_entries(&mut entries, r);

                assert_eq!(entries.len(), p_left.len());
                for i in 0..entries.len() {
                    assert_eq!(entries[i].u_left, p_left[i] + lambda * q_left[i]);
                    assert_eq!(entries[i].p_right, p_right[i]);
                    assert_eq!(entries[i].q_left, q_left[i]);
                    assert_eq!(entries[i].q_right, q_right[i]);
                    assert_eq!(entries[i].eq, eq[i]);
                }
            }
        }
    }

    #[test]
    fn test_rejects_mismatched_bottom_lengths() {
        let mut transcript = ProofTranscript::new();
        let err = FractionalGkrProof::<K>::prove(
            &mut transcript,
            vec![K::ZERO; 4],
            vec![K::ONE; 8],
            2,
        )
        .unwrap_err();
        assert!(err.to_string().contains("p_bottom.len()"));
    }

    #[test]
    fn test_rejects_input_log_mismatch() {
        let mut transcript = ProofTranscript::new();
        let err = FractionalGkrProof::<K>::prove(
            &mut transcript,
            vec![K::ZERO; 8],
            vec![K::ONE; 8],
            1, // expects bottom length 4
        )
        .unwrap_err();
        assert!(err.to_string().contains("disagrees with input_log"));
    }

    #[test]
    fn test_deterministic_proofs_are_stable() {
        for &(seed, input_log) in &[(7u64, 3usize), (99, 5)] {
            let mut rng = StdRng::seed_from_u64(seed);
            let (p_bottom, q_bottom) = build_zero_sum_bottom(&mut rng, input_log);

            let mut t1 = ProofTranscript::new();
            let (proof1, claims1) =
                FractionalGkrProof::prove(&mut t1, p_bottom.clone(), q_bottom.clone(), input_log)
                    .unwrap();

            let mut t2 = ProofTranscript::new();
            let (proof2, claims2) =
                FractionalGkrProof::prove(&mut t2, p_bottom, q_bottom, input_log).unwrap();

            assert_eq!(proof1, proof2);
            assert_eq!(claims1, claims2);
        }
    }
}
