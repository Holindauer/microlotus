#[cfg(feature = "parallel")]
use crate::core::utils::PAR_THRESHOLD;
use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{fold_mle_high_to_low, lerp},
    },
    field::field::Field,
    profile,
    sumcheck::sumcheck::lagrange_quadratic,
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
    /// Gruen-factored round messages: the quadratic `k`, evaluated at `{0,1,2}`.
    /// The eq factor `ℓ_j` of each round is public, so it is not sent.
    pub round_msgs: Vec<[K; 3]>,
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
    ) -> (Self, FractionalGkrClaims<K>) {
        profile!("FractionalGkrProof::prove");

        let layers = build_projective_tree(p_bottom, q_bottom);

        let top = top_children(&layers);
        // absorb projective children
        transcript.absorb_field_elm(top.p_left);
        transcript.absorb_field_elm(top.p_right);
        transcript.absorb_field_elm(top.q_left);
        transcript.absorb_field_elm(top.q_right);

        let mu_top = transcript.squeeze_field_elm();
        let mut claim = next_layer_claim(&top, Vec::new(), mu_top);

        let mut local_layers = Vec::with_capacity(input_log);
        for child_layer in layers.iter().rev().skip(1) {
            let reduction = prove_layer(child_layer, claim, transcript);
            local_layers.push(reduction.proof);
            claim = reduction.next_claim;
        }

        let mut input_point = claim.point;
        input_point.reverse();

        (
            Self { top, local_layers },
            FractionalGkrClaims {
                input_point,
                input_p_claim: claim.p_claim,
                input_q_claim: claim.q_claim,
            },
        )
    }

    pub fn verify(
        transcript: &mut ProofTranscript<K>,
        proof: &Self,
        input_log: usize,
    ) -> FractionalGkrClaims<K> {
        profile!("FractionalGkrProof::verify");

        assert_eq!(proof.local_layers.len(), input_log,);

        let top = &proof.top;
        // absorb projective children
        transcript.absorb_field_elm(top.p_left);
        transcript.absorb_field_elm(top.p_right);
        transcript.absorb_field_elm(top.q_left);
        transcript.absorb_field_elm(top.q_right);
        check_zero_numerator(top);

        let mu_top = transcript.squeeze_field_elm();
        let mut claim = next_layer_claim(top, Vec::new(), mu_top);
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

/// Pairwise fractional-GKR layer: combined quadratic messages `M = M1 + γ M2`.
/// Children of both trees are kept so each next-layer claim can be recovered.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct BatchedFractionalGkrLayerProof<K: Field> {
    /// Gruen-factored round messages, RLC'd across the two instances.
    pub round_msgs: Vec<[K; 3]>,
    pub first: ProjectiveChildren<K>,
    pub second: ProjectiveChildren<K>,
}

/// Pairwise fractional-GKR used by batched LogUp*. See `logup_star` for the
/// two-instance protocol; Falcon-level batching semantics live in
/// `lookup_reduction`.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct BatchedFractionalGkrProof<K: Field> {
    pub top_first: ProjectiveChildren<K>,
    pub top_second: ProjectiveChildren<K>,
    pub local_layers: Vec<BatchedFractionalGkrLayerProof<K>>,
}

struct BatchedLayerReduction<K: Field> {
    proof: BatchedFractionalGkrLayerProof<K>,
    next_first: LayerClaim<K>,
    next_second: LayerClaim<K>,
}

impl<K: Field> BatchedFractionalGkrProof<K> {
    /// Prove two zero-numerator fractional GKR instances in lockstep.
    ///
    /// `batching_gamma` must already be bound (sampled after both witness
    /// relations / Y commitments). Challenges, including the source point, are
    /// sampled once and applied to both states.
    pub fn prove(
        transcript: &mut ProofTranscript<K>,
        p1: Vec<K>,
        q1: Vec<K>,
        p2: Vec<K>,
        q2: Vec<K>,
        input_log: usize,
        batching_gamma: K,
    ) -> (Self, FractionalGkrClaims<K>, FractionalGkrClaims<K>) {
        profile!("BatchedFractionalGkrProof::prove");

        assert!(p1.len() == p2.len() && q1.len() == q2.len() && p1.len() == q1.len(),);
        check_leaf_dims(&p1, &q1, input_log);

        let layers1 = build_projective_tree(p1, q1);
        let layers2 = build_projective_tree(p2, q2);
        assert_eq!(layers1.len(), layers2.len(),);

        let top_first = top_children(&layers1);
        let top_second = top_children(&layers2);
        // absorb projective children
        transcript.absorb_field_elm(top_first.p_left);
        transcript.absorb_field_elm(top_first.p_right);
        transcript.absorb_field_elm(top_first.q_left);
        transcript.absorb_field_elm(top_first.q_right);
        transcript.absorb_field_elm(top_second.p_left);
        transcript.absorb_field_elm(top_second.p_right);
        transcript.absorb_field_elm(top_second.q_left);
        transcript.absorb_field_elm(top_second.q_right);
        check_zero_numerator(&top_first);
        check_zero_numerator(&top_second);

        let mu_top = transcript.squeeze_field_elm();
        let mut claim1 = next_layer_claim(&top_first, Vec::new(), mu_top);
        let mut claim2 = next_layer_claim(&top_second, Vec::new(), mu_top);

        let mut local_layers = Vec::with_capacity(input_log);
        for (child1, child2) in layers1
            .iter()
            .rev()
            .skip(1)
            .zip(layers2.iter().rev().skip(1))
        {
            let reduction =
                prove_layer_pair(child1, child2, claim1, claim2, batching_gamma, transcript);
            local_layers.push(reduction.proof);
            claim1 = reduction.next_first;
            claim2 = reduction.next_second;
        }

        debug_assert_eq!(claim1.point, claim2.point);
        let mut input_point = claim1.point;
        input_point.reverse();

        (
            Self {
                top_first,
                top_second,
                local_layers,
            },
            FractionalGkrClaims {
                input_point: input_point.clone(),
                input_p_claim: claim1.p_claim,
                input_q_claim: claim1.q_claim,
            },
            FractionalGkrClaims {
                input_point,
                input_p_claim: claim2.p_claim,
                input_q_claim: claim2.q_claim,
            },
        )
    }

    pub fn verify(
        transcript: &mut ProofTranscript<K>,
        proof: &Self,
        input_log: usize,
        batching_gamma: K,
    ) -> (FractionalGkrClaims<K>, FractionalGkrClaims<K>) {
        profile!("BatchedFractionalGkrProof::verify");

        assert_eq!(
            proof.local_layers.len(),
            input_log,
            "batched fractional GKR: local layer count mismatch"
        );

        // absorb projective children
        transcript.absorb_field_elm(proof.top_first.p_left);
        transcript.absorb_field_elm(proof.top_first.p_right);
        transcript.absorb_field_elm(proof.top_first.q_left);
        transcript.absorb_field_elm(proof.top_first.q_right);
        transcript.absorb_field_elm(proof.top_second.p_left);
        transcript.absorb_field_elm(proof.top_second.p_right);
        transcript.absorb_field_elm(proof.top_second.q_left);
        transcript.absorb_field_elm(proof.top_second.q_right);
        check_zero_numerator(&proof.top_first);
        check_zero_numerator(&proof.top_second);

        let mu_top = transcript.squeeze_field_elm();
        let mut claim1 = next_layer_claim(&proof.top_first, Vec::new(), mu_top);
        let mut claim2 = next_layer_claim(&proof.top_second, Vec::new(), mu_top);
        for layer in &proof.local_layers {
            let (next1, next2) =
                verify_layer_pair(layer, claim1, claim2, batching_gamma, transcript);
            claim1 = next1;
            claim2 = next2;
        }

        debug_assert_eq!(claim1.point, claim2.point);
        let mut input_point = claim1.point;
        input_point.reverse();

        (
            FractionalGkrClaims {
                input_point: input_point.clone(),
                input_p_claim: claim1.p_claim,
                input_q_claim: claim1.q_claim,
            },
            FractionalGkrClaims {
                input_point,
                input_p_claim: claim2.p_claim,
                input_q_claim: claim2.q_claim,
            },
        )
    }
}

fn check_leaf_dims<K: Field>(p: &[K], q: &[K], input_log: usize) {
    let expected = 1usize
        .checked_shl((input_log + 1) as u32)
        .expect("fractional GKR: input_log too large");
    assert!(
        p.len() == expected && q.len() == expected,
        "fractional GKR: |P| and |Q| must equal 2^{{input_log+1}}"
    );
}

fn top_children<K: Field>(layers: &[Vec<ProjectiveNode<K>>]) -> ProjectiveChildren<K> {
    let top_layer = layers
        .last()
        .expect("fractional GKR: empty tree (leaf dims validated)");
    ProjectiveChildren {
        p_left: top_layer[0].p,
        p_right: top_layer[1].p,
        q_left: top_layer[0].q,
        q_right: top_layer[1].q,
    }
}

fn check_zero_numerator<K: Field>(top: &ProjectiveChildren<K>) {
    let p_top = top.p_left * top.q_right + top.p_right * top.q_left;
    let q_top = top.q_left * top.q_right;
    assert_eq!(p_top, K::ZERO, "fractional GKR numerator is nonzero");
    assert_ne!(q_top, K::ZERO, "fractional GKR denominator product is zero");
}

fn next_layer_claim<K: Field>(
    children: &ProjectiveChildren<K>,
    mut rho: Vec<K>,
    mu: K,
) -> LayerClaim<K> {
    rho.push(mu);
    LayerClaim {
        point: rho,
        p_claim: lerp(children.p_left, children.p_right, mu),
        q_claim: lerp(children.q_left, children.q_right, mu),
    }
}

fn gate_terminal<K: Field>(children: &ProjectiveChildren<K>, eq_weight: K, lambda: K) -> K {
    eq_weight
        * (children.p_left * children.q_right
            + children.p_right * children.q_left
            + lambda * children.q_left * children.q_right)
}

fn split_siblings<K: Field>(child_layer: &[ProjectiveNode<K>]) -> (Vec<K>, Vec<K>, Vec<K>, Vec<K>) {
    let parent_len = child_layer.len() / 2;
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
    (p_left, p_right, q_left, q_right)
}

/// Gruen eq-factoring for the layer sumchecks.
///
/// The layer claim is `Σ_x eq(z, x) k(x)` with `z = claim.point` (high-to-low)
/// and `k` the quadratic projective-addition kernel. Rather than folding `eq`
/// into the message — which makes it cubic — round `j` factors it:
///
/// ```text
/// g_j(t) = prefix_j · ℓ_j(t) · k_j(t),   ℓ_j(t) = (1−z_j) + (2z_j−1)t
/// k_j(t) = Σ_i eq_suffix_j(i) · k(r_{<j}, t, i)      (quadratic)
/// ```
///
/// with `prefix_j = Π_{i<j} lerp(1−z_i, z_i, r_i)`. Only `k_j` is sent, at
/// `{0,1,2}`; `ℓ_j` is public. Carrying the running claim *without* the eq
/// weight (`claim_j = Σ_{x≥j} eq_suffix · k`) makes both `prefix_j` and `ℓ_j(r)`
/// drop out of the bookkeeping: the round check is
/// `ℓ_j(0)k_j(0) + ℓ_j(1)k_j(1) == claim_j`, the update is `claim ← k_j(r_j)`,
/// and the terminal claim is the bare kernel `k(r)`.
mod gruen {
    use super::*;

    /// `eq_suffix_j = tensor_expand(reversed point[j+1..])`: the eq weights over
    /// the coordinates still unbound after round `j`. Built bottom-up so no
    /// division by `1 − z` is needed.
    pub(super) fn eq_suffix_tables<K: Field>(point: &[K]) -> Vec<Vec<K>> {
        let m = point.len();
        let mut tables = Vec::with_capacity(m.max(1));
        tables.push(vec![K::ONE]);
        for j in (0..m.saturating_sub(1)).rev() {
            let prev = tables.last().expect("gruen: non-empty suffix stack");
            let z = point[j + 1];
            let half = prev.len();
            let mut next = vec![K::ZERO; 2 * half];
            for i in 0..half {
                let hi = prev[i] * z;
                next[i] = prev[i] - hi;
                next[half + i] = hi;
            }
            tables.push(next);
        }
        tables.reverse();
        tables
    }

    /// `ℓ_j(0) k(0) + ℓ_j(1) k(1) == claim`, then `claim ← k(r)`.
    pub(super) fn check_round<K: Field>(g: &[K; 3], z: K, claim: K, r: K) -> K {
        assert_eq!(
            (K::ONE - z) * g[0] + z * g[1],
            claim,
            "fractional GKR: round message inconsistent with claim"
        );
        let (l0, l1, l2) = lagrange_quadratic::<K>(r);
        g[0] * l0 + g[1] * l1 + g[2] * l2
    }
}

fn fold_pq<K: Field>(
    p_left: &mut Vec<K>,
    p_right: &mut Vec<K>,
    q_left: &mut Vec<K>,
    q_right: &mut Vec<K>,
    r_j: K,
) {
    #[cfg(feature = "parallel")]
    if p_left.len() >= PAR_THRESHOLD {
        rayon::join(
            || {
                rayon::join(
                    || fold_mle_high_to_low(p_left, r_j),
                    || fold_mle_high_to_low(p_right, r_j),
                )
            },
            || {
                rayon::join(
                    || fold_mle_high_to_low(q_left, r_j),
                    || fold_mle_high_to_low(q_right, r_j),
                )
            },
        );
        return;
    }
    fold_mle_high_to_low(p_left, r_j);
    fold_mle_high_to_low(p_right, r_j);
    fold_mle_high_to_low(q_left, r_j);
    fold_mle_high_to_low(q_right, r_j);
}

/// Sibling P/Q tables for one projective layer. Single GKR owns one of these;
/// batched GKR owns two. Folding `eq` stays outside so the pair path folds it once.
struct LayerTables<K: Field> {
    p_left: Vec<K>,
    p_right: Vec<K>,
    q_left: Vec<K>,
    q_right: Vec<K>,
}

impl<K: Field> LayerTables<K> {
    fn from_children(child: &[ProjectiveNode<K>]) -> Self {
        let (p_left, p_right, q_left, q_right) = split_siblings(child);
        Self {
            p_left,
            p_right,
            q_left,
            q_right,
        }
    }

    #[cfg(feature = "parallel")]
    fn len(&self) -> usize {
        self.p_left.len()
    }

    fn round_msg(&self, eq_suffix: &[K], lambda: K) -> [K; 3] {
        round_msg_quadratic_direct(
            &self.p_left,
            &self.p_right,
            &self.q_left,
            &self.q_right,
            eq_suffix,
            lambda,
        )
    }

    fn fold(&mut self, r_j: K) {
        fold_pq(
            &mut self.p_left,
            &mut self.p_right,
            &mut self.q_left,
            &mut self.q_right,
            r_j,
        );
    }

    fn children(&self) -> ProjectiveChildren<K> {
        ProjectiveChildren {
            p_left: self.p_left[0],
            p_right: self.p_right[0],
            q_left: self.q_left[0],
            q_right: self.q_right[0],
        }
    }
}

fn fold_pair<K: Field>(t1: &mut LayerTables<K>, t2: &mut LayerTables<K>, r_j: K) {
    #[cfg(feature = "parallel")]
    if t1.len() >= PAR_THRESHOLD {
        rayon::join(|| t1.fold(r_j), || t2.fold(r_j));
        return;
    }
    t1.fold(r_j);
    t2.fold(r_j);
}

/// Lockstep layer: combined cubic messages, two underlying projective states.
fn prove_layer_pair<K: Field>(
    child1: &[ProjectiveNode<K>],
    child2: &[ProjectiveNode<K>],
    claim1: LayerClaim<K>,
    claim2: LayerClaim<K>,
    batching_gamma: K,
    transcript: &mut ProofTranscript<K>,
) -> BatchedLayerReduction<K> {
    profile!("batched_fractional_gkr_prove_projective_layer");

    assert_eq!(child1.len(), child2.len(),);
    assert_eq!(claim1.point, claim2.point,);

    let parent_len = child1.len() / 2;
    let num_rounds = parent_len.ilog2() as usize;
    assert_eq!(claim1.point.len(), num_rounds,);

    let mut t1 = LayerTables::from_children(child1);
    let mut t2 = LayerTables::from_children(child2);
    let eq_suffixes = gruen::eq_suffix_tables(&claim1.point);

    let lambda = transcript.squeeze_field_elm();
    let mut running_claim = (claim1.p_claim + lambda * claim1.q_claim)
        + batching_gamma * (claim2.p_claim + lambda * claim2.q_claim);

    let mut round_msgs = Vec::with_capacity(num_rounds);
    let mut rho = Vec::with_capacity(num_rounds);
    for (j, eq_suffix) in eq_suffixes.iter().enumerate().take(num_rounds) {
        #[cfg(feature = "parallel")]
        let (g1, g2) = if t1.len() >= PAR_THRESHOLD {
            rayon::join(
                || t1.round_msg(eq_suffix, lambda),
                || t2.round_msg(eq_suffix, lambda),
            )
        } else {
            (
                t1.round_msg(eq_suffix, lambda),
                t2.round_msg(eq_suffix, lambda),
            )
        };
        #[cfg(not(feature = "parallel"))]
        let (g1, g2) = (
            t1.round_msg(eq_suffix, lambda),
            t2.round_msg(eq_suffix, lambda),
        );
        // RLC the two quadratic round messages
        let g = [
            g1[0] + batching_gamma * g2[0],
            g1[1] + batching_gamma * g2[1],
            g1[2] + batching_gamma * g2[2],
        ];
        transcript.absorb_field_vec(&g);

        let r_j = transcript.squeeze_field_elm();
        running_claim = gruen::check_round(&g, claim1.point[j], running_claim, r_j);
        fold_pair(&mut t1, &mut t2, r_j);

        round_msgs.push(g);
        rho.push(r_j);
    }

    let first = t1.children();
    let second = t2.children();
    // The eq weight is carried by the per-round `ℓ_j` factors, so the terminal
    // claim is the bare kernel.
    let expected = gate_terminal(&first, K::ONE, lambda)
        + batching_gamma * gate_terminal(&second, K::ONE, lambda);
    debug_assert_eq!(running_claim, expected);

    // absorb projective children
    transcript.absorb_field_elm(first.p_left);
    transcript.absorb_field_elm(first.p_right);
    transcript.absorb_field_elm(first.q_left);
    transcript.absorb_field_elm(first.q_right);
    transcript.absorb_field_elm(second.p_left);
    transcript.absorb_field_elm(second.p_right);
    transcript.absorb_field_elm(second.q_left);
    transcript.absorb_field_elm(second.q_right);
    let mu = transcript.squeeze_field_elm();

    BatchedLayerReduction {
        proof: BatchedFractionalGkrLayerProof {
            round_msgs,
            first,
            second,
        },
        next_first: next_layer_claim(&first, rho.clone(), mu),
        next_second: next_layer_claim(&second, rho, mu),
    }
}

fn verify_layer_pair<K: Field>(
    layer: &BatchedFractionalGkrLayerProof<K>,
    claim1: LayerClaim<K>,
    claim2: LayerClaim<K>,
    batching_gamma: K,
    transcript: &mut ProofTranscript<K>,
) -> (LayerClaim<K>, LayerClaim<K>) {
    profile!("batched_fractional_gkr_verify_projective_layer");

    assert_eq!(claim1.point, claim2.point,);
    let num_rounds = layer.round_msgs.len();
    assert_eq!(claim1.point.len(), num_rounds,);

    let lambda = transcript.squeeze_field_elm();
    let mut running_claim = (claim1.p_claim + lambda * claim1.q_claim)
        + batching_gamma * (claim2.p_claim + lambda * claim2.q_claim);

    let mut rho = Vec::with_capacity(num_rounds);
    for (j, g) in layer.round_msgs.iter().enumerate() {
        transcript.absorb_field_vec(g);
        let r_j = transcript.squeeze_field_elm();
        running_claim = gruen::check_round(g, claim1.point[j], running_claim, r_j);
        rho.push(r_j);
    }

    let expected = gate_terminal(&layer.first, K::ONE, lambda)
        + batching_gamma * gate_terminal(&layer.second, K::ONE, lambda);
    assert_eq!(running_claim, expected,);

    // absorb projective children
    transcript.absorb_field_elm(layer.first.p_left);
    transcript.absorb_field_elm(layer.first.p_right);
    transcript.absorb_field_elm(layer.first.q_left);
    transcript.absorb_field_elm(layer.first.q_right);
    transcript.absorb_field_elm(layer.second.p_left);
    transcript.absorb_field_elm(layer.second.p_right);
    transcript.absorb_field_elm(layer.second.q_left);
    transcript.absorb_field_elm(layer.second.q_right);
    let mu = transcript.squeeze_field_elm();

    (
        next_layer_claim(&layer.first, rho.clone(), mu),
        next_layer_claim(&layer.second, rho, mu),
    )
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
) -> LayerReduction<K> {
    profile!("fractional_gkr_prove_projective_layer");

    let parent_len = child_layer.len() / 2;
    let num_rounds = parent_len.ilog2() as usize;
    assert_eq!(current_claim.point.len(), num_rounds,);

    let mut tables = LayerTables::from_children(child_layer);
    // `point[0]` is folded first (MSB), and pairs with `eq_suffixes[0]` over the
    // coordinates below it.
    let eq_suffixes = gruen::eq_suffix_tables(&current_claim.point);

    let lambda = transcript.squeeze_field_elm();
    let mut running_claim = current_claim.p_claim + lambda * current_claim.q_claim;

    let mut round_msgs = Vec::with_capacity(num_rounds);
    let mut rho = Vec::with_capacity(num_rounds);
    for (j, eq_suffix) in eq_suffixes.iter().enumerate().take(num_rounds) {
        let g = tables.round_msg(eq_suffix, lambda);
        transcript.absorb_field_vec(&g);

        let r_j = transcript.squeeze_field_elm();
        running_claim = gruen::check_round(&g, current_claim.point[j], running_claim, r_j);
        tables.fold(r_j);

        round_msgs.push(g);
        rho.push(r_j);
    }

    let children = tables.children();
    debug_assert_eq!(running_claim, gate_terminal(&children, K::ONE, lambda));

    // absorb projective children
    transcript.absorb_field_elm(children.p_left);
    transcript.absorb_field_elm(children.p_right);
    transcript.absorb_field_elm(children.q_left);
    transcript.absorb_field_elm(children.q_right);
    let mu = transcript.squeeze_field_elm();

    LayerReduction {
        proof: FractionalGkrLayerProof {
            round_msgs,
            p_left: children.p_left,
            p_right: children.p_right,
            q_left: children.q_left,
            q_right: children.q_right,
        },
        next_claim: next_layer_claim(&children, rho, mu),
    }
}

fn verify_layer<K: Field>(
    layer: &FractionalGkrLayerProof<K>,
    current_claim: LayerClaim<K>,
    transcript: &mut ProofTranscript<K>,
) -> LayerClaim<K> {
    profile!("fractional_gkr_verify_projective_layer");

    let num_rounds = layer.round_msgs.len();
    assert_eq!(current_claim.point.len(), num_rounds,);

    let lambda = transcript.squeeze_field_elm();
    let mut running_claim = current_claim.p_claim + lambda * current_claim.q_claim;

    let mut rho = Vec::with_capacity(num_rounds);
    for (j, g) in layer.round_msgs.iter().enumerate() {
        transcript.absorb_field_vec(g);
        let r_j = transcript.squeeze_field_elm();
        running_claim = gruen::check_round(g, current_claim.point[j], running_claim, r_j);
        rho.push(r_j);
    }

    let children = ProjectiveChildren {
        p_left: layer.p_left,
        p_right: layer.p_right,
        q_left: layer.q_left,
        q_right: layer.q_right,
    };
    assert_eq!(running_claim, gate_terminal(&children, K::ONE, lambda),);

    // absorb projective children
    transcript.absorb_field_elm(children.p_left);
    transcript.absorb_field_elm(children.p_right);
    transcript.absorb_field_elm(children.q_left);
    transcript.absorb_field_elm(children.q_right);
    let mu = transcript.squeeze_field_elm();
    next_layer_claim(&children, rho, mu)
}

/// Gruen round message: the quadratic `k_j`, evaluated at `{0, 1, 2}`.
///
/// For each pair `(i, i+half)`:
///
/// ```text
/// k(t) += eq_suffix[i] * (
///     p_left(t) * q_right(t)
///   + p_right(t) * q_left(t)
///   + lambda * q_left(t) * q_right(t)
/// )
/// ```
///
/// with each coordinate affinely interpolated between the low/high halves.
/// `eq_suffix` covers only the *unbound* coordinates, so it is indexed directly
/// rather than interpolated — that is what keeps the message quadratic. The
/// round's own eq factor `ℓ_j` is public and stays out of the message.
fn round_msg_quadratic_direct<K: Field>(
    p_left: &[K],
    p_right: &[K],
    q_left: &[K],
    q_right: &[K],
    eq_suffix: &[K],
    lambda: K,
) -> [K; 3] {
    profile!("fractional_gkr_round_msg_quadratic_direct");

    debug_assert_eq!(p_left.len(), p_right.len());
    debug_assert_eq!(p_left.len(), q_left.len());
    debug_assert_eq!(p_left.len(), q_right.len());
    debug_assert!(p_left.len() >= 2 && p_left.len().is_power_of_two());
    debug_assert_eq!(p_left.len(), 2 * eq_suffix.len());

    let half = p_left.len() / 2;
    let two = K::ONE + K::ONE;
    let ts = [K::ZERO, K::ONE, two];

    let term = |i: usize| {
        let mut out = [K::ZERO; 3];
        for (t_idx, &t) in ts.iter().enumerate() {
            let p_l = lerp(p_left[i], p_left[i + half], t);
            let p_r = lerp(p_right[i], p_right[i + half], t);
            let q_l = lerp(q_left[i], q_left[i + half], t);
            let q_r = lerp(q_right[i], q_right[i + half], t);
            out[t_idx] = p_l * q_r + p_r * q_l + lambda * q_l * q_r;
        }
        let e = eq_suffix[i];
        [e * out[0], e * out[1], e * out[2]]
    };

    #[cfg(feature = "parallel")]
    if half >= PAR_THRESHOLD {
        return (0..half)
            .into_par_iter()
            .fold(
                || [K::ZERO; 3],
                |mut acc, i| {
                    let t = term(i);
                    for j in 0..3 {
                        acc[j] += t[j];
                    }
                    acc
                },
            )
            .reduce(
                || [K::ZERO; 3],
                |mut a, b| {
                    for j in 0..3 {
                        a[j] += b[j];
                    }
                    a
                },
            );
    }

    let mut acc = [K::ZERO; 3];
    for i in 0..half {
        let t = term(i);
        for j in 0..3 {
            acc[j] += t[j];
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
        );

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

    /// `eq_suffixes[j]` must be the eq table over the coordinates still unbound
    /// after round `j`, in the LSB-first order the folded P/Q tables use.
    #[test]
    fn test_eq_suffix_tables_match_tensor_expand() {
        let mut rng = StdRng::seed_from_u64(17);
        for n in 1..=6 {
            let point: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
            let tables = gruen::eq_suffix_tables(&point);
            assert_eq!(tables.len(), n);
            for (j, table) in tables.iter().enumerate() {
                let mut rev = point[j + 1..].to_vec();
                rev.reverse();
                assert_eq!(*table, tensor_expand(&rev), "suffix {j} of {n}");
            }
        }
    }

    /// The eq weight the old cubic form carried explicitly is exactly the
    /// product of the per-round `ℓ_j(r_j)` factors Gruen splits off.
    #[test]
    fn test_eq_weight_factors_into_round_lines() {
        let mut rng = StdRng::seed_from_u64(19);
        for n in 1..=6 {
            let point: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
            let rho: Vec<K> = (0..n).map(|_| K::random(&mut rng)).collect();
            let mut rev = point.clone();
            rev.reverse();
            let mut eq = tensor_expand(&rev);
            for &r in &rho {
                fold_mle_high_to_low(&mut eq, r);
            }
            let factored = point
                .iter()
                .zip(&rho)
                .fold(K::ONE, |acc, (&z, &r)| acc * lerp(K::ONE - z, z, r));
            assert_eq!(eq.len(), 1);
            assert_eq!(eq[0], factored);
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
            );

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

    enum PairMutate {
        None,
        RoundMsg,
        FirstChild,
        SecondChild,
        TopFirst,
        Gamma,
    }

    fn run_gkr_pair(input_log: usize, mutate: PairMutate) {
        let mut rng = StdRng::seed_from_u64(11);
        let (p1, q1) = build_zero_sum_bottom(&mut rng, input_log);
        let (p2, q2) = build_zero_sum_bottom(&mut rng, input_log);
        let mut t = ProofTranscript::new();
        t.absorb_bytes(b"pair");
        let gamma = t.squeeze_field_elm();
        let (mut proof, c1, c2) = BatchedFractionalGkrProof::prove(
            &mut t,
            p1.clone(),
            q1.clone(),
            p2.clone(),
            q2.clone(),
            input_log,
            gamma,
        );

        let mut verifier_gamma = gamma;
        match mutate {
            PairMutate::None => {}
            PairMutate::RoundMsg => {
                proof.local_layers.last_mut().unwrap().round_msgs[0][0] += K::ONE;
            }
            PairMutate::FirstChild => {
                proof.local_layers.last_mut().unwrap().first.p_left += K::ONE;
            }
            PairMutate::SecondChild => {
                proof.local_layers.last_mut().unwrap().second.q_right += K::ONE;
            }
            PairMutate::TopFirst => proof.top_first.p_left += K::ONE,
            PairMutate::Gamma => verifier_gamma += K::ONE,
        }

        let mut tv = ProofTranscript::new();
        tv.absorb_bytes(b"pair");
        let gamma_v = tv.squeeze_field_elm();
        if !matches!(mutate, PairMutate::Gamma) {
            assert_eq!(gamma, gamma_v);
        }
        let (v1, v2) =
            BatchedFractionalGkrProof::verify(&mut tv, &proof, input_log, verifier_gamma);
        assert_eq!(c1, v1);
        assert_eq!(c2, v2);
        assert_eq!(c1.input_point, c2.input_point);
        assert_eq!(
            c1.input_p_claim,
            inner_product(&p1, &tensor_expand(&c1.input_point))
        );
        assert_eq!(
            c2.input_p_claim,
            inner_product(&p2, &tensor_expand(&c2.input_point))
        );
    }

    #[test]
    fn test_batched_fractional_gkr_prove_verify() {
        run_gkr_pair(4, PairMutate::None);
    }

    #[test]
    fn test_batched_fractional_gkr_shared_input_point() {
        run_gkr_pair(3, PairMutate::None);
        run_gkr_pair(5, PairMutate::None);
    }

    #[test]
    #[should_panic]
    fn test_batched_fractional_gkr_rejects_round_msg() {
        run_gkr_pair(3, PairMutate::RoundMsg);
    }

    #[test]
    #[should_panic]
    fn test_batched_fractional_gkr_rejects_first_child() {
        run_gkr_pair(3, PairMutate::FirstChild);
    }

    #[test]
    #[should_panic]
    fn test_batched_fractional_gkr_rejects_second_child() {
        run_gkr_pair(3, PairMutate::SecondChild);
    }

    #[test]
    #[should_panic]
    fn test_batched_fractional_gkr_rejects_top_first() {
        run_gkr_pair(3, PairMutate::TopFirst);
    }

    #[test]
    #[should_panic]
    fn test_batched_fractional_gkr_rejects_wrong_gamma() {
        run_gkr_pair(3, PairMutate::Gamma);
    }
}
