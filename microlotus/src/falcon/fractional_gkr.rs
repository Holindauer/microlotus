use crate::{
    core::{
        transcript::ProofTranscript,
        utils::{Error, fold_mle_high_to_low},
    },
    field::field::Field,
    profile,
    sumcheck::sumcheck::{check_round_msg_cubic, deg3_inv6},
};

/// Projective children `(p_left, p_right, q_left, q_right)` for one GKR gate.
#[derive(Clone, Debug, PartialEq, Eq)]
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
/// Virtualizes rational helper polynomials by summing in projective coordinates
/// `(P0, Q0) + (P1, Q1) = (P0*Q1 + P1*Q0, Q0*Q1)`, proving the bottom-layer
/// rational sum is zero and reducing to `(input_p_claim, input_q_claim)` at
/// `input_point`.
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

impl<K: Field> FractionalGkrProof<K> {
    pub fn prove(
        transcript: &mut ProofTranscript<K>,
        p_bottom: Vec<K>,
        q_bottom: Vec<K>,
        input_log: usize,
    ) -> Result<(Self, FractionalGkrClaims<K>), Error> {
        profile!("FractionalGkrProof::prove");

        let bottom_len = 1usize << (input_log + 1);
        assert_eq!(p_bottom.len(), bottom_len);
        assert_eq!(q_bottom.len(), bottom_len);

        // build projective P/Q layers down to length 1
        let mut p_layers = vec![p_bottom];
        let mut q_layers = vec![q_bottom];
        while p_layers.last().unwrap().len() > 1 {
            profile!("fractional_gkr_projective_combine_layer");
            let p_child = p_layers.last().unwrap();
            let q_child = q_layers.last().unwrap();
            let half = p_child.len() / 2;
            let mut p_parent = vec![K::ZERO; half];
            let mut q_parent = vec![K::ZERO; half];
            for i in 0..half {
                let (p0, p1) = (p_child[2 * i], p_child[2 * i + 1]);
                let (q0, q1) = (q_child[2 * i], q_child[2 * i + 1]);
                p_parent[i] = p0 * q1 + p1 * q0;
                q_parent[i] = q0 * q1;
            }
            p_layers.push(p_parent);
            q_layers.push(q_parent);
        }

        // top reduction: length-2 layer before the final combine
        let one_var_p = &p_layers[input_log];
        let one_var_q = &q_layers[input_log];
        let top = ProjectiveChildren {
            p_left: one_var_p[0],
            p_right: one_var_p[1],
            q_left: one_var_q[0],
            q_right: one_var_q[1],
        };
        transcript.absorb_field_elm(top.p_left);
        transcript.absorb_field_elm(top.p_right);
        transcript.absorb_field_elm(top.q_left);
        transcript.absorb_field_elm(top.q_right);

        let p_top = top.p_left * top.q_right + top.p_right * top.q_left;
        let q_top = top.q_left * top.q_right;
        if p_top != K::ZERO {
            return Err("fractional GKR numerator is nonzero".into());
        }
        if q_top == K::ZERO {
            return Err("fractional GKR denominator product is zero".into());
        }

        let mu_top = transcript.squeeze_field_elm();
        let mut p_claim = (K::ONE - mu_top) * top.p_left + mu_top * top.p_right;
        let mut q_claim = (K::ONE - mu_top) * top.q_left + mu_top * top.q_right;
        let mut gkr_point = vec![mu_top];

        // local projective layers
        let inv6 = deg3_inv6::<K>();
        let mut local_layers = Vec::with_capacity(input_log);
        for local_idx in 1..=input_log {
            profile!("fractional_gkr_prove_projective_layer");
            let child_idx = input_log - local_idx;
            let child_p = &p_layers[child_idx];
            let child_q = &q_layers[child_idx];
            let child_len = child_p.len();
            let parent_len = child_len / 2;
            let num_rounds = parent_len.ilog2() as usize;
            assert_eq!(gkr_point.len(), num_rounds);

            // materialize sibling child tables
            let mut p_left = vec![K::ZERO; parent_len];
            let mut p_right = vec![K::ZERO; parent_len];
            let mut q_left = vec![K::ZERO; parent_len];
            let mut q_right = vec![K::ZERO; parent_len];
            for x in 0..parent_len {
                p_left[x] = child_p[2 * x];
                p_right[x] = child_p[2 * x + 1];
                q_left[x] = child_q[2 * x];
                q_right[x] = child_q[2 * x + 1];
            }

            let lambda = transcript.squeeze_field_elm();
            let mut claim = p_claim + lambda * q_claim;
            let mut round_msgs = Vec::with_capacity(num_rounds);
            let mut rho = Vec::with_capacity(num_rounds);
            let mut eq_prefix = K::ONE;
            let mut eq0 = Vec::new();
            let mut eq1 = Vec::new();

            for round in 0..num_rounds {
                let n_terms = p_left.len() / 2;
                let eq_coord = gkr_point[round];
                refill_gate_eq_tables(&gkr_point[round..], &mut eq0, &mut eq1);
                let (eq0_ref, eq1_ref) = if n_terms > 1 && eq0.len() == n_terms {
                    (Some(eq0.as_slice()), Some(eq1.as_slice()))
                } else {
                    (None, None)
                };

                let g = projective_round_msg_cubic(
                    &p_left,
                    &p_right,
                    &q_left,
                    &q_right,
                    eq0_ref,
                    eq1_ref,
                    eq_prefix,
                    eq_coord,
                    lambda,
                );
                transcript.absorb_field_vec(&g);
                let r_j = transcript.squeeze_field_elm();
                claim = check_round_msg_cubic(&g, claim, r_j, inv6);
                fold_mle_high_to_low(&mut p_left, r_j);
                fold_mle_high_to_low(&mut p_right, r_j);
                fold_mle_high_to_low(&mut q_left, r_j);
                fold_mle_high_to_low(&mut q_right, r_j);
                eq_prefix *= (K::ONE - r_j) * (K::ONE - eq_coord) + r_j * eq_coord;
                round_msgs.push(g);
                rho.push(r_j);
            }

            let children = ProjectiveChildren {
                p_left: p_left[0],
                p_right: p_right[0],
                q_left: q_left[0],
                q_right: q_right[0],
            };

            // terminal sumcheck relation
            let eq_weight = terminal_eq_weight(&gkr_point, &rho);
            let expected = eq_weight
                * (children.p_left * children.q_right
                    + children.p_right * children.q_left
                    + lambda * children.q_left * children.q_right);
            if claim != expected {
                return Err("fractional GKR terminal sumcheck relation failed".into());
            }

            transcript.absorb_field_elm(children.p_left);
            transcript.absorb_field_elm(children.p_right);
            transcript.absorb_field_elm(children.q_left);
            transcript.absorb_field_elm(children.q_right);

            let mu = transcript.squeeze_field_elm();
            p_claim = (K::ONE - mu) * children.p_left + mu * children.p_right;
            q_claim = (K::ONE - mu) * children.q_left + mu * children.q_right;
            rho.push(mu);
            gkr_point = rho;

            local_layers.push(FractionalGkrLayerProof {
                round_msgs,
                p_left: children.p_left,
                p_right: children.p_right,
                q_left: children.q_left,
                q_right: children.q_right,
            });
        }

        let mut input_point = gkr_point;
        input_point.reverse();

        Ok((
            Self { top, local_layers },
            FractionalGkrClaims {
                input_point,
                input_p_claim: p_claim,
                input_q_claim: q_claim,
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

        // top reduction
        transcript.absorb_field_elm(proof.top.p_left);
        transcript.absorb_field_elm(proof.top.p_right);
        transcript.absorb_field_elm(proof.top.q_left);
        transcript.absorb_field_elm(proof.top.q_right);

        let p_top = proof.top.p_left * proof.top.q_right + proof.top.p_right * proof.top.q_left;
        let q_top = proof.top.q_left * proof.top.q_right;
        assert_eq!(p_top, K::ZERO, "fractional GKR numerator is nonzero");
        assert_ne!(q_top, K::ZERO, "fractional GKR denominator product is zero");

        let mu_top = transcript.squeeze_field_elm();
        let mut p_claim = (K::ONE - mu_top) * proof.top.p_left + mu_top * proof.top.p_right;
        let mut q_claim = (K::ONE - mu_top) * proof.top.q_left + mu_top * proof.top.q_right;
        let mut gkr_point = vec![mu_top];

        // local projective layers
        let inv6 = deg3_inv6::<K>();
        for layer in &proof.local_layers {
            profile!("fractional_gkr_verify_projective_layer");
            let num_rounds = layer.round_msgs.len();
            assert_eq!(gkr_point.len(), num_rounds);

            let lambda = transcript.squeeze_field_elm();
            let mut claim = p_claim + lambda * q_claim;
            let mut rho = Vec::with_capacity(num_rounds);

            for g in &layer.round_msgs {
                transcript.absorb_field_vec(g);
                let r_j = transcript.squeeze_field_elm();
                claim = check_round_msg_cubic(g, claim, r_j, inv6);
                rho.push(r_j);
            }

            let children = ProjectiveChildren {
                p_left: layer.p_left,
                p_right: layer.p_right,
                q_left: layer.q_left,
                q_right: layer.q_right,
            };

            let eq_weight = terminal_eq_weight(&gkr_point, &rho);
            let expected = eq_weight
                * (children.p_left * children.q_right
                    + children.p_right * children.q_left
                    + lambda * children.q_left * children.q_right);
            assert_eq!(
                claim, expected,
                "fractional GKR terminal sumcheck relation failed"
            );

            transcript.absorb_field_elm(children.p_left);
            transcript.absorb_field_elm(children.p_right);
            transcript.absorb_field_elm(children.q_left);
            transcript.absorb_field_elm(children.q_right);

            let mu = transcript.squeeze_field_elm();
            p_claim = (K::ONE - mu) * children.p_left + mu * children.p_right;
            q_claim = (K::ONE - mu) * children.q_left + mu * children.q_right;
            rho.push(mu);
            gkr_point = rho;
        }

        let mut input_point = gkr_point;
        input_point.reverse();

        FractionalGkrClaims {
            input_point,
            input_p_claim: p_claim,
            input_q_claim: q_claim,
        }
    }
}

pub(crate) fn active_prefix_weight<K: Field>(common_point: &[K], native_log: usize) -> K {
    common_point[native_log..]
        .iter()
        .fold(K::ONE, |acc, r| acc * (K::ONE - *r))
}

fn terminal_eq_weight<K: Field>(point: &[K], rho: &[K]) -> K {
    let mut acc = K::ONE;
    for (round, &r_j) in rho.iter().enumerate() {
        let z = point.get(round).copied().unwrap_or(K::ZERO);
        if round < point.len() {
            acc *= (K::ONE - r_j) * (K::ONE - z) + r_j * z;
        } else {
            acc *= K::ONE - r_j;
        }
    }
    acc
}

fn write_gate_eq_weights<K: Field>(y_tail: &[K], v: K, out: &mut Vec<K>) {
    out.clear();
    out.push(v);
    for y_i in y_tail.iter().rev() {
        let len = out.len();
        for j in 0..len {
            let tmp = out[j] * *y_i;
            out.push(tmp);
            out[j] -= tmp;
        }
    }
}

fn refill_gate_eq_tables<K: Field>(eq_point: &[K], eq0: &mut Vec<K>, eq1: &mut Vec<K>) {
    if eq_point.is_empty() {
        eq0.clear();
        eq0.push(K::ONE);
        eq1.clear();
        eq1.push(K::ONE);
        return;
    }
    write_gate_eq_weights(&eq_point[1..], K::ONE - eq_point[0], eq0);
    write_gate_eq_weights(&eq_point[1..], eq_point[0], eq1);
}

fn projective_round_msg_cubic<K: Field>(
    fold_p_left: &[K],
    fold_p_right: &[K],
    fold_q_left: &[K],
    fold_q_right: &[K],
    fold_eq0: Option<&[K]>,
    fold_eq1: Option<&[K]>,
    eq_prefix: K,
    eq_coord: K,
    lambda: K,
) -> [K; 4] {
    profile!("fractional_gkr_projective_round_msg_cubic");
    let n = fold_p_left.len();
    let half = n / 2;
    let two = K::ONE + K::ONE;
    let three = two + K::ONE;
    let ts = [K::ZERO, K::ONE, two, three];
    let mut acc = [K::ZERO; 4];

    for i in 0..half {
        let p_l0 = fold_p_left[i];
        let p_l1 = fold_p_left[i + half];
        let p_r0 = fold_p_right[i];
        let p_r1 = fold_p_right[i + half];
        let q_l0 = fold_q_left[i];
        let q_l1 = fold_q_left[i + half];
        let q_r0 = fold_q_right[i];
        let q_r1 = fold_q_right[i + half];

        let (eq_at_0, eq_at_1) = if half > 1 {
            if let (Some(eq0), Some(eq1)) = (fold_eq0, fold_eq1) {
                (eq_prefix * eq0[i], eq_prefix * eq1[i])
            } else {
                (eq_prefix * (K::ONE - eq_coord), eq_prefix * eq_coord)
            }
        } else {
            (eq_prefix * (K::ONE - eq_coord), eq_prefix * eq_coord)
        };

        for (t_idx, &t) in ts.iter().enumerate() {
            let one_minus_t = K::ONE - t;
            let p_l = one_minus_t * p_l0 + t * p_l1;
            let p_r = one_minus_t * p_r0 + t * p_r1;
            let q_l = one_minus_t * q_l0 + t * q_l1;
            let q_r = one_minus_t * q_r0 + t * q_r1;
            let eq_t = one_minus_t * eq_at_0 + t * eq_at_1;
            let kernel = p_l * q_r + p_r * q_l + lambda * q_l * q_r;
            acc[t_idx] += eq_t * kernel;
        }
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::utils::{inner_product, tensor_expand};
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
            .map(|_| loop {
                let v = K::random(rng);
                if v != K::ZERO {
                    return v;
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

        // init transcript
        let mut transcript = ProofTranscript::new();
        let (mut proof, claims) =
            FractionalGkrProof::prove(&mut transcript, p_bottom.clone(), q_bottom.clone(), input_log)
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

        // verify (new fresh transcript)
        let mut verifier_transcript = ProofTranscript::new();
        let verifier_claims =
            FractionalGkrProof::verify(&mut verifier_transcript, &proof, input_log);

        // Invalid mutations panic inside verify above.
        assert_eq!(claims, verifier_claims);

        // check evals
        let eq = tensor_expand(&claims.input_point);
        assert_eq!(claims.input_p_claim, inner_product(&p_bottom, &eq));
        assert_eq!(claims.input_q_claim, inner_product(&q_bottom, &eq));
    }

    #[test]
    fn test_fractional_gkr_prove_verify_valid() {
        run_fractional_gkr(4, GkrMutate::None);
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
}
