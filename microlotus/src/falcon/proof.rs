//! Falcon proof objects: the authenticated proof, its IOP pieces, statement, and index.

use crate::{
    falcon::logup_star::{BatchedLogUpStarPairProof, LogUpStarProof},
    field::field::Field,
    iopp::{merkle_tree::MerkleTree, random_foldable_codes::RandomFoldableCode},
    pcs::{
        basefold::BasefoldProof, batched_basefold::BatchedBasefoldProof,
        microlotus::MicrolotusProof,
    },
};

/// Authenticated Falcon multisignature proof.
#[derive(Clone, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize, MT::Digest: serde::Serialize"))]
pub struct FalconProof<K: Field, MT: MerkleTree> {
    pub s2_commit: MT::Digest,
    pub c_commit: MT::Digest,
    pub f_commit: MT::Digest,
    pub norm: NormReductionClaims<K>,
    pub lookup: LookupReductionProof<K, MT>,
    pub crt: CrtBridgeProof<K>,
    pub range: RangeStageProof<K, MT>,
    pub openings: OpeningProofs<K, MT>,
}

/// Section 5.5: LogUp* instances and their `Y` commitments.
#[derive(Clone, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize, MT::Digest: serde::Serialize"))]
pub struct LookupReductionProof<K: Field, MT: MerkleTree> {
    pub logup_s1s2: BatchedLogUpStarPairProof<K>,
    pub logup_f: LogUpStarProof<K>,
    pub y1_commit: MT::Digest,
    pub y2_commit: MT::Digest,
    pub yf_commit: MT::Digest,
}

/// Section 5.6 CRT-bridge IOP messages.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct CrtBridgeProof<K> {
    /// Degree-3 `k`-rounds (`ν` messages).
    pub k_rounds: Vec<[K; 4]>,
    /// Degree-3 `σ`-rounds (`μ` messages).
    pub sigma_rounds: Vec<[K; 4]>,
    /// Degree-2 `j`-rounds (`ν` messages).
    pub j_rounds: Vec<[K; 3]>,
    /// `v_h = h̃^C(r_σ, r_k)`
    pub v_h: K,
    /// `v_s2 = s2̃(r_σ, r_j)`
    pub v_s2: K,
    /// `v_crt = C(s2)(r_σ, r_k)` — not the carry oracle.
    pub v_crt: K,
}

/// `Π_range` IOP plus the `Y_c` commitment. The `Y_c` opening is in `OpeningProofs`.
#[derive(Clone, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize, MT::Digest: serde::Serialize"))]
pub struct RangeStageProof<K: Field, MT: MerkleTree> {
    pub logup: LogUpStarProof<K>,
    pub yc_commit: MT::Digest,
}

/// `Π_open`: Microlotus then Basefold.
///
/// Y1 and Y2 share LogUp* evaluation points after pairwise batching, so their
/// two-point openings are a single `BatchedBasefold` proof. Yf and Yc stay
/// independent two-point Basefold openings.
#[derive(Clone, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize, MT::Digest: serde::Serialize"))]
pub struct OpeningProofs<K: Field, MT: MerkleTree> {
    pub s2: MicrolotusProof<K, MT>,
    pub c: [MicrolotusProof<K, MT>; 2],
    pub f: MicrolotusProof<K, MT>,
    pub h_crt: MicrolotusProof<K, MT>,
    pub y1_y2: BatchedBasefoldProof<K, MT>,
    pub yf: BasefoldProof<K, MT>,
    pub yc: BasefoldProof<K, MT>,
}

/// Indexed public Falcon data: encoding scheme and committed `h^C`.
pub struct FalconIndex<K: Field, MT: MerkleTree> {
    pub encoding_scheme: RandomFoldableCode<K>,
    pub h_crt_commit: MT::Digest,
}

/// Public statement of the Falcon aggregation relation `(idx, t; s2)`.
///
/// `idx` is the preprocessed [`FalconIndex`]; this is the
/// remaining public input `t`. It is *not* part of the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FalconStatement<F: Field> {
    pub t: Vec<F>,
}

impl<F: Field> FalconStatement<F> {
    pub fn new(t: Vec<F>) -> Self {
        Self { t }
    }
}

/// Section 5.4 / `Π_Fal` compressed claims.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(bound(serialize = "K: serde::Serialize"))]
pub struct NormReductionClaims<K: Field> {
    pub v1: K,
    pub v2: K,
    pub vf: K,
    pub vc: K,
}
