#[cfg(feature = "parallel")]
use crate::core::utils::PAR_THRESHOLD;
use crate::{
    core::transcript::{ProverTranscript, VerifierTranscript},
    field::Field,
    profile,
};
use indexmap::IndexMap;
#[cfg(feature = "parallel")]
use rayon::prelude::*;
use sha3::{Digest, Keccak256};
use std::mem::size_of;

pub trait MerkleTree: Clone + Send + Sync {
    type Digest: PartialEq + Clone;

    fn new() -> Self;
    fn ingest_data(&mut self, data: &[&[u8]]);
    fn build_tree(&mut self);
    fn compute_root(&mut self) -> Self::Digest;
    fn inclusion_proof(&mut self, data: &[u8]) -> InclusionProof;
    fn inclusion_proof_by_index(&mut self, idx: usize) -> InclusionProof;
    fn verify_inclusion_proof(data: &[u8], proof: &InclusionProof, root: &Self::Digest) -> bool;
    fn digest_to_bytes(&self, digest: &Self::Digest) -> Vec<u8>;
    fn get_level_sizes(&mut self) -> Vec<usize>;
    fn get_digest(&mut self, level: usize, local_idx: usize) -> Option<Self::Digest>;
    fn get_num_levels(&mut self) -> usize;
    fn digest_from_bytes(bytes: &[u8]) -> Self::Digest;
    fn hash_single(data: &[u8]) -> Self::Digest;
    fn hash_pair(left: &Self::Digest, right: &Self::Digest) -> Self::Digest;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Side {
    Left,
    Right,
}

const N_KECCAK_BYTES: usize = 32;

/// keccak 256 bit digest
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct KeccakDigest(pub [u8; N_KECCAK_BYTES]);

/// Merkle tree with Keccak 256 hashes
///
/// Stores only leaves and recomputes the root when compute_root() is called.
/// Intended for FRI codeword openings, which will be independent across rounds.
#[derive(Clone)]
pub struct MerkleTreeKeccak {
    levels: Vec<Vec<KeccakDigest>>,
    tree_built: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InclusionProof {
    pub path: Vec<(KeccakDigest, Side)>,
}

impl InclusionProof {
    const BYTES_IN_KECCAK_DIGEST: usize = 32;
    const BYTES_IN_SIDE_ENCODING: usize = 1;

    /// serialize inclusion proof to bytes
    ///
    /// First byte is the path length, followed by sibling/side pairs
    /// Sides are encoded as 0/1 and are appended to the end of digests
    pub fn to_bytes(&self) -> Vec<u8> {
        profile!("InclusionProof::to_bytes");

        let mut bytes = self.path.len().to_le_bytes().to_vec();
        for (sibling, side) in &self.path {
            bytes.extend_from_slice(&sibling.0);
            bytes.push(if matches!(side, Side::Left) { 0 } else { 1 });
        }
        bytes
    }

    /// deserialize inclusion proof from bytes
    ///
    /// First byte is the path length, followed by sibling/side pairs
    /// Sides are encoded as 0/1 and are appended to the end of digests
    pub fn from_bytes(bytes: &[u8]) -> Self {
        profile!("InclusionProof::from_bytes");

        // deserialize path length
        let path_len = u64::from_le_bytes(bytes[0..8].try_into().unwrap()) as usize;

        // deserialize path
        let path = (0..path_len)
            .map(|i| {
                let offset = 8 + i * (Self::BYTES_IN_KECCAK_DIGEST + Self::BYTES_IN_SIDE_ENCODING);

                let digest_bytes: [u8; 32] = bytes[offset..offset + 32].try_into().unwrap();
                let side = match bytes[offset + 32] {
                    0 => Side::Left,
                    1 => Side::Right,
                    _ => panic!("Invalid side encoding"),
                };

                (KeccakDigest(digest_bytes), side)
            })
            .collect();

        InclusionProof { path }
    }
}

impl MerkleTreeKeccak {
    fn hash_single(data: &[u8]) -> KeccakDigest {
        KeccakDigest(Keccak256::digest(data).into())
    }

    fn hash_pair(left: &KeccakDigest, right: &KeccakDigest) -> KeccakDigest {
        let mut h = Keccak256::new();
        h.update(left.0);
        h.update(right.0);
        KeccakDigest(h.finalize().into())
    }
}

impl MerkleTree for MerkleTreeKeccak {
    type Digest = KeccakDigest;

    fn new() -> Self {
        profile!("MerkleTreeKeccak::new");
        Self {
            levels: Vec::new(),
            tree_built: false,
        }
    }

    // Ingest multiple data elements (byte arrays), extending the leaf vector
    fn ingest_data(&mut self, data: &[&[u8]]) {
        self.ingest_data(data);
    }

    fn build_tree(&mut self) {
        self.build_tree();
    }

    /// Compute the merkle root from the stored leaves
    fn compute_root(&mut self) -> KeccakDigest {
        profile!("MerkleTreeKeccak::compute_root");
        self.build_tree();
        self.levels.last().unwrap()[0]
    }

    fn digest_to_bytes(&self, digest: &KeccakDigest) -> Vec<u8> {
        profile!("MerkleTreeKeccak::digest_to_bytes");
        digest.0.to_vec()
    }

    #[inline(always)]
    fn inclusion_proof(&mut self, data: &[u8]) -> InclusionProof {
        profile!("MerkleTreeKeccak::inclusion_proof");
        self.build_tree();
        let h = Self::hash_single(data);
        let mut idx = self.levels[0]
            .iter()
            .position(|d| *d == h)
            .expect("Data not found in tree");

        let mut path = Vec::with_capacity(self.levels.len().saturating_sub(1));
        for level in 0..self.levels.len() - 1 {
            let cur = &self.levels[level];
            let is_left = idx & 1 == 0;
            if is_left {
                if idx + 1 < cur.len() {
                    path.push((cur[idx + 1], Side::Right));
                }
            } else {
                path.push((cur[idx - 1], Side::Left));
            }
            idx >>= 1;
        }

        InclusionProof { path }
    }

    #[inline(always)]
    fn inclusion_proof_by_index(&mut self, mut idx: usize) -> InclusionProof {
        profile!("MerkleTreeKeccak::inclusion_proof_by_index");
        self.build_tree();

        // sanity: must be within leaves
        debug_assert!(!self.levels.is_empty() && idx < self.levels[0].len());

        let mut path = Vec::with_capacity(self.levels.len().saturating_sub(1));
        for level in 0..self.levels.len() - 1 {
            let cur = &self.levels[level];
            let is_left = (idx & 1) == 0;

            if is_left {
                let sib = idx + 1;
                if sib < cur.len() {
                    path.push((cur[sib], Side::Right));
                }
            } else {
                let sib = idx - 1;
                path.push((cur[sib], Side::Left));
            }

            idx >>= 1;
        }
        InclusionProof { path }
    }

    fn verify_inclusion_proof(data: &[u8], proof: &InclusionProof, root: &KeccakDigest) -> bool {
        profile!("MerkleTreeKeccak::verify_inclusion_proof");

        let mut current = Self::hash_single(data);

        for (sibling, side) in &proof.path {
            current = match side {
                Side::Left => Self::hash_pair(sibling, &current),
                Side::Right => Self::hash_pair(&current, sibling),
            };
        }

        current == *root
    }

    #[inline(always)]
    fn get_level_sizes(&mut self) -> Vec<usize> {
        self.build_tree();
        self.levels.iter().map(|lvl| lvl.len()).collect()
    }

    #[inline(always)]
    fn get_digest(&mut self, level: usize, local_idx: usize) -> Option<KeccakDigest> {
        self.build_tree();
        self.levels
            .get(level)
            .and_then(|lvl| lvl.get(local_idx).copied())
    }

    #[inline(always)]
    fn get_num_levels(&mut self) -> usize {
        self.build_tree();
        self.levels.len()
    }

    #[inline(always)]
    fn digest_from_bytes(bytes: &[u8]) -> KeccakDigest {
        KeccakDigest(bytes.try_into().unwrap())
    }

    #[inline(always)]
    fn hash_single(data: &[u8]) -> KeccakDigest {
        Self::hash_single(data)
    }

    #[inline(always)]
    fn hash_pair(left: &KeccakDigest, right: &KeccakDigest) -> KeccakDigest {
        Self::hash_pair(left, right)
    }
}

impl MerkleTreeKeccak {
    pub fn ingest_data(&mut self, data: &[&[u8]]) {
        profile!("MerkleTreeKeccak::ingest_data");

        #[cfg(feature = "parallel")]
        let new_leaves: Vec<KeccakDigest> = if data.len() >= PAR_THRESHOLD {
            data.par_iter().map(|d| Self::hash_single(d)).collect()
        } else {
            data.iter().map(|d| Self::hash_single(d)).collect()
        };
        #[cfg(not(feature = "parallel"))]
        let new_leaves: Vec<KeccakDigest> = data.iter().map(|d| Self::hash_single(d)).collect();

        // If levels is empty, create the first level with new leaves
        if self.levels.is_empty() {
            self.levels.push(new_leaves);
        } else {
            // Extend the existing first level (leaves)
            self.levels[0].extend(new_leaves);
        }

        // ingesting new data means the tree needs to be rebuilt
        self.tree_built = false;
    }

    pub fn build_tree(&mut self) {
        profile!("MerkleTreeKeccak::build_tree");

        if self.tree_built {
            return; // Tree already built
        }

        assert!(!self.levels.is_empty() && !self.levels[0].is_empty());

        // Move leaves out without cloning
        let leaves = std::mem::take(&mut self.levels[0]);
        self.levels.clear();
        self.levels.push(leaves);

        // Build tree level by level without cloning
        while self.levels.last().unwrap().len() > 1 {
            let cur = self.levels.last().unwrap();

            #[cfg(feature = "parallel")]
            let next: Vec<KeccakDigest> = if cur.len() >= PAR_THRESHOLD {
                cur.par_chunks(2)
                    .map(|pair| {
                        if pair.len() == 2 {
                            Self::hash_pair(&pair[0], &pair[1])
                        } else {
                            pair[0] // carry-up
                        }
                    })
                    .collect()
            } else {
                cur.chunks(2)
                    .map(|pair| {
                        if pair.len() == 2 {
                            Self::hash_pair(&pair[0], &pair[1])
                        } else {
                            pair[0] // carry-up
                        }
                    })
                    .collect()
            };
            #[cfg(not(feature = "parallel"))]
            let next: Vec<KeccakDigest> = cur
                .chunks(2)
                .map(|pair| {
                    if pair.len() == 2 {
                        Self::hash_pair(&pair[0], &pair[1])
                    } else {
                        pair[0] // carry-up
                    }
                })
                .collect();

            self.levels.push(next);
        }

        self.tree_built = true;
    }
}

/// Compressed merkle inclusion proofs for append only memories w/ single pass pruning
///
/// Binary tree nodes are indexed by 0 starting from the leaves. If the tree is incomplete,
/// the leaf layer will not be of power of 2 length, but the above layers will.
///   
/// ```text
///          14
///        12 13
///      8 9 10 11     
///   0 1 2 3 4 5 6 7
/// ```   
///
/// The root will have been written at some point prior as a commitment of some sort, the
/// verifier will already have read it prior to verifying the proof, so we dont need to
/// store it again in the inclusion proof.
///
/// We'll start by creating an initial auth path normally for the first leaf opening. We'll
/// assume the data for the first has also been written prior, and that the first write is for
/// the bytes of the digest only.
///
/// path 1: (digest, idx) (digest, idx) ... up till root but not including
///
/// Then, because we dont want to re-write digests we have already written to the transcript
/// again, for additional openings, we just need to write the leaf along w/ the nodes that
/// are not already within the previous paths. The transcript will record how many bytes are
/// written at a particular write, so we can infer the digest of a particular data point based
/// on the expected transcript write order.
///
/// additional paths: (digest, idx), ...
///
/// The verify method will accept the bytes hashed and the index associated w/ its corresponding
/// leaf. From that point, assuming it has the indices and digests necessary, the verifier will
/// be able to infer which of the written nodes to use for a particular data/leaf opening
pub struct MultiInclusionProof<MT: MerkleTree> {
    pub digests: IndexMap<usize, MT::Digest>,
    pub height: usize,
    pub final_level_len: usize,
    pub level_sizes: Vec<usize>,
}

impl<MT: MerkleTree> MultiInclusionProof<MT> {
    pub fn new() -> Self {
        Self {
            digests: IndexMap::new(),
            height: 0,
            final_level_len: 0,
            level_sizes: Vec::new(),
        }
    }

    /// Assumes tree has already been built. Does not write the digest of the given
    /// index, assumes verifier will compute that hash directly from the leaf data
    pub fn append_proof_by_index<F: Field>(
        &mut self,
        tree: &mut MT,
        leaf_idx: usize,
        transcript: &mut ProverTranscript<F>,
    ) {
        // on first call, the tree is built, write level sizes
        if self.level_sizes.is_empty() {
            // set level sizes
            self.level_sizes = tree.get_level_sizes();

            // write level sizes to transcript
            let level_sizes_bytes = self
                .level_sizes
                .iter()
                .map(|s| s.to_le_bytes())
                .flatten()
                .collect::<Vec<_>>();
            transcript.write_bytes(&level_sizes_bytes);
        }

        // index for particular tree layer, and global tree node index
        let mut layer_idx = leaf_idx;
        let mut level_offset = 0;
        let num_levels = tree.get_num_levels();

        // iterate levels excluding root, starting at bottom
        for level in 0..num_levels - 1 {
            let level_len = self.level_sizes[level];
            let is_left = (layer_idx & 1) == 0;

            if is_left {
                let sib_local = layer_idx + 1;
                let sib_global = level_offset + sib_local;

                if sib_local < level_len {
                    // check if at end of layer (incomplete base layer)
                    // insert/write only new digests
                    if !self.digests.contains_key(&sib_global) {
                        if let Some(digest) = tree.get_digest(level, sib_local) {
                            transcript.write_bytes(&tree.digest_to_bytes(&digest));
                            self.digests.insert(sib_global, digest);
                        }
                    }
                }
            } else {
                let sib_local = layer_idx - 1;
                let sib_global = level_offset + sib_local;

                // insert/write only new digests
                if !self.digests.contains_key(&sib_global) {
                    if let Some(digest) = tree.get_digest(level, sib_local) {
                        transcript.write_bytes(&tree.digest_to_bytes(&digest));
                        self.digests.insert(sib_global, digest);
                    }
                }
            }

            // local index of hashed pair in next layer up
            layer_idx >>= 1;
            // update level_offset for next level
            level_offset += level_len;
        }

        self.height = num_levels - 1;
        self.final_level_len = self.level_sizes[self.height];
    }

    /// Assumes tree has already been built. Does not write the digest of the given
    /// index, assumes verifier will compute that hash directly from the leaf data
    pub fn read_next<F: Field>(&mut self, leaf_idx: usize, transcript: &mut VerifierTranscript<F>) {
        if self.level_sizes.is_empty() {
            self.level_sizes = transcript
                .read_bytes()
                .chunks_exact(size_of::<usize>())
                .map(|c| usize::from_le_bytes(c.try_into().unwrap()))
                .collect();

            self.height = self.level_sizes.len() - 1;
            self.final_level_len = self.level_sizes[self.height];
        }

        // set initial index to leaf
        let mut layer_idx = leaf_idx;
        let mut level_offset = 0;

        for level in 0..self.height {
            let level_len = self.level_sizes[level];
            let is_left = (layer_idx & 1) == 0;

            if is_left {
                let sib_local = layer_idx + 1;
                if sib_local < level_len {
                    let sib_global = level_offset + sib_local;

                    if !self.digests.contains_key(&sib_global) {
                        let digest = MT::digest_from_bytes(&transcript.read_bytes());
                        self.digests.insert(sib_global, digest);
                    }
                }
            } else {
                let sib_local = layer_idx - 1;
                let sib_global = level_offset + sib_local;

                if !self.digests.contains_key(&sib_global) {
                    let digest = MT::digest_from_bytes(&transcript.read_bytes());
                    self.digests.insert(sib_global, digest);
                }
            }

            layer_idx >>= 1;
            level_offset += level_len;
        }
    }

    pub fn verify_proof(
        proof: &Self,
        root: &MT::Digest,
        data_set: &Vec<Vec<u8>>,
        indices: &Vec<usize>,
    ) {
        for (idx, data) in indices.iter().zip(data_set) {
            let mut curr_hash = MT::hash_single(data);
            let mut layer_idx = *idx;
            let mut level_offset = 0;

            // Start from level 0 (leaves) and go up to root - 1
            for level in 0..proof.height {
                let level_len = proof.level_sizes[level];

                let is_left = (layer_idx & 1) == 0;

                if is_left {
                    let sib_local = layer_idx + 1;
                    let sib_global = level_offset + sib_local;

                    if sib_local < level_len {
                        // check if at end of layer (incomplete base layer)
                        let sib_digest = proof.digests.get(&sib_global).unwrap();
                        curr_hash = MT::hash_pair(&curr_hash, &sib_digest);
                    }
                } else {
                    let sib_local = layer_idx - 1;
                    let sib_global = level_offset + sib_local;

                    let sib_digest = proof.digests.get(&sib_global).unwrap().clone();
                    curr_hash = MT::hash_pair(&sib_digest, &curr_hash);
                }

                layer_idx >>= 1;
                // update level_offset for next level
                level_offset += level_len;
            }

            // verify root is correct
            assert!(curr_hash == *root);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::baby_bear::BabyBearField;
    use rand::Rng;

    const SIZE_DATA_COMPLETE: usize = 1 << 6;
    const SIZE_DATA_INCOMPLETE: usize = (1 << 6) - 7;

    fn generate_random_data(count: usize) -> Vec<Vec<u8>> {
        let mut rng = rand::rng();
        (0..count)
            .map(|_| {
                let len = rng.random_range(10..50);
                (0..len).map(|_| rng.random_range(0..=255u8)).collect()
            })
            .collect()
    }

    #[test]
    fn test_valid_complete_tree_multi() {
        let all_data = generate_random_data(SIZE_DATA_COMPLETE);
        let refs: Vec<&[u8]> = all_data.iter().map(|v| v.as_slice()).collect();

        // build tree
        let mut tree = MerkleTreeKeccak::new();
        tree.ingest_data(&refs);
        let root = tree.compute_root();

        // setup inclusion proof for prover
        let mut transcript = ProverTranscript::<BabyBearField>::new();
        let mut prover_multi_proof = MultiInclusionProof::<MerkleTreeKeccak>::new();

        // append next proof and verify all leaves up to this point for each data point
        let (mut prover_indices, mut prover_data_set) = (Vec::new(), Vec::new());
        for (idx, item) in all_data.iter().enumerate() {
            prover_multi_proof.append_proof_by_index(&mut tree, idx, &mut transcript);

            // Verify all leaves up to this point in memory
            prover_indices.push(idx);
            prover_data_set.push(item.clone());
            MultiInclusionProof::verify_proof(
                &prover_multi_proof,
                &root,
                &prover_data_set,
                &prover_indices,
            );
        }

        // verifier reads proofs
        let mut verifier_transcript = transcript.to_verifier();
        let mut verifier_multi_proof = MultiInclusionProof::<MerkleTreeKeccak>::new();

        // collect and verify all leaves
        let (mut indices, mut data_set) = (Vec::new(), Vec::new());
        for (idx, item) in all_data.iter().enumerate() {
            verifier_multi_proof.read_next(idx, &mut verifier_transcript);

            // verify all leaves up to this point
            indices.push(idx);
            data_set.push(item.clone());
            MultiInclusionProof::verify_proof(&verifier_multi_proof, &root, &data_set, &indices);
        }
    }

    #[test]
    fn test_valid_incomplete_tree_multi() {
        let all_data = generate_random_data(SIZE_DATA_INCOMPLETE);
        let refs: Vec<&[u8]> = all_data.iter().map(|v| v.as_slice()).collect();

        // build tree
        let mut tree = MerkleTreeKeccak::new();
        tree.ingest_data(&refs);
        let root = tree.compute_root();

        // setup inclusion proof for prover
        let mut transcript = ProverTranscript::<BabyBearField>::new();
        let mut prover_multi_proof = MultiInclusionProof::<MerkleTreeKeccak>::new();

        // append next proof and verify all leaves up to this point for each data point
        let (mut prover_indices, mut prover_data_set) = (Vec::new(), Vec::new());
        for (idx, item) in all_data.iter().enumerate() {
            prover_multi_proof.append_proof_by_index(&mut tree, idx, &mut transcript);

            // Verify all leaves up to this point in memory
            prover_indices.push(idx);
            prover_data_set.push(item.clone());
            MultiInclusionProof::verify_proof(
                &prover_multi_proof,
                &root,
                &prover_data_set,
                &prover_indices,
            );
        }

        // verifier reads proofs
        let mut verifier_transcript = transcript.to_verifier();
        let mut verifier_multi_proof = MultiInclusionProof::<MerkleTreeKeccak>::new();

        // collect and verify all leaves
        let (mut indices, mut data_set) = (Vec::new(), Vec::new());
        for (idx, item) in all_data.iter().enumerate() {
            verifier_multi_proof.read_next(idx, &mut verifier_transcript);

            // verify all leaves up to this point
            indices.push(idx);
            data_set.push(item.clone());
            MultiInclusionProof::verify_proof(&verifier_multi_proof, &root, &data_set, &indices);
        }
    }

    #[test]
    #[should_panic]
    fn test_invalid_complete_tree_multi() {
        let all_data = generate_random_data(SIZE_DATA_COMPLETE);
        let refs: Vec<&[u8]> = all_data.iter().map(|v| v.as_slice()).collect();

        // build tree
        let mut tree = MerkleTreeKeccak::new();
        tree.ingest_data(&refs);
        let root = tree.compute_root();

        // setup inclusion proof for prover
        let mut transcript = ProverTranscript::<BabyBearField>::new();
        let mut prover_multi_proof = MultiInclusionProof::<MerkleTreeKeccak>::new();

        // append next proof and verify all leaves up to this point for each data point
        let (mut prover_indices, mut prover_data_set) = (Vec::new(), Vec::new());
        for (idx, item) in all_data.iter().enumerate() {
            prover_multi_proof.append_proof_by_index(&mut tree, idx, &mut transcript);

            // Verify all leaves up to this point in memory
            prover_indices.push(idx);
            prover_data_set.push(item.clone());
            MultiInclusionProof::verify_proof(
                &prover_multi_proof,
                &root,
                &prover_data_set,
                &prover_indices,
            );
        }

        // verifier reads proofs
        let mut verifier_transcript = transcript.to_verifier();
        let mut verifier_multi_proof = MultiInclusionProof::<MerkleTreeKeccak>::new();

        // collect and verify all leaves
        let (mut indices, mut data_set) = (Vec::new(), Vec::new());
        for (idx, item) in all_data.iter().enumerate() {
            verifier_multi_proof.read_next(idx, &mut verifier_transcript);

            // verify all leaves up to this point
            indices.push(idx);
            data_set.push(item.clone());
            MultiInclusionProof::verify_proof(&verifier_multi_proof, &root, &data_set, &indices);
        }

        // dubiously modify one of the data points
        data_set[0][0] += 1;

        // verify phase: should panic because data was modified
        MultiInclusionProof::verify_proof(&verifier_multi_proof, &root, &data_set, &indices);
    }

    #[test]
    #[should_panic]
    fn test_invalid_incomplete_tree_multi() {
        let all_data = generate_random_data(SIZE_DATA_INCOMPLETE);
        let refs: Vec<&[u8]> = all_data.iter().map(|v| v.as_slice()).collect();

        // build tree
        let mut tree = MerkleTreeKeccak::new();
        tree.ingest_data(&refs);
        let root = tree.compute_root();

        // setup inclusion proof for prover
        let mut transcript = ProverTranscript::<BabyBearField>::new();
        let mut prover_multi_proof = MultiInclusionProof::<MerkleTreeKeccak>::new();

        // append next proof and verify all leaves up to this point for each data point
        let (mut prover_indices, mut prover_data_set) = (Vec::new(), Vec::new());
        for (idx, item) in all_data.iter().enumerate() {
            prover_multi_proof.append_proof_by_index(&mut tree, idx, &mut transcript);

            // Verify all leaves up to this point in memory
            prover_indices.push(idx);
            prover_data_set.push(item.clone());
            MultiInclusionProof::verify_proof(
                &prover_multi_proof,
                &root,
                &prover_data_set,
                &prover_indices,
            );
        }

        // verifier reads proofs
        let mut verifier_transcript = transcript.to_verifier();
        let mut verifier_multi_proof = MultiInclusionProof::<MerkleTreeKeccak>::new();

        // collect and verify all leaves
        let (mut indices, mut data_set) = (Vec::new(), Vec::new());
        for (idx, item) in all_data.iter().enumerate() {
            verifier_multi_proof.read_next(idx, &mut verifier_transcript);

            // verify all leaves up to this point
            indices.push(idx);
            data_set.push(item.clone());
            MultiInclusionProof::verify_proof(&verifier_multi_proof, &root, &data_set, &indices);
        }

        // dubiously modify one of the data points
        data_set[0][0] += 1;

        // verify phase: should panic because data was modified
        MultiInclusionProof::verify_proof(&verifier_multi_proof, &root, &data_set, &indices);
    }

    #[test]
    fn test_valid_complete_tree_single() {
        let data = generate_random_data(SIZE_DATA_COMPLETE); // Power of 2
        let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();

        let mut t = MerkleTreeKeccak::new();

        t.ingest_data(&refs);
        let root = t.compute_root();

        // All data should be verifiable
        for item in &data {
            let proof = t.inclusion_proof(item);
            assert!(MerkleTreeKeccak::verify_inclusion_proof(
                item, &proof, &root
            ));
        }
    }

    #[test]
    fn test_valid_incomplete_tree_single() {
        let data = generate_random_data(SIZE_DATA_INCOMPLETE); // Not power of 2 
        let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();

        // build tree
        let mut tree = MerkleTreeKeccak::new();
        tree.ingest_data(&refs);
        let root = tree.compute_root();

        // All data should be verifiable
        for item in &data {
            let proof = tree.inclusion_proof(item);
            assert!(MerkleTreeKeccak::verify_inclusion_proof(
                item, &proof, &root
            ));
        }
    }

    #[test]
    #[should_panic]
    fn test_invalid_complete_tree_single() {
        let data = generate_random_data(SIZE_DATA_COMPLETE); // Power of 2 for complete tree
        let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();

        // build tree
        let mut tree = MerkleTreeKeccak::new();
        tree.ingest_data(&refs);
        let root = tree.compute_root();

        // generate fake data that wasn't in the tree
        let fake_data = generate_random_data(1)[0].clone();

        // Use proof from real data
        let proof = tree.inclusion_proof(&data[0]);

        // attempt to verify with fake data
        assert!(MerkleTreeKeccak::verify_inclusion_proof(
            &fake_data, &proof, &root
        ));
    }

    #[test]
    #[should_panic]
    fn test_invalid_incomplete_tree_single() {
        let data = generate_random_data(SIZE_DATA_INCOMPLETE); // not power of 2
        let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();

        // build tree
        let mut tree = MerkleTreeKeccak::new();
        tree.ingest_data(&refs);
        let root = tree.compute_root();

        // Generate fake data that wasn't in the tree
        let fake_data = generate_random_data(1)[0].clone();

        // Use proof from real data
        let proof = tree.inclusion_proof(&data[0]);

        // attempt to verify with fake data
        assert!(MerkleTreeKeccak::verify_inclusion_proof(
            &fake_data, &proof, &root
        ));
    }

    #[test]
    fn test_inclusion_proof_transcript_round_trip_single() {
        let data = generate_random_data(SIZE_DATA_COMPLETE);
        let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();

        let mut t = MerkleTreeKeccak::new();
        t.ingest_data(&refs);

        // prove inclusion
        let original_proof = t.inclusion_proof(&data[0]);

        // serialize and deserialize
        let serialized = original_proof.to_bytes();
        let deserialized_proof = InclusionProof::from_bytes(&serialized);

        assert_eq!(original_proof, deserialized_proof);

        // verify both proofs
        let root = t.compute_root();
        assert!(MerkleTreeKeccak::verify_inclusion_proof(
            &data[0],
            &original_proof,
            &root
        ));
        assert!(MerkleTreeKeccak::verify_inclusion_proof(
            &data[0],
            &deserialized_proof,
            &root
        ));
    }

    #[test]
    fn test_inclusion_proof_by_index_single() {
        let data = generate_random_data(SIZE_DATA_COMPLETE);
        let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();

        let mut tree = MerkleTreeKeccak::new();
        tree.ingest_data(&refs);
        let root = tree.compute_root();

        // Test all indices
        for idx in 0..data.len() {
            let mut tree_clone = tree.clone();
            let proof_by_index = tree_clone.inclusion_proof_by_index(idx);

            // Get proof using the data-based method
            let mut tree_data = tree.clone();
            let proof_by_data = tree_data.inclusion_proof(&data[idx]);

            // Both proofs should be identical
            assert_eq!(proof_by_index, proof_by_data);

            // Both proofs should verify
            assert!(MerkleTreeKeccak::verify_inclusion_proof(
                &data[idx],
                &proof_by_index,
                &root
            ));
            assert!(MerkleTreeKeccak::verify_inclusion_proof(
                &data[idx],
                &proof_by_data,
                &root
            ));
        }
    }

    #[test]
    fn test_inclusion_proof_by_index_incomplete_tree_single() {
        let data = generate_random_data(SIZE_DATA_INCOMPLETE);
        let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();

        let mut tree = MerkleTreeKeccak::new();
        tree.ingest_data(&refs);
        let root = tree.compute_root();

        // test all indices
        for idx in 0..data.len() {
            let mut tree_clone = tree.clone();
            let proof_by_index = tree_clone.inclusion_proof_by_index(idx);

            let mut tree_data = tree.clone();
            let proof_by_data = tree_data.inclusion_proof(&data[idx]);

            assert_eq!(proof_by_index, proof_by_data);
            assert!(MerkleTreeKeccak::verify_inclusion_proof(
                &data[idx],
                &proof_by_index,
                &root
            ));
        }
    }

    #[test]
    fn test_inclusion_proof_by_index_edge_cases_single() {
        for size in [1, 2, 3, 4, 5, 15, 16, 17] {
            let data = generate_random_data(size);
            let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();

            let mut tree = MerkleTreeKeccak::new();
            tree.ingest_data(&refs);
            let root = tree.compute_root();

            // Test first, middle, and last indices
            let test_indices = if size > 0 {
                vec![0, size / 2, size - 1]
            } else {
                vec![]
            };

            for idx in test_indices {
                let mut tree_clone = tree.clone();
                let proof_by_index = tree_clone.inclusion_proof_by_index(idx);

                let mut tree_data = tree.clone();
                let proof_by_data = tree_data.inclusion_proof(&data[idx]);

                assert_eq!(proof_by_index, proof_by_data);
                assert!(MerkleTreeKeccak::verify_inclusion_proof(
                    &data[idx],
                    &proof_by_index,
                    &root
                ));
            }
        }
    }
}
