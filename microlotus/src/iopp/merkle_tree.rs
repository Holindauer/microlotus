#[cfg(feature = "parallel")]
use crate::core::utils::PAR_THRESHOLD;
use crate::core::proof::{Proof, ProofSizeComponent, merkle_inclusion_breakdown};
use crate::core::proof_bytes::{ProofBytes, ProofReader};
use crate::core::utils::Error;
use crate::profile;
use indexmap::IndexMap;
#[cfg(feature = "parallel")]
use rayon::prelude::*;
use sha3::{Digest, Keccak256};

pub trait MerkleTree: Clone + Send + Sync {
    type Digest: PartialEq + Clone;

    fn new() -> Self;
    fn ingest_data(&mut self, data: &[&[u8]]);
    fn build_tree(&mut self);
    fn compute_root(&mut self) -> Self::Digest;
    fn digest_to_bytes(digest: &Self::Digest) -> Vec<u8>;
    fn get_level_sizes(&mut self) -> Vec<usize>;
    fn get_digest(&mut self, level: usize, local_idx: usize) -> Option<Self::Digest>;
    fn get_num_levels(&mut self) -> usize;
    fn digest_from_bytes(bytes: &[u8]) -> Self::Digest;
    fn hash_single(data: &[u8]) -> Self::Digest;
    fn hash_pair(left: &Self::Digest, right: &Self::Digest) -> Self::Digest;
}

const N_KECCAK_BYTES: usize = 32;

/// keccak 256 bit digest
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct KeccakDigest(pub [u8; N_KECCAK_BYTES]);

/// Merkle tree with Keccak 256 hashes.
///
/// Stores all built tree levels and recomputes intermediate layers when `compute_root()` is
/// called after new leaves are ingested.
#[derive(Clone)]
pub struct MerkleTreeKeccak {
    levels: Vec<Vec<KeccakDigest>>,
    tree_built: bool,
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

    fn digest_to_bytes(digest: &KeccakDigest) -> Vec<u8> {
        digest.0.to_vec()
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

pub fn expected_merkle_level_sizes(mut num_leaves: usize) -> Vec<usize> {
    assert!(num_leaves > 0);

    let mut sizes = vec![num_leaves];

    while num_leaves > 1 {
        num_leaves = (num_leaves + 1) / 2;
        sizes.push(num_leaves);
    }

    sizes
}

/// Typed Merkle multi-inclusion proof.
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
#[derive(Clone)]
pub struct MultiInclusionProof<MT: MerkleTree> {
    pub root: Option<MT::Digest>,
    pub digests: IndexMap<usize, MT::Digest>,
    pub leaves: IndexMap<usize, Vec<u8>>,
    pub level_sizes: Vec<usize>,
}

impl<MT: MerkleTree> MultiInclusionProof<MT> {
    pub fn new() -> Self {
        Self {
            root: None,
            digests: IndexMap::new(),
            leaves: IndexMap::new(),
            level_sizes: Vec::new(),
        }
    }

    /// Assumes tree has already been built. Stores the leaf bytes under the same global
    /// indexing as the full tree. Only leaf indices contain non-hash data. Verification
    /// re-hashes the leaf bytes instead of storing leaf digests directly.
    pub fn append_proof_by_index(&mut self, tree: &mut MT, leaf_idx: usize, leaf_data: &[u8]) {
        if self.root.is_none() {
            self.root = Some(tree.compute_root());
        }

        // on first call, the tree is built, write level sizes
        if self.level_sizes.is_empty() {
            self.level_sizes = tree.get_level_sizes();
        }

        debug_assert!(
            leaf_idx < self.level_sizes[0],
            "leaf index out of range for Merkle tree"
        );

        if let Some(existing) = self.leaves.get(&leaf_idx) {
            debug_assert_eq!(
                existing.as_slice(),
                leaf_data,
                "inconsistent leaf data at index"
            );
        } else {
            self.leaves.insert(leaf_idx, leaf_data.to_vec());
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
                        self.digests.insert(sib_global, digest);
                    }
                }
            }

            // local index of hashed pair in next layer up
            layer_idx >>= 1;
            // update level_offset for next level
            level_offset += level_len;
        }
    }

    pub fn get_leaf(&self, leaf_idx: usize) -> &[u8] {
        self.leaves
            .get(&leaf_idx)
            .map(|data| data.as_slice())
            .unwrap_or_else(|| panic!("no leaf data at index {leaf_idx}"))
    }

    pub fn verify(
        &self,
        expected_root: &MT::Digest,
        expected_indices: &[usize],
        expected_num_leaves: usize,
    ) {
        assert!(
            self.root.as_ref().unwrap() == expected_root,
            "Merkle root mismatch"
        );
        assert!(
            !self.level_sizes.is_empty(),
            "missing Merkle level geometry"
        );
        assert_eq!(
            self.level_sizes,
            expected_merkle_level_sizes(expected_num_leaves),
            "incorrect Merkle level geometry"
        );

        let mut expected = expected_indices.to_vec();
        expected.sort_unstable();
        expected.dedup();

        for &idx in &expected {
            assert!(
                idx < expected_num_leaves,
                "leaf index {idx} out of range for codeword length {expected_num_leaves}"
            );
        }

        let mut supplied = self.leaves.keys().copied().collect::<Vec<_>>();
        supplied.sort_unstable();

        assert_eq!(
            supplied, expected,
            "supplied leaf set does not match expected query set"
        );

        for idx in expected {
            self.verify_leaf(expected_root, idx);
        }
    }

    fn verify_leaf(&self, expected_root: &MT::Digest, leaf_idx: usize) {
        let data = self.get_leaf(leaf_idx);
        let mut curr_hash = MT::hash_single(data);
        let mut layer_idx = leaf_idx;
        let mut level_offset = 0;

        for level in 0..self.level_sizes.len() - 1 {
            let level_len = self.level_sizes[level];
            let is_left = (layer_idx & 1) == 0;

            if is_left {
                let sib_local = layer_idx + 1;
                let sib_global = level_offset + sib_local;

                if sib_local < level_len {
                    let sib_digest = self
                        .digests
                        .get(&sib_global)
                        .expect("missing authentication digest");
                    curr_hash = MT::hash_pair(&curr_hash, sib_digest);
                }
            } else {
                let sib_local = layer_idx - 1;
                let sib_global = level_offset + sib_local;

                let sib_digest = self
                    .digests
                    .get(&sib_global)
                    .expect("missing authentication digest");
                curr_hash = MT::hash_pair(sib_digest, &curr_hash);
            }

            layer_idx >>= 1;
            level_offset += level_len;
        }

        assert!(
            curr_hash == *expected_root,
            "leaf inclusion path does not reach root"
        );
    }

    pub fn root(&self) -> &MT::Digest {
        self.root.as_ref().expect("missing Merkle commitment root")
    }
}

impl<MT: MerkleTree> ProofBytes for MultiInclusionProof<MT> {
    fn write_proof(&self, out: &mut Vec<u8>) {
        out.push(u8::from(self.root.is_some()));
        if let Some(root) = &self.root {
            crate::core::proof_bytes::write_digest::<MT>(out, root);
        }

        crate::core::proof_bytes::write_u32(out, self.digests.len() as u32);
        for (idx, digest) in &self.digests {
            crate::core::proof_bytes::write_u32(out, *idx as u32);
            crate::core::proof_bytes::write_digest::<MT>(out, digest);
        }

        crate::core::proof_bytes::write_u32(out, self.leaves.len() as u32);
        for (idx, leaf) in &self.leaves {
            crate::core::proof_bytes::write_u32(out, *idx as u32);
            crate::core::proof_bytes::write_byte_slice(out, leaf);
        }

        crate::core::proof_bytes::write_u32(out, self.level_sizes.len() as u32);
        for size in &self.level_sizes {
            crate::core::proof_bytes::write_u32(out, *size as u32);
        }
    }
}

impl<MT: MerkleTree> Proof for MultiInclusionProof<MT> {
    fn read_from(reader: &mut ProofReader<'_>) -> Result<Self, Error> {
        let has_root = reader.read_u8()? != 0;
        let root = if has_root {
            Some(reader.read_digest::<MT>()?)
        } else {
            None
        };

        let mut digests = IndexMap::new();
        for _ in 0..reader.read_u32()? as usize {
            let idx = reader.read_u32()? as usize;
            digests.insert(idx, reader.read_digest::<MT>()?);
        }

        let mut leaves = IndexMap::new();
        for _ in 0..reader.read_u32()? as usize {
            let idx = reader.read_u32()? as usize;
            leaves.insert(idx, reader.read_byte_slice()?);
        }

        let mut level_sizes = Vec::new();
        for _ in 0..reader.read_u32()? as usize {
            level_sizes.push(reader.read_u32()? as usize);
        }

        Ok(Self {
            root,
            digests,
            leaves,
            level_sizes,
        })
    }

    fn proof_size_breakdown(&self) -> Vec<ProofSizeComponent> {
        vec![merkle_inclusion_breakdown::<MT>("merkle_inclusion", self)]
    }
}

impl<MT: MerkleTree> MultiInclusionProof<MT> {
    pub fn proof_size_bytes(&self) -> usize {
        ProofBytes::proof_size_bytes(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::test_utils::random_bytes;

    const SIZE_DATA_COMPLETE: usize = 1 << 6;
    const SIZE_DATA_INCOMPLETE: usize = (1 << 6) - 7;

    fn test_multi_inclusion_proof(data_size: usize, valid_leaves: bool) {
        let all_data = random_bytes(data_size);
        let refs: Vec<&[u8]> = all_data.iter().map(|v| v.as_slice()).collect();

        // build tree
        let mut tree = MerkleTreeKeccak::new();
        tree.ingest_data(&refs);
        let root = tree.compute_root();

        // setup inclusion proof for prover
        let mut prover_multi_proof = MultiInclusionProof::<MerkleTreeKeccak>::new();

        // append next proof and verify all leaves up to this point for each data point
        let mut expected_indices = Vec::new();
        for (idx, item) in all_data.iter().enumerate() {
            prover_multi_proof.append_proof_by_index(&mut tree, idx, item);
            expected_indices.push(idx);

            assert_eq!(prover_multi_proof.get_leaf(idx), item.as_slice());
            assert_eq!(
                MerkleTreeKeccak::hash_single(prover_multi_proof.get_leaf(idx)),
                tree.get_digest(0, idx).unwrap()
            );
            prover_multi_proof.verify(&root, &expected_indices, data_size);
        }

        if !valid_leaves {
            prover_multi_proof.leaves.get_mut(&0).unwrap()[0] += 1;
        }

        prover_multi_proof.verify(&root, &expected_indices, data_size);
    }

    #[test]
    fn test_valid_complete_tree_multi() {
        test_multi_inclusion_proof(SIZE_DATA_COMPLETE, true);
    }

    #[test]
    fn test_valid_incomplete_tree_multi() {
        test_multi_inclusion_proof(SIZE_DATA_INCOMPLETE, true);
    }

    #[test]
    #[should_panic]
    fn test_invalid_complete_tree_multi() {
        test_multi_inclusion_proof(SIZE_DATA_COMPLETE, false);
    }

    #[test]
    #[should_panic]
    fn test_invalid_incomplete_tree_multi() {
        test_multi_inclusion_proof(SIZE_DATA_INCOMPLETE, false);
    }

    #[test]
    fn test_expected_merkle_level_sizes_incomplete_tree() {
        assert_eq!(
            expected_merkle_level_sizes(57),
            vec![57, 29, 15, 8, 4, 2, 1]
        );
    }
}
