use criterion::{Criterion, criterion_group, criterion_main};
use microlotus::iopp::merkle_tree::{InclusionProof, MerkleTree, MerkleTreeKeccak};
use rand::{Rng, SeedableRng, rngs::StdRng};

const DATA_SIZE: usize = 32;
const SIZES: [usize; 3] = [1_000, 10_000, 100_000];

fn random_leaves(count: usize) -> Vec<Vec<u8>> {
    let mut rng = StdRng::seed_from_u64(0);
    (0..count)
        .map(|_| {
            (0..DATA_SIZE)
                .map(|_| rng.random_range(0..=255u8))
                .collect()
        })
        .collect()
}

fn build_tree(leaves: &[Vec<u8>]) -> MerkleTreeKeccak {
    let refs: Vec<&[u8]> = leaves.iter().map(|v| v.as_slice()).collect();
    let mut tree = MerkleTreeKeccak::new();
    tree.ingest_data(&refs);
    tree.build_tree();
    tree
}

fn merkle_tree_bench(c: &mut Criterion) {
    for &size in &SIZES {
        let leaves = random_leaves(size);
        let refs: Vec<&[u8]> = leaves.iter().map(|v| v.as_slice()).collect();

        c.bench_function(&format!("ingest_and_build_{size}"), |b| {
            b.iter(|| {
                let mut tree = MerkleTreeKeccak::new();
                tree.ingest_data(&refs);
                tree.build_tree();
            })
        });

        let tree = build_tree(&leaves);
        c.bench_function(&format!("compute_root_{size}"), |b| {
            b.iter(|| {
                let mut tree = tree.clone();
                tree.compute_root()
            })
        });

        c.bench_function(&format!("inclusion_proof_{size}"), |b| {
            b.iter(|| {
                let mut tree = tree.clone();
                tree.inclusion_proof_by_index(size / 2)
            })
        });

        let root = {
            let mut t = tree.clone();
            t.compute_root()
        };
        let proof = {
            let mut t = tree.clone();
            t.inclusion_proof(&leaves[0])
        };
        c.bench_function(&format!("verify_inclusion_{size}"), |b| {
            b.iter(|| MerkleTreeKeccak::verify_inclusion_proof(&leaves[0], &proof, &root))
        });

        c.bench_function(&format!("proof_serde_{size}"), |b| {
            b.iter(|| {
                let bytes = proof.to_bytes();
                InclusionProof::from_bytes(&bytes)
            })
        });
    }
}

criterion_group!(benches, merkle_tree_bench);
criterion_main!(benches);
