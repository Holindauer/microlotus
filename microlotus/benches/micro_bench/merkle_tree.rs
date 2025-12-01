// use criterion::{criterion_group, criterion_main, Criterion};
// use microlotus::iopp::merkle_tree::{MerkleTree, MerkleTreeKeccak, InclusionProof};
// use rand::{SeedableRng, rngs::StdRng, Rng};

// fn generate_random_data(count: usize, data_size: usize) -> Vec<Vec<u8>> {
//     let mut rng = StdRng::seed_from_u64(0);
//     (0..count)
//         .map(|_| {
//             (0..data_size)
//                 .map(|_| rng.random_range(0..=255u8))
//                 .collect()
//         })
//         .collect()
// }

// fn bench_merkle_tree_new(c: &mut Criterion) {
//     c.bench_function("merkle_tree_new", |b| {
//         b.iter(|| MerkleTreeKeccak::new())
//     });
// }

// fn bench_merkle_tree_ingest_data(c: &mut Criterion) {
//     let data_size = 32; // 32 bytes per item
    
//     for &size in &[100, 1000, 10000, 100000] {
//         let data = generate_random_data(size, data_size);
//         let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();
        
//         c.bench_function(&format!("merkle_tree_ingest_data_size{}", size), |b| {
//             b.iter(|| {
//                 let mut tree = MerkleTreeKeccak::new();
//                 tree.ingest_data(&refs);
//             })
//         });
//     }
// }

// fn bench_merkle_tree_ingest_data_seq(c: &mut Criterion) {
//     let data_size = 32;
    
//     for &size in &[100, 1000, 10000, 100000] {
//         let data = generate_random_data(size, data_size);
//         let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();
        
//         c.bench_function(&format!("merkle_tree_ingest_data_seq_size{}", size), |b| {
//             b.iter(|| {
//                 let mut tree = MerkleTreeKeccak::new();
//                 tree.ingest_data_seq(&refs);
//             })
//         });
//     }
// }

// fn bench_merkle_tree_ingest_data_par(c: &mut Criterion) {
//     let data_size = 32;
    
//     for &size in &[100, 1000, 10000, 100000] {
//         let data = generate_random_data(size, data_size);
//         let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();
        
//         c.bench_function(&format!("merkle_tree_ingest_data_par_size{}", size), |b| {
//             b.iter(|| {
//                 let mut tree = MerkleTreeKeccak::new();
//                 tree.ingest_data_par(&refs);
//             })
//         });
//     }
// }

// fn bench_merkle_tree_build_tree_seq(c: &mut Criterion) {
//     let data_size = 32;
    
//     for &size in &[100, 1000, 10000, 100000] {
//         let data = generate_random_data(size, data_size);
//         let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();
        
//         c.bench_function(&format!("merkle_tree_build_tree_seq_size{}", size), |b| {
//             b.iter(|| {
//                 let mut tree = MerkleTreeKeccak::new();
//                 tree.ingest_data_seq(&refs);
//                 tree.build_tree_seq();
//             })
//         });
//     }
// }

// fn bench_merkle_tree_build_tree_par(c: &mut Criterion) {
//     let data_size = 32;
    
//     for &size in &[100, 1000, 10000, 100000] {
//         let data = generate_random_data(size, data_size);
//         let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();
        
//         c.bench_function(&format!("merkle_tree_build_tree_par_size{}", size), |b| {
//             b.iter(|| {
//                 let mut tree = MerkleTreeKeccak::new();
//                 tree.ingest_data_par(&refs);
//                 tree.build_tree_par();
//             })
//         });
//     }
// }

// fn bench_merkle_tree_compute_root(c: &mut Criterion) {
//     let data_size = 32;
    
//     for &size in &[100, 1000, 10000, 100000] {
//         let data = generate_random_data(size, data_size);
//         let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();
        
//         let mut tree = MerkleTreeKeccak::new();
//         tree.ingest_data(&refs);
        
//         c.bench_function(&format!("merkle_tree_compute_root_size{}", size), |b| {
//             b.iter(|| {
//                 let mut tree_clone = tree.clone();
//                 tree_clone.compute_root()
//             })
//         });
//     }
// }

// fn bench_merkle_tree_inclusion_proof(c: &mut Criterion) {
//     let data_size = 32;
    
//     for &size in &[100, 1000, 10000, 100000] {
//         let data = generate_random_data(size, data_size);
//         let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();
        
//         let mut tree = MerkleTreeKeccak::new();
//         tree.ingest_data(&refs);
//         tree.build_tree();
//         let test_data = &data[0];
        
//         c.bench_function(&format!("merkle_tree_inclusion_proof_size{}", size), |b| {
//             b.iter(|| {
//                 let mut tree_clone = tree.clone();
//                 tree_clone.inclusion_proof(test_data)
//             })
//         });
//     }
// }

// fn bench_merkle_tree_inclusion_proof_by_index(c: &mut Criterion) {
//     let data_size = 32;
    
//     for &size in &[100, 1000, 10000, 100000] {
//         let data = generate_random_data(size, data_size);
//         let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();
        
//         let mut tree = MerkleTreeKeccak::new();
//         tree.ingest_data(&refs);
//         tree.build_tree();
        
//         // Test different indices: first, middle, last
//         let test_indices = if size > 0 {
//             vec![0, size / 2, size - 1]
//         } else {
//             vec![]
//         };
        
//         for &idx in &test_indices {
//             c.bench_function(&format!("merkle_tree_inclusion_proof_by_index_size{}_idx{}", size, idx), |b| {
//                 b.iter(|| {
//                     let mut tree_clone = tree.clone();
//                     tree_clone.inclusion_proof_by_index(idx)
//                 })
//             });
//         }
//     }
// }

// fn bench_merkle_tree_verify_inclusion_proof(c: &mut Criterion) {
//     let data_size = 32;
    
//     for &size in &[100, 1000, 10000, 100000] {
//         let data = generate_random_data(size, data_size);
//         let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();
        
//         let mut tree = MerkleTreeKeccak::new();
//         tree.ingest_data(&refs);
//         let root = tree.compute_root();
//         let proof = tree.inclusion_proof(&data[0]);
//         let test_data = &data[0];
        
//         c.bench_function(&format!("merkle_tree_verify_inclusion_proof_size{}", size), |b| {
//             b.iter(|| {
//                 MerkleTreeKeccak::verify_inclusion_proof(test_data, &proof, &root)
//             })
//         });
//     }
// }

// fn bench_inclusion_proof_to_bytes(c: &mut Criterion) {
//     let data_size = 32;
    
//     for &size in &[100, 1000, 10000] {
//         let data = generate_random_data(size, data_size);
//         let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();
        
//         let mut tree = MerkleTreeKeccak::new();
//         tree.ingest_data(&refs);
//         let proof = tree.inclusion_proof(&data[0]);
        
//         c.bench_function(&format!("inclusion_proof_to_bytes_size{}", size), |b| {
//             b.iter(|| proof.to_bytes())
//         });
//     }
// }

// fn bench_inclusion_proof_from_bytes(c: &mut Criterion) {
//     let data_size = 32;
    
//     for &size in &[100, 1000, 10000] {
//         let data = generate_random_data(size, data_size);
//         let refs: Vec<&[u8]> = data.iter().map(|v| v.as_slice()).collect();
        
//         let mut tree = MerkleTreeKeccak::new();
//         tree.ingest_data(&refs);
//         let proof = tree.inclusion_proof(&data[0]);
//         let proof_bytes = proof.to_bytes();
        
//         c.bench_function(&format!("inclusion_proof_from_bytes_size{}", size), |b| {
//             b.iter(|| InclusionProof::from_bytes(&proof_bytes))
//         });
//     }
// }

// fn merkle_tree_bench(c: &mut Criterion) {
//     bench_merkle_tree_new(c);
//     bench_merkle_tree_ingest_data(c);
//     bench_merkle_tree_ingest_data_seq(c);
//     bench_merkle_tree_ingest_data_par(c);
//     bench_merkle_tree_build_tree_seq(c);
//     bench_merkle_tree_build_tree_par(c);
//     bench_merkle_tree_compute_root(c);
//     bench_merkle_tree_inclusion_proof(c);
//     bench_merkle_tree_inclusion_proof_by_index(c);
//     bench_merkle_tree_verify_inclusion_proof(c);
//     bench_inclusion_proof_to_bytes(c);
//     bench_inclusion_proof_from_bytes(c);
// }

// criterion_group!(benches, merkle_tree_bench);
// criterion_main!(benches);

