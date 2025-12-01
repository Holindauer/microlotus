// use criterion::{criterion_group, criterion_main, Criterion};
// use microlotus::{
//     field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
//     core::{utils::*, test_utils::random_mle},
//     iopp::random_foldable_code::RandomFoldableCode,
// };
// use rand::{SeedableRng, rngs::StdRng, Rng};

// type F = FermatPrimeField;
// type K = FermatTower<FermatPrimeField>;

// fn bench_lerp(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let lo = F::random(&mut rng);
//     let hi = F::random(&mut rng);
//     let x = F::random(&mut rng);
    
//     c.bench_function("lerp", |b| { b.iter(|| lerp(lo, hi, x))});
// }

// fn bench_unit_vector(c: &mut Criterion) {
//     let sizes = [4, 8, 16, 32];
    
//     for &k in &sizes {
//         for &index in &[0, k / 2, k - 1] {
//             c.bench_function(&format!("unit_vector_k{}_idx{}", k, index), |b| {
//                 b.iter(|| unit_vector::<F>(k, index))
//             });
//         }
//     }
// }

// fn bench_kronecker_product(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let sizes = [(4, 4), (8, 4), (16, 8), (32, 16)];
    
//     for &(a_size, b_size) in &sizes {
//         let vec_a: Vec<F> = (0..a_size).map(|_| F::random(&mut rng)).collect();
//         let vec_b: Vec<F> = (0..b_size).map(|_| F::random(&mut rng)).collect();
        
//         c.bench_function(&format!("kronecker_product_{}x{}", a_size, b_size), |bench| {
//             bench.iter(|| kronecker_product(&vec_a, &vec_b))
//         });
//     }
// }

// fn bench_n_ary_kronecker_product(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
    
//     // Test with 3 vectors
//     let slices = vec![
//         (0..4).map(|_| F::random(&mut rng)).collect::<Vec<F>>(),
//         (0..4).map(|_| F::random(&mut rng)).collect::<Vec<F>>(),
//         (0..4).map(|_| F::random(&mut rng)).collect::<Vec<F>>(),
//     ];
    
//     c.bench_function("n_ary_kronecker_product_3x4", |b| {
//         b.iter(|| n_ary_kronecker_product(&slices))
//     });
    
//     // Test with 4 vectors
//     let slices_4 = vec![
//         (0..2).map(|_| F::random(&mut rng)).collect::<Vec<F>>(),
//         (0..2).map(|_| F::random(&mut rng)).collect::<Vec<F>>(),
//         (0..2).map(|_| F::random(&mut rng)).collect::<Vec<F>>(),
//         (0..2).map(|_| F::random(&mut rng)).collect::<Vec<F>>(),
//     ];
    
//     c.bench_function("n_ary_kronecker_product_4x2", |b| {
//         b.iter(|| n_ary_kronecker_product(&slices_4))
//     });
// }

// fn bench_d_dimensional_one_hot(c: &mut Criterion) {
//     for &(k_total, d, index) in &[(8, 1, 3),  (8, 3, 2),  (16, 2, 5),   (16, 4, 7),   (32, 1, 15),  (32, 5, 10),  (64, 2, 20),  (64, 3, 30)] {
//         c.bench_function(&format!("d_dimensional_one_hot_k{}_d{}_idx{}", k_total, d, index), |b| {
//             b.iter(|| d_dimensional_one_hot::<F>(k_total, d, index))
//         });
//     }
// }

// fn bench_d_dim_one_hot_matrix(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
    
//     for &(k, n, d) in &[(8, 4, 1),  (8, 4, 3),   (16, 8, 2),  (16, 4, 4),  (32, 16, 1), (32, 16, 5), (64, 8, 2),  (64, 8, 3)] {
//         let indices: Vec<usize> = (0..n).map(|_| rng.random_range(0..k)).collect();
        
//         c.bench_function(&format!("d_dim_one_hot_matrix_k{}_n{}_d{}", k, n, d), |b| {
//             b.iter(|| d_dim_one_hot_matrix::<F>(&indices, k, d))
//         });
//     }
// }

// fn bench_serialize_field_elements(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let sizes = [10, 100, 1000, 10000];
    
//     for &size in &sizes {
//         let elements: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
        
//         c.bench_function(&format!("serialize_field_elements_{}", size), |b| {
//             b.iter(|| serialize_field_elements(&elements))
//         });
//     }
// }

// fn bench_flatten_matrix(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
    
//     for &(rows, cols) in &[(4, 4), (8, 8), (16, 16), (32, 32)] {
//         let matrix: Vec<Vec<F>> = (0..rows)
//             .map(|_| (0..cols).map(|_| F::random(&mut rng)).collect())
//             .collect();
        
//         c.bench_function(&format!("flatten_matrix_{}x{}", rows, cols), |b| {
//             b.iter(|| flatten_matrix(&matrix))
//         });
//     }
// }

// fn bench_interpolate2(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);

//     let points = [(F::random(&mut rng), F::random(&mut rng))];
//     let x = F::random(&mut rng);
    
//     c.bench_function("interpolate2", |b| {
//         b.iter(|| interpolate2(&points, x))
//     });
// }

// fn bench_eq_r_eval(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let sizes = [4, 8, 16, 32];
    
//     for &size in &sizes {
//         let x: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
//         let r: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
        
//         c.bench_function(&format!("eq_r_eval_size{}", size), |b| {
//             b.iter(|| eq_r_eval(&x, &r))
//         });
//     }
// }

// fn bench_inner_product_seq(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let sizes = [100, 1000, 10000, 100000];
    
//     for &size in &sizes {
//         let vec_a: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
//         let vec_b: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
        
//         c.bench_function(&format!("inner_product_seq_{}", size), |bench| {
//             bench.iter(|| inner_product(&vec_a, &vec_b))
//         });
//     }
// }

// fn bench_tensor_expand_seq(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let sizes = [4, 8, 12, 16];
    
//     for &size in &sizes {
//         let challenges: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
        
//         c.bench_function(&format!("tensor_expand_seq_{}", size), |b| {
//             b.iter(|| tensor_expand(&challenges))
//         });
//     }
// }

// fn bench_fold_mle_low_to_high_seq(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let sizes = [8, 10, 12, 14];
    
//     for &n_vars in &sizes {
//         let mle = random_mle::<F>(&mut rng, n_vars);
//         let challenge = F::random(&mut rng);
        
//         c.bench_function(&format!("fold_mle_low_to_high_seq_{}", n_vars), |bench| {
//             bench.iter(|| {
//                 let mut mle_clone = mle.clone();
//                 fold_mle_low_to_high(&mut mle_clone, challenge);
//                 mle_clone
//             })
//         });
//     }
// }

// fn bench_fold_mle_high_to_low_seq(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let sizes = [8, 10, 12, 14];
    
//     for &n_vars in &sizes {
//         let mle = random_mle::<F>(&mut rng, n_vars);
//         let challenge = F::random(&mut rng);
        
//         c.bench_function(&format!("fold_mle_high_to_low_seq_{}", n_vars), |bench| {
//             bench.iter(|| {
//                 let mut mle_clone = mle.clone();
//                 fold_mle_high_to_low(&mut mle_clone, challenge);
//                 mle_clone
//             })
//         });
//     }
// }

// fn bench_fold_codeword_high_to_low_seq(c: &mut Criterion) {
//     let mut rng = StdRng::seed_from_u64(0);
//     let log_ns = [8, 10, 12];
//     const INV_LOG_RATE: usize = 1;
//     const RFC_SEED: u64 = 0;
    
//     for &log_n in &log_ns {
//         let encoding_scheme = RandomFoldableCode::<K>::new(log_n, INV_LOG_RATE, RFC_SEED);
//         let values: Vec<K> = (0..(1 << log_n)).map(|_| K::random(&mut rng)).collect();
//         let challenge = K::random(&mut rng);
//         let round = 0;
//         let preimage_log_n = log_n;
        
//         c.bench_function(&format!("fold_codeword_high_to_low_seq_log_n{}", log_n), |bench| {
//             bench.iter(|| {
//                 let mut values_clone = values.clone();
//                 fold_codeword_high_to_low(&mut values_clone, challenge, &encoding_scheme, round, preimage_log_n);
//                 values_clone
//             })
//         });
//     }
// }

// fn utils_bench(c: &mut Criterion) {
//     bench_lerp(c);
//     bench_d_dim_one_hot_matrix(c);
//     bench_d_dimensional_one_hot(c);
//     bench_unit_vector(c);
//     bench_kronecker_product(c);
//     bench_n_ary_kronecker_product(c);
//     bench_serialize_field_elements(c);
//     bench_flatten_matrix(c);
//     bench_interpolate2(c);
//     bench_eq_r_eval(c);
//     bench_inner_product_seq(c);
//     bench_tensor_expand_seq(c);
//     bench_fold_mle_low_to_high_seq(c);
//     bench_fold_mle_high_to_low_seq(c);
//     bench_fold_codeword_high_to_low_seq(c);
// }

// criterion_group!(benches, utils_bench);
// criterion_main!(benches);

