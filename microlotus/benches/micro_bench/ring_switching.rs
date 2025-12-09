use criterion::{criterion_group, criterion_main, Criterion};
use microlotus::{
    field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field, extension_field::ExtensionField},
    pcs::ring_switching::*,
};
use rand::{SeedableRng, rngs::StdRng};

type F = FermatPrimeField;
type K = FermatTower<FermatPrimeField>;

fn bench_pack_mle(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);

    let sizes = [1 << (K::LOG_DEGREE + 2), 1 << (K::LOG_DEGREE + 3), 1 << (K::LOG_DEGREE + 4), 1 << (K::LOG_DEGREE + 5)];

    for &size in &sizes {
        let subfield_mle: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
        c.bench_function(&format!("pack_mle_size{}", size), |bench| {
            bench.iter(|| pack_mle::<F, K>(&subfield_mle))
        });
    }
    
    // non-multiple of extension degree
    let non_multiple_size = 20;
    let subfield_mle: Vec<F> = (0..non_multiple_size).map(|_| F::random(&mut rng)).collect();
    c.bench_function(&format!("pack_mle_size{}_non_multiple", non_multiple_size), |bench| {
        bench.iter(|| pack_mle::<F, K>(&subfield_mle))
    });
}

fn bench_unpack_mle(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);

    for &packed_size in &[4, 8, 16, 32] {
        let packed_mle: Vec<K> = (0..packed_size).map(|_| K::random(&mut rng)).collect();
        
        c.bench_function(&format!("unpack_mle_packed_size{}", packed_size), |bench| {
            bench.iter(|| unpack_mle::<F, K>(&packed_mle))
        });
    }
}

fn bench_lift_unpacked_mle_coeffs(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    for &size in &[100, 1000, 10000, 100000] {
        let subfield_mle: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
        
        c.bench_function(&format!("lift_unpacked_mle_coeffs_size{}", size), |bench| {
            bench.iter(|| lift_unpacked_mle_coeffs::<F, K>(&subfield_mle))
        });
    }
}

fn bench_unlift_mle_coeffs(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    for &size in &[100, 1000, 10000, 100000] {
        let lifted_mle: Vec<K> = (0..size).map(|_| K::random(&mut rng)).collect();
        
        c.bench_function(&format!("unlift_mle_coeffs_size{}", size), |bench| {
            bench.iter(|| unlift_mle_coeffs::<F, K>(&lifted_mle))
        });
    }
}

fn bench_lift_subfield_matrix_elements(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);
    for &(rows, cols) in &[(4, 4), (8, 8), (16, 16), (32, 32)] {
        let small_field_matrix: Vec<Vec<F>> = (0..rows)
            .map(|_| (0..cols).map(|_| F::random(&mut rng)).collect())
            .collect();
        
        c.bench_function(&format!("lift_subfield_matrix_elements_{}x{}", rows, cols), |bench| {
            bench.iter(|| lift_subfield_matrix_elements::<F, K>(&small_field_matrix))
        });
    }
}

fn bench_ring_switch_eq_indicator(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);

    for &z_size in &[4, 6, 8, 10] {
        let z_values: Vec<K> = (0..z_size).map(|_| K::random(&mut rng)).collect();
        let batching_scalars: Vec<K> = (0..(1 << K::LOG_DEGREE)).map(|_| K::random(&mut rng)).collect();
        
        c.bench_function(&format!("ring_switch_eq_indicator_z_size{}", z_size), |bench| {
            bench.iter(|| ring_switch_eq_indicator::<F, K>(&z_values, &batching_scalars))
        });
    }
}

fn bench_ring_switch_eq_eval_methods(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);

    for &z_size in &[4, 6, 8, 10, 12] {
        let eval_point_upper: Vec<K> = (0..z_size).map(|_| K::random(&mut rng)).collect();
        let batching_scalars: Vec<K> = (0..K::LOG_DEGREE).map(|_| K::random(&mut rng)).collect();
        let challenges: Vec<K> = (0..z_size).map(|_| K::random(&mut rng)).collect();
        
        c.bench_function(&format!("ring_switch_eq_eval_manual_fold_z_size{}", z_size), |bench| {
            bench.iter(|| {
                let rs_eq_mle = ring_switch_eq_indicator::<F, K>(&eval_point_upper, &batching_scalars);
                let mut folded = rs_eq_mle;
                for r in &challenges {
                    let half = folded.len() / 2;
                    folded = (0..half)
                        .map(|i| folded[i] + (folded[i + half] - folded[i]) * *r)
                        .collect::<Vec<K>>();
                }
                assert_eq!(folded.len(), 1);
                folded[0]
            })
        });
        
        let mut challenges_rev = challenges.clone();
        challenges_rev.reverse();
        c.bench_function(&format!("ring_switch_eq_eval_succinct_z_size{}", z_size), |bench| {
            bench.iter(|| {
                let mut challenges_rev = challenges.clone();
                challenges_rev.reverse();
                ring_switch_eq_eval::<F, K>(&eval_point_upper, &batching_scalars, &challenges_rev)
            })
        });
    }
}

fn ring_switching_bench(c: &mut Criterion) {
    bench_pack_mle(c);
    bench_unpack_mle(c);
    bench_lift_unpacked_mle_coeffs(c);
    bench_unlift_mle_coeffs(c);
    bench_lift_subfield_matrix_elements(c);
    bench_ring_switch_eq_indicator(c);
    bench_ring_switch_eq_eval_methods(c);
}

criterion_group!(benches, ring_switching_bench);
criterion_main!(benches);