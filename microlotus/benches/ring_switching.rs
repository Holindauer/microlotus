use criterion::{Criterion, criterion_group, criterion_main};
use microlotus::{
    core::utils::{inner_product, tensor_expand, tensor_expand_in_place},
    field::{
        extension_field::ExtensionField, fermat::Fp257, field::Field, tower::TrinomialTower16,
    },
    pcs::ring_switching::{
        lift_subfield_matrix_elements, lift_unpacked_mle_coeffs, pack_mle, ring_switch_eq_eval,
        ring_switch_eq_indicator, unlift_mle_coeffs, unpack_mle,
    },
};
use rand::{SeedableRng, rngs::StdRng};

type F = Fp257;
type K = TrinomialTower16<Fp257>;

fn ring_switching_bench(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0);

    for &size in &[
        1 << (K::LOG_DEGREE + 2),
        1 << (K::LOG_DEGREE + 4),
        1 << (K::LOG_DEGREE + 6),
    ] {
        let subfield_mle: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
        c.bench_function(&format!("pack_mle_{size}"), |bench| {
            bench.iter(|| pack_mle::<F, K>(&subfield_mle))
        });
    }

    for &packed_size in &[8, 32] {
        let packed_mle: Vec<K> = (0..packed_size).map(|_| K::random(&mut rng)).collect();
        c.bench_function(&format!("unpack_mle_{packed_size}"), |bench| {
            bench.iter(|| unpack_mle::<F, K>(&packed_mle))
        });
    }

    for &size in &[1_000, 10_000] {
        let subfield_mle: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
        let lifted_mle: Vec<K> = (0..size).map(|_| K::random(&mut rng)).collect();
        c.bench_function(&format!("lift_unpacked_mle_coeffs_{size}"), |bench| {
            bench.iter(|| lift_unpacked_mle_coeffs::<F, K>(&subfield_mle))
        });
        c.bench_function(&format!("unlift_mle_coeffs_{size}"), |bench| {
            bench.iter(|| unlift_mle_coeffs::<F, K>(&lifted_mle))
        });
    }

    for &(rows, cols) in &[(8, 8), (32, 32)] {
        let matrix: Vec<Vec<F>> = (0..rows)
            .map(|_| (0..cols).map(|_| F::random(&mut rng)).collect())
            .collect();
        c.bench_function(&format!("lift_subfield_matrix_{rows}x{cols}"), |bench| {
            bench.iter(|| lift_subfield_matrix_elements::<F, K>(&matrix))
        });
    }

    let kappa = K::LOG_DEGREE;
    for &ell_prime in &[8, 12, 16] {
        let z_vals: Vec<K> = (0..ell_prime).map(|_| K::random(&mut rng)).collect();
        let eval_point: Vec<K> = (0..ell_prime).map(|_| K::random(&mut rng)).collect();
        let batching_scalars: Vec<K> = (0..kappa).map(|_| K::random(&mut rng)).collect();

        c.bench_function(&format!("rs_eq_tensor_{ell_prime}"), |bench| {
            bench.iter(|| {
                let rs_eq = ring_switch_eq_indicator::<F, K>(&z_vals, &batching_scalars);
                let eq = tensor_expand(&eval_point);
                inner_product(&rs_eq, &eq)
            })
        });

        c.bench_function(&format!("rs_eq_succinct_{ell_prime}"), |bench| {
            bench.iter(|| {
                let mut eq_batching = vec![K::ZERO; 1 << kappa];
                tensor_expand_in_place(&batching_scalars, &mut eq_batching);
                ring_switch_eq_eval::<F, K>(&z_vals, &eq_batching, &eval_point)
            })
        });
    }
}

criterion_group!(benches, ring_switching_bench);
criterion_main!(benches);
