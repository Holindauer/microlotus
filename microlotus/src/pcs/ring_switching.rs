#[allow(unused_imports)]
#[cfg(feature = "parallel")]
use rayon::prelude::*;

use crate::{
    field::{extension_field::ExtensionField, field::Field},
    core::utils::tensor_expand, pcs::tensor_algebra::TensorAlgebra,
    profile,
};

pub fn ring_switch_eq_indicator<F, K>(z_values: &[K], batching_scalars: &[K]) -> Vec<K>
where
    F: Field,
    K: Field + ExtensionField<F>,
{
    profile!("ring_switch_eq_indicator");
    
    let z_values_tensor = tensor_expand(z_values);
    let batching_scalars_tensor = tensor_expand(batching_scalars);

    let hypercube_vertices = 1 << z_values.len();

    #[cfg(feature = "parallel")] {
        (0..hypercube_vertices)
            .into_par_iter()
            .map(|hypercube_vertex| {
                profile!("ring_switch_eq_indicator_hot_loop");
                
                let mut rs_eq_mle_vertex = K::ZERO;
                let basis_decomposition = K::basis_decompose(z_values_tensor[hypercube_vertex]);
                for (index, small_field_elm) in basis_decomposition.enumerate() {
                    rs_eq_mle_vertex +=
                        batching_scalars_tensor[index] * K::lift(small_field_elm);
                }
                rs_eq_mle_vertex
            })
            .collect()
    }
    #[cfg(not(feature = "parallel"))] {
        let mut rs_eq_mle = vec![K::ZERO; hypercube_vertices];
        for hypercube_vertex in 0..hypercube_vertices {
            let basis_decomposition = K::basis_decompose(z_values_tensor[hypercube_vertex]);
            for (index, small_field_elm) in basis_decomposition.enumerate() {
                rs_eq_mle[hypercube_vertex] +=
                    batching_scalars_tensor[index] * K::lift(small_field_elm);
            }
        }
        rs_eq_mle
    }
}

/// evaluates the ring switched eq ind at a point in log time over tensor algebra arithmetic
/// each additional coord adds a constant time update to a single tensor algebra element
/// See remark 3.4 of https://eprint.iacr.org/2024/504.pdf
pub fn ring_switch_eq_eval<F, K>(z_vals: &[K], eq_batching_scalars: &[K], eval_point: &[K]) -> K
where
    F: Field,
    K: ExtensionField<F> + Copy,
{
    profile!("rs_eq_eval");
    
    debug_assert_eq!(z_vals.len(), eval_point.len());
    debug_assert_eq!(eq_batching_scalars.len(), 1 << K::LOG_DEGREE);

    // tensor algebra element accumulator (all ones in the vertical subring)
    let mut acc_tensor_alg = TensorAlgebra::<F>::from_vertical::<K>(K::ONE, 1 << K::LOG_DEGREE);
    let two_subfield = F::ONE + F::ONE;

    for (&v_i, &h_i) in z_vals.iter().zip(eval_point.iter()) {

        let h  = acc_tensor_alg.scale_vertical::<K>(&h_i);
        let v  = acc_tensor_alg.scale_horizontal::<K>(&v_i);
        let hv = h.scale_horizontal::<K>(&v_i);

        acc_tensor_alg = acc_tensor_alg.sub(&v).sub(&h).add(&hv.scale_scalar(two_subfield));
    }

    acc_tensor_alg.fold_vertical::<K>(eq_batching_scalars)
}

/// decomposes a packed multilinear extension into the concatenation of its subfield basis decompositions
pub fn unpack_mle<F, K>(packed_mle: &[K]) -> Vec<F>
where
    F: Field,
    K: Field + ExtensionField<F>,
{
    profile!("unpack_mle");
    
    let expected_size = packed_mle.len() * (1 << K::LOG_DEGREE);
    let mut result = Vec::with_capacity(expected_size);
    for &elm in packed_mle {
        result.extend(K::basis_decompose(elm));
    }
    result
}

/// lifts each coefficient of a small field multilinear extension to the large field
#[allow(dead_code)]
pub fn lift_unpacked_mle_coeffs<F, K>(subfield_mle: &[F]) -> Vec<K>
where
    F: Field,
    K: Field + ExtensionField<F>,
{
    profile!("lift_small_to_large_field");
    subfield_mle.iter().map(|&elm| K::lift(elm)).collect()
}

/// unlifts each coefficient of a large field multilinear extension back to the small field
/// This is the inverse of lift_unpacked_mle_coeffs
pub fn unlift_mle_coeffs<F, K>(lifted_mle: &[K]) -> Vec<F>
where
    F: Field,
    K: Field + ExtensionField<F>,
{
    profile!("unlift_large_to_small_field");
    lifted_mle.iter().map(|&elm| elm.first_basis_element()).collect()
}

/// lifts each coefficient of a small field multilinear extension to the large field
#[allow(dead_code)]
pub fn lift_subfield_matrix_elements<F, K>(small_field_matrix: &Vec<Vec<F>>) -> Vec<Vec<K>>
where
    F: Field,
    K: Field + ExtensionField<F>,
{
    profile!("lift_small_to_large_field");
    small_field_matrix.iter().map(
        |row| row.iter().map(|&elm| K::lift(elm)).collect()).collect()
}

// specific to fermat tower, pack_mle is only used in this context though
// regardless, it would be a good idea to generalize this...
const EXTENSION_DEGREE: usize = 16;

pub fn pack_mle<F, K>(subfield_mle: &[F]) -> Vec<K>
where
    F: Field,
    K: Field + ExtensionField<F>,
{
    profile!("pack_mle");

    let chunk_size = 1 << K::LOG_DEGREE;
    let num_chunks = (subfield_mle.len() + chunk_size - 1) / chunk_size;
    let mut result = Vec::with_capacity(num_chunks);

    for chunk in subfield_mle.chunks(chunk_size) {
        if chunk.len() == chunk_size {
            // slice to arr w/o vec alloc
            let arr: [F; EXTENSION_DEGREE] = chunk.try_into().unwrap();
            result.push(K::recombine_bases(arr.into()));
        } else {
            let mut padded = chunk.to_vec();
            padded.resize(chunk_size, F::ZERO);
            result.push(K::recombine_bases(padded));
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{field::{fermat::FermatPrimeField, fermat_tower::FermatTower}, core::utils::inner_product, core::utils::tensor_expand_in_place};
    use rand::{SeedableRng, rngs::StdRng};

    type F = FermatPrimeField;
    type K = FermatTower<F>;

    #[test]
    fn test_rs_eq_eval_off_hypercube() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let log_n = 12;
        let kappa = K::LOG_DEGREE;
        let ell_prime = log_n - kappa;

        let r: Vec<K> = (0..ell_prime).map(|_| K::random(&mut rng)).collect();
        let batching_scalars: Vec<K> = (0..kappa).map(|_| K::random(&mut rng)).collect();

        // compute full rs eq using indicator
        let rs_eq_mle = ring_switch_eq_indicator::<F, K>(&r, &batching_scalars);

        // sample an eval point
        let eval_point_off_cube: Vec<K> = (0..ell_prime).map(|_| K::random(&mut rng)).collect();
        let eq_eval_point_off_cube = tensor_expand(&eval_point_off_cube);

        // compute inner product from full rs rq
        let rs_eq_mle_off_cube = inner_product(&rs_eq_mle, &eq_eval_point_off_cube);

        // compute rs eq using succint eval
        let mut eq_batching_scalars = vec![K::ZERO; 1 << K::LOG_DEGREE];
        tensor_expand_in_place(&batching_scalars, &mut eq_batching_scalars);
        let rs_eval = ring_switch_eq_eval(&r, &eq_batching_scalars, &eval_point_off_cube);

        assert_eq!(rs_eq_mle_off_cube, rs_eval);
    }

    #[test]
    fn test_pack_unpack_multiple_of_extension_degree() {
        let mut rng = StdRng::seed_from_u64(0u64);
        
        let size = 1 << (K::LOG_DEGREE + 3);

        let subfield_mle: Vec<F> = (0..size).map(|_| F::random(&mut rng)).collect();
        let packed_mle = pack_mle::<F, K>(&subfield_mle);
        let unpacked_mle = unpack_mle::<F, K>(&packed_mle);
            
        assert_eq!(subfield_mle, unpacked_mle);
        assert_eq!(packed_mle.len(), size / (1 << K::LOG_DEGREE));
    }

    #[test]
    fn test_pack_unpack_non_multiple_of_extension_degree() {
        let mut rng = StdRng::seed_from_u64(0u64);
        
        let small_field_mle: Vec<F> = (0..20).map(|_| F::random(&mut rng)).collect();
        
        let packed_mle = pack_mle::<F, K>(&small_field_mle);
        let unpacked_mle = unpack_mle::<F, K>(&packed_mle);
        
        let expected_length = ((small_field_mle.len() + (1 << K::LOG_DEGREE) - 1) / (1 << K::LOG_DEGREE)) * (1 << K::LOG_DEGREE);
        let mut expected = small_field_mle.clone();
        expected.resize(expected_length, F::ZERO);
        
        assert_eq!(expected, unpacked_mle);
        assert_eq!(packed_mle.len(), 2);
    }

    #[test]
    fn test_pack_unpack_empty() {
        let empty_mle: Vec<F> = vec![];
        let packed_mle = pack_mle::<F, K>(&empty_mle);
        let unpacked_mle = unpack_mle::<F, K>(&packed_mle);
        
        assert_eq!(empty_mle, unpacked_mle);
        assert_eq!(packed_mle.len(), 0);
    }

    #[test]
    fn test_lift_subfield_matrix_elements() {
        let mut rng = StdRng::seed_from_u64(0u64);
        
        let small_field_matrix: Vec<Vec<F>> = 
            (0..4).map(|_| (0..4).map(|_| F::random(&mut rng)).collect()).collect();

        let lifted_matrix = lift_subfield_matrix_elements::<F, K>(&small_field_matrix);
        
        assert_eq!(lifted_matrix.len(), 4);
        assert_eq!(lifted_matrix[0].len(), 4);
        
        for (i, row) in small_field_matrix.iter().enumerate() {
            for (j, &small_field_elm) in row.iter().enumerate() {
                assert_eq!(lifted_matrix[i][j], K::lift(small_field_elm));
            }
        }
    }

    #[test]
    fn test_lift_unlift_roundtrip() {
        let mut rng = StdRng::seed_from_u64(0u64);
        
        let subfield_mle: Vec<F> = (0..(1 << 6)).map(|_| F::random(&mut rng)).collect();
        
        // Test lift -> unlift roundtrip
        let lifted_mle = lift_unpacked_mle_coeffs::<F, K>(&subfield_mle);
        let unlifted_mle = unlift_mle_coeffs::<F, K>(&lifted_mle);
        
        assert_eq!(subfield_mle, unlifted_mle);
        assert_eq!(lifted_mle.len(), subfield_mle.len());
        assert_eq!(unlifted_mle.len(), subfield_mle.len());
    }
}