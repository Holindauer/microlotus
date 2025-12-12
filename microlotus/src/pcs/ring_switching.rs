#[allow(unused_imports)]
#[cfg(feature = "parallel")]
use rayon::prelude::*;

use crate::{
    field::{extension_field::ExtensionField, field::Field},
    core::utils::{tensor_expand, tensor_expand_in_place},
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

pub fn ring_switch_eq_eval_tensors<F, K>(z_tensor: &[K], batching_scalars_tensor: &[K], eq_eval_tensor: &[K]) -> K
where
    F: Field,
    K: Field + ExtensionField<F>,
{
    profile!("ring_switch_eq_eval_tensors");

    debug_assert_eq!(z_tensor.len(), eq_eval_tensor.len());

    let mut acc = K::ZERO;

    for (&z_val, &eq_eval_w) in z_tensor.iter().zip(eq_eval_tensor.iter()) {
        let mut rs_eq_mle_vertex = K::ZERO;
        for (lambda_u, small_field_elm) in batching_scalars_tensor.iter().zip(K::basis_decompose(z_val)) {
            rs_eq_mle_vertex += *lambda_u * K::lift(small_field_elm);
        }

        acc += rs_eq_mle_vertex * eq_eval_w;
    }

    acc
}

/// evaluates the ring switched eq ind at a point 
pub fn ring_switch_eq_eval<F, K>(z: &[K],batching_scalars: &[K],eval_point: &[K]) -> K
where
    F: Field,
    K: Field + ExtensionField<F>,
{
    let mut z_tensor = vec![K::ONE; 1 << z.len()];
    let mut bs_tensor = vec![K::ONE; 1 << batching_scalars.len()];
    let mut eval_tensor = vec![K::ONE; 1 << eval_point.len()];

    tensor_expand_in_place(z, &mut z_tensor);
    tensor_expand_in_place(batching_scalars, &mut bs_tensor);
    tensor_expand_in_place(eval_point, &mut eval_tensor);

    ring_switch_eq_eval_tensors::<F, K>(&z_tensor, &bs_tensor, &eval_tensor)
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
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower}, core::utils::inner_product, 
    };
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
        let rs_eval = ring_switch_eq_eval(&r, &batching_scalars, &eval_point_off_cube);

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