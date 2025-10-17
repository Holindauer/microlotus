use crate::{
    field::{extension_field::ExtensionField, field::Field},
    core::utils::{tensor_expand},
    profile,
};

pub fn ring_switch_eq_indicator<K, L>(z_values: &[L], batching_scalars: &[L]) -> Vec<L>
where
    K: Field,
    L: Field + ExtensionField<K>,
{
    profile!("ring_switch_eq_indicator");
    
    let z_values_tensor = tensor_expand(z_values);
    let batching_scalars_tensor = tensor_expand(batching_scalars);

    let hypercube_vertices = 1 << z_values.len();
    let mut rs_eq_mle = vec![L::ZERO; hypercube_vertices];

    for hypercube_vertex in 0..hypercube_vertices {
        let basis_decomposition = L::basis_decompose(z_values_tensor[hypercube_vertex]);
        for (index, small_field_elm) in basis_decomposition.enumerate() {
            rs_eq_mle[hypercube_vertex] +=
                batching_scalars_tensor[index] * L::lift(small_field_elm);
        }
    }

    rs_eq_mle
}

/// decomposes a packed multilinear extension into the concatenation of its subfield basis decompositions
pub fn large_to_small_field_mle<K, L>(packed_mle: &[L]) -> Vec<K>
where
    K: Field,
    L: Field + ExtensionField<K>,
{
    profile!("large_to_small_field_mle");
    packed_mle
        .iter()
        .flat_map(|&elm| L::basis_decompose(elm))
        .collect()
}

/// lifts each coefficient of a small field multilinear extension to the large field
#[allow(dead_code)]
pub fn lift_small_to_large_field<K, L>(small_field_mle: &[K]) -> Vec<L>
where
    K: Field,
    L: Field + ExtensionField<K>,
{
    profile!("lift_small_to_large_field");
    small_field_mle.iter().map(|&elm| L::lift(elm)).collect()
}
