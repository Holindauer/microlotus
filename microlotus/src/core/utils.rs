use crate::{field::field::Field, iopp::random_foldable_code::RandomFoldableCode};
use rayon::prelude::*;

pub type Error = Box<dyn std::error::Error>;

/// Macro to conditionally compile call stack instrumentation 
/// depending on if the "profile" feature is enabled.
#[macro_export]
macro_rules! profile {
    ($name:expr) => {
        #[cfg(feature = "profile")]
        let _span = tracing::debug_span!($name).entered();
    };
}

#[inline(always)]
pub fn lerp<F: Field>(lo: F, hi: F, x: F) -> F { 
    lo + x * (hi - lo) 
}

#[inline(always)]
pub fn unit_vector<F: Field>(k: usize, index: usize) -> Vec<F> {
    profile!("unit_vector");

    let mut out = vec![F::ZERO; k];
    out[index] = F::ONE;
    out
}

/// Kronecker/tensor product of two vectors.
#[inline(always)]
pub fn kronecker_product<F: Field>(a: &[F], b: &[F]) -> Vec<F> {
    profile!("kronecker_product");

    let mut out = Vec::with_capacity(a.len() * b.len());
    for &ai in a {
        for &bj in b { out.push(ai * bj); }
    }
    out
}

/// n-ary kronecker product of vectors
#[inline(always)]
pub fn n_ary_kronecker_product<F: Field>(slices: &Vec<Vec<F>>) -> Vec<F> {
    profile!("n_ary_kronecker_product");

    let mut acc: Vec<F> = slices[0].to_vec();
    for s in &slices[1..] {
        acc = kronecker_product(&acc, s);
    }
    acc
}

#[inline(always)]
pub fn d_dimensional_one_hot<F: Field>(k_total: usize, d: usize, index: usize) -> Vec<Vec<F>> {
    profile!("d_dimensional_one_hot");
    
    assert!(k_total.is_power_of_two());
    assert!(d > 0);
    assert!(index < k_total);

    let bits_total = k_total.ilog2() as usize;
    assert!(bits_total % d == 0);

    let bits_per_slice = bits_total / d;
    let radix = 1usize << bits_per_slice;
    let mask = radix - 1;

    // extract the base-radix digits
    let mut out = Vec::with_capacity(d);
    for i in 0..d {
        let digit = (index >> (bits_per_slice * (d - 1 - i))) & mask;
        out.push(unit_vector(radix, digit));
    }
    out
}

/// encodes a list of n indices into a d-dimensional one-hot matrix
///
/// k is the upper bound on indices
/// d is the dimension of each one hot encoding
/// 
/// m := 1 << (k.ilog2() as usize / d)
///
/// Along the first dimension of the returned matrix, at each i in 0..d, matrix[i] contains 
/// an n x m matrix. The slice matrix[:, i, j] refers to the j-th one hot vector component 
/// of the d-dimensional one hot vector for the i-th index. The kronecker product of these 
/// slices will reconstruct the one hot vector for the overall index at the j'th cycle.
pub fn d_dim_one_hot_matrix<F: Field>(indices: &[usize], k: usize, d: usize) -> Vec<Vec<Vec<F>>> {
    profile!("d_dim_one_hot_matrix");

    assert!(k.is_power_of_two() && d > 0);

    let bits_total = k.ilog2() as usize;
    assert!(bits_total % d == 0);

    let bits_per = bits_total / d;
    let radix = 1usize << bits_per;
    let mask = radix - 1;
    let n = indices.len();

    // allocate once
    let mut out: Vec<Vec<Vec<F>>> = (0..d).map(|_| {
        let mut rows = Vec::with_capacity(n);
        rows.resize_with(n, || vec![F::ZERO; radix]);
        rows
    }).collect();

    // Construct d dim one hot by setting a 1 in each slice, row, digit such that the kronecker 
    // product method will reconstruct the one hot vector for the index.
    for (j, &idx) in indices.iter().enumerate() {
        let mut tmp = idx;
        for r in (0..d).rev() {
            let digit = tmp & mask;
            out[r][j][digit] = F::ONE;
            tmp >>= bits_per;
        }
    }

    out
}

#[inline(always)]
pub fn serialize_field_elements<F: Field>(field_elements: &[F]) -> Vec<Vec<u8>> {
    field_elements.iter().map(|x| x.to_bytes()).collect()
}

// flattens an m x n matrix into a vector of length m*n
#[inline(always)]
pub fn flatten_matrix<F: Field>(matrix: &Vec<Vec<F>>) -> Vec<F> {
    profile!("flatten_matrix");

    // 1 allocation
    let size_flat = matrix.iter().map(|row| row.len()).sum(); 
    let mut flat = Vec::with_capacity(size_flat);

    // fill w/ slices
    for row in matrix { flat.extend(row); }
    flat
}

#[inline(always)]
pub fn interpolate2<F: Field>(points: &[(F, F)], x: F) -> F {
    profile!("interpolate2");
    
    let (a0, a1) = points[0];
    let (b0, b1) = points[1];
    debug_assert!(a0 != b0);
    a1 + (x - a0) * (b1 - a1) * (b0 - a0).invert()
}

/// evaluates the eq at a point succinctly
#[inline(always)]
pub fn eq_r_eval<F: Field>(x: &[F], r: &[F]) -> F {
    profile!("eq_r_eval");
    
    debug_assert_eq!(x.len(), r.len());
    let mut acc = F::ONE;
    for (xi, ri) in x.iter().zip(r) {
        // (1 - r) + (2r - 1) * x
        let two_r_minus_one = *ri + *ri - F::ONE;
        acc *= (F::ONE - *ri) + two_r_minus_one * *xi;
    }
    acc
}

#[inline(always)]
pub fn inner_product<F: Field>(a: &[F], b: &[F]) -> F {
    // if cfg!(feature = "parallel") {
    //     inner_product_par(a, b)
    // } else {
    //     inner_product_seq(a, b)
    // }
    inner_product_seq(a, b)
}

// Sequential inner product
#[inline(always)]
fn inner_product_seq<F: Field>(a: &[F], b: &[F]) -> F {
    profile!("inner_product");

    debug_assert_eq!(a.len(), b.len());
    (0..a.len()).fold(F::ZERO, |acc, i| acc + a[i] * b[i])
}

/// Multi threaded inner product
#[inline(always)]
fn inner_product_par<F: Field>(a: &[F], b: &[F]) -> F {
    profile!("inner_product_parallel");
    
   debug_assert_eq!(a.len(), b.len());
    a.par_iter()
        .zip(b.par_iter())
        .map(|(&ai, &bi)| {
            profile!("hot loop");
            ai * bi
        })
        .reduce(|| F::ZERO, |acc, x| acc + x)
}

#[inline(always)]
pub fn tensor_expand_in_place<F: Field>(challenges: &[F], eq: &mut [F]) {
    profile!("tensor_expand_in_place");

    let n = challenges.len();
    debug_assert_eq!(eq.len(), 1 << n);

    // start with all ones
    for x in eq.iter_mut() { *x = F::ONE; }

    for (i, &c_i) in challenges.iter().enumerate() {
        let shift = 1 << i;
        for h in 0..shift {
            let temp = eq[h] * c_i;
            eq[shift | h] = temp;
            eq[h] -= temp;
        }
    }
}

#[inline(always)]
pub fn tensor_expand<F: Field>(challenges: &[F]) -> Vec<F> {
    // if cfg!(feature = "parallel") {
    //     tensor_expand_par(challenges)
    // } else {
    //     tensor_expand_seq(challenges)
    // }

    tensor_expand_seq(challenges)
}


#[inline(always)]
fn tensor_expand_seq<F: Field>(challenges: &[F]) -> Vec<F> {
    profile!("tensor_expand");
    
    let mut eq_r = vec![F::ONE; 1 << challenges.len()];
    for i in 0..challenges.len() {
        let challenge_i = challenges[i];
        let shift = 1 << i; 
        for h in 0..shift {
            let temp = eq_r[h] * challenge_i;
            eq_r[shift | h] = temp;
            eq_r[h] -= temp;
        }
    }
    eq_r
}

/// Multi-threaded tensor expansion
/// Allocates a new vector of size 2^n_challenges 
#[inline(always)]
fn tensor_expand_par<F: Field + Send + Sync>(challenges: &[F]) -> Vec<F> {
    profile!("tensor_expand_par");
    
    let mut eq_r = vec![F::ONE; 1 << challenges.len()];
    
    for i in 0..challenges.len() {
        let chunk_size = 1 << i;
        let (low_half, high_half) = eq_r.split_at_mut(chunk_size);
        
        low_half.par_iter_mut().zip(high_half.par_iter_mut()).for_each(|(low, high)| {
            profile!("hot loop");

            let temp = *low * challenges[i];
            *high = temp;
            *low -= temp;
        });
    }
    
    eq_r
}

#[inline(always)]
pub fn fold_mle_low_to_high<F: Field>(mle: &mut Vec<F>, challenge: F) {
    // if cfg!(feature = "parallel") {
    //     fold_mle_low_to_high_inplace_par(mle, challenge);
    // } else {
    //     fold_mle_low_to_high_seq(mle, challenge)
    // }

    fold_mle_low_to_high_seq(mle, challenge)
}

// Folds a challenge into the low variables of an mle
#[inline(always)]
fn fold_mle_low_to_high_seq<F: Field>(mle: &mut Vec<F>, challenge: F) {
    profile!("fold_mle_low_to_high_seq");
    
    let n_half = mle.len() >> 1;

    *mle = (0..n_half).map(|i| {
        let low_i = mle[i << 1];
        let high_i = mle[(i << 1) | 1];
        low_i + challenge * (high_i - low_i)
    }).collect()
}

/// Multi threaded in place mle folding, low to high
/// Hot loop happens at coefficient granularity. 
/// Low to high requires an n/2 length memory allocation to avoid dirty reads in the hot loop.
#[inline(always)]
fn fold_mle_low_to_high_inplace_par<F: Field>(mle: &mut Vec<F>, challenge: F) {
    profile!("fold_mle_low_to_high_inplace_par");

    let n_half = mle.len() >> 1;

    let folded_coeffs: Vec<F> = (0..n_half).into_par_iter().map(|i| {
        profile!("hot loop");

        let low_i = mle[i << 1];
        let high_i = mle[(i << 1) | 1];
        low_i + challenge * (high_i - low_i)
    }).collect(); // allocation
    
    *mle = folded_coeffs;
}

#[inline(always)]
pub fn fold_mle_high_to_low<F: Field>(mle: &mut Vec<F>, challenge: F) {
    // if cfg!(feature = "parallel") {
    //     fold_mle_high_to_low_par(mle, challenge);
    // } else {
    //     fold_mle_high_to_low_seq(mle, challenge);
    // }

    fold_mle_high_to_low_seq(mle, challenge)
}

// Folds a challenge into the high variables of an mle
#[inline(always)]
fn fold_mle_high_to_low_seq<F: Field>(mle: &mut Vec<F>, challenge: F) {
    profile!("fold_mle_high_to_low");
    
    let n_half = mle.len() >> 1;
    let (low_half, high_half) = mle.split_at_mut(n_half);

    for i in 0..n_half {
        low_half[i] = low_half[i] + challenge * (high_half[i] - low_half[i]);
    }
    
    // deallocate the upper half
    mle.truncate(n_half);
}

/// Multi threaded in place mle folding, high to low
/// Hot loop happens at coefficient granularity.
/// High to low does not require additions memory allocations and can write directly 
/// into the lower half of the vector, then deallocate the upper half when done.
#[inline(always)]
fn fold_mle_high_to_low_par<F: Field>(mle: &mut Vec<F>, challenge: F) {
    profile!("fold_mle_high_to_low_par");
    
    let n_half = mle.len() >> 1;
    let (low_half, high_half) = mle.split_at_mut(n_half);
    
    // write directly into the lower half
    low_half.par_iter_mut().enumerate().for_each(|(i, low_val)| {
        profile!("hot loop");
        *low_val = *low_val + challenge * (high_half[i] - *low_val);
    });
    
    // deallocate the upper half
    mle.truncate(n_half);
}

#[inline(always)]
pub fn fold_codeword_high_to_low<F: Field>(
    values: &mut Vec<F>,
    challenge: F,
    encoding_scheme: &RandomFoldableCode<F>,
    round: usize,
    preimage_log_n: usize, // log n of thepre image of the unfolded codeword
) {
    // if cfg!(feature = "parallel") {
    //     fold_codeword_high_to_low_par(values, challenge, encoding_scheme, round, preimage_log_n);
    // } else {
    //     fold_codeword_high_to_low_seq(values, challenge, encoding_scheme, round, preimage_log_n);
    // }

    fold_codeword_high_to_low_seq(values, challenge, encoding_scheme, round, preimage_log_n)
}

#[inline(always)]
fn fold_codeword_high_to_low_seq<F: Field>(
    values: &mut Vec<F>,
    challenge: F,
    encoding_scheme: &RandomFoldableCode<F>,
    round: usize,
    preimage_log_n: usize,
) {
    profile!("FRI::fold_codeword_high_to_low_seq");

    let stage_idx = encoding_scheme.log_rate + (preimage_log_n - 1 - round);
    let level = encoding_scheme.get_full_level(stage_idx);
    let half = values.len() / 2;

    let (low_half, high_half) = values.split_at_mut(half);

    for i in 0..half {
        let low_i = low_half[i];
        let high_i = high_half[i];
        low_half[i] = interpolate2(
            &[(level[i], low_i), (-level[i], high_i)],
            challenge,
        );
    }
    
    // Deallocate the upper half
    values.truncate(half);
}

/// Multi-threaded version of fold_codeword_high_to_low_seq
#[inline(always)]
fn fold_codeword_high_to_low_par<F: Field>(
    values: &mut Vec<F>,
    challenge: F,
    encoding_scheme: &RandomFoldableCode<F>,
    round: usize,
    preimage_log_n: usize, // log n of the pre image of the unfolded codeword
) {
    profile!("FRI::fold_codeword_high_to_low_par");

    let stage_idx = encoding_scheme.log_rate + (preimage_log_n - 1 - round);
    let level = encoding_scheme.get_full_level(stage_idx);
    let half = values.len() / 2;
    
    // Split the vector into two mutable halves
    let (low_half, high_half) = values.split_at_mut(half);
    
    // Write directly into the lower half using parallel iteration
    low_half.par_iter_mut().enumerate().for_each(|(i, low_val)| {
        profile!("hot loop");
        
        let high_i = high_half[i];
        *low_val = interpolate2(
            &[(level[i], *low_val), (-level[i], high_i)],
            challenge,
        );
    });
    
    // Deallocate the upper half
    values.truncate(half);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{field::baby_bear::BabyBearField, core::test_utils::random_mle, compiler::circuit::example_circuit_log_k_valid};
    use rand::{rngs::StdRng, SeedableRng};

    #[test]
    fn test_inner_product_parallel_consistent() {
        let mut rng = StdRng::seed_from_u64(0);

        let a = random_mle::<BabyBearField>(&mut rng, 8);
        let b = random_mle::<BabyBearField>(&mut rng, 8);
        
        let sequential_result = inner_product(&a, &b);
        let parallel_result = inner_product_par(&a, &b);
        
        assert_eq!(sequential_result, parallel_result);
    }

    #[test]
    fn test_fold_mle_low_to_high_inplace_par_consistent() {
        let mut rng = StdRng::seed_from_u64(0);
        
        let mle = random_mle::<BabyBearField>(&mut rng, 8);
        let challenge = BabyBearField::random(&mut rng);
        
        let mut original_mle = mle.clone();
        fold_mle_low_to_high_seq(&mut original_mle, challenge);
        
        let mut parallel_mle = mle.clone();
        fold_mle_low_to_high_inplace_par(&mut parallel_mle, challenge);
        
        assert_eq!(original_mle, parallel_mle);
    }

    #[test]
    fn test_fold_mle_high_to_low_par_consistent() {
        let mut rng = StdRng::seed_from_u64(0);
        
        let mle = random_mle::<BabyBearField>(&mut rng, 8);
        let challenge = BabyBearField::random(&mut rng);
        
        let mut original_mle = mle.clone();
        fold_mle_high_to_low(&mut original_mle, challenge);

        let mut parallel_mle = mle.clone();
        fold_mle_high_to_low_par(&mut parallel_mle, challenge);

        assert_eq!(original_mle, parallel_mle);
    }

    #[test]
    fn test_tensor_expand_par_consistent() {
        let mut rng = StdRng::seed_from_u64(0);
        let challenges: Vec<BabyBearField> = (0..8).map(|_| BabyBearField::random(&mut rng)).collect();
        
        let original_result = tensor_expand_seq(&challenges);
        let parallel_result = tensor_expand_par(&challenges);
        
        assert_eq!(original_result, parallel_result);
    }

    #[test]
    fn test_d_dimensional_one_hot_encoding() {
        let (d, k, z) = (3, 8, 5);
        let d_dimensional_one_hot = d_dimensional_one_hot::<BabyBearField>(k, d, z);
        let one_d_one_hot = n_ary_kronecker_product(&d_dimensional_one_hot);
        assert_eq!(one_d_one_hot, unit_vector(k, z));
    }

    #[test]
    fn test_d_dimensional_one_hot_encoding_2() {
        let (d, k, z) = (4, 16, 5);
        let d_dimensional_one_hot = d_dimensional_one_hot::<BabyBearField>(k, d, z);
        let one_d_one_hot = n_ary_kronecker_product(&d_dimensional_one_hot);
        assert_eq!(one_d_one_hot, unit_vector(k, z));
    }

    #[test]
    fn test_one_hot_matrix_row_reconstruction_via_kronecker() {
        type F = BabyBearField;
        let c = example_circuit_log_k_valid::<F, F>(4); // baby bear can be treated as a trivial extension field for certain test purposes

        let (m, n) = (c.A.len(), c.A[0].len());
        let d = 4;

        let indices: Vec<usize> = (0..m).map(|j|
            c.A[j].iter().position(|&x| x == F::ONE).unwrap()).collect();

        let slices = d_dim_one_hot_matrix::<F>(&indices, n, d);

        for j in 0..m {
            // retrieve each of the d one hot vectors uses to construct the one hot index
            let parts: Vec<Vec<F>> = (0..d).map(|i| slices[i][j].clone()).collect();

            // reconstruct the one hot vector w/ kronecker product
            let full = n_ary_kronecker_product::<F>(&parts);
            assert_eq!(full.len(), n);

            // ensure there is exactly one 1 at the correct index
            let ones: Vec<_> = full.iter().enumerate().filter(|(_, v)| **v == F::ONE).collect();
            assert_eq!(ones.len(), 1);
            assert_eq!(ones[0].0, indices[j]);
        }
    }
}