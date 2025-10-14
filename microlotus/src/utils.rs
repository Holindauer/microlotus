use crate::{field::field::Field, random_foldable_code::RandomFoldableCode};
use rand::Rng;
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
pub fn random_mle<F: Field>(r: &mut impl Rng, n_vars: usize) -> Vec<F> {
    (0..(1 << n_vars)).map(|_| F::random(r)).collect()
}

pub fn serialize_field_elements<F: Field>(field_elements: &[F]) -> Vec<Vec<u8>> {
    field_elements.iter().map(|x| x.to_bytes()).collect()
}

// flattens an m x n matrix into a vector of length m*n
pub fn flatten_matrix<F: Field>(matrix: &Vec<Vec<F>>) -> Vec<F> {
    profile!("flatten_matrix");
    matrix.iter().flatten().cloned().collect()
}

#[inline(always)]
pub fn interpolate2<F: Field>(points: &[(F, F)], x: F) -> F {
    profile!("interpolate2");
    
    let (a0, a1) = points[0];
    let (b0, b1) = points[1];
    assert!(a0 != b0);
    a1 + (x - a0) * (b1 - a1) * (b0 - a0).invert()
}

/// evaluates the eq at a point succinctly
#[inline(always)]
pub fn eq_r_eval<F: Field>(x: &[F], r: &[F]) -> F {
    debug_assert_eq!(x.len(), r.len());
    let mut acc = F::ONE;
    for (xi, ri) in x.iter().zip(r) {
        // (1 - r) + (2r - 1) * x
        let two_r_minus_one = *ri + *ri - F::ONE;
        acc *= (F::ONE - *ri) + two_r_minus_one * *xi;
    }
    acc
}

pub fn inner_product<F: Field>(a: &[F], b: &[F]) -> F {
    if cfg!(feature = "parallel") {
        inner_product_par(a, b)
    } else {
        inner_product_seq(a, b)
    }
}

// Sequential inner product
#[inline(always)]
fn inner_product_seq<F: Field>(a: &[F], b: &[F]) -> F {
    profile!("inner_product");

    assert_eq!(a.len(), b.len());
    (0..a.len()).fold(F::ZERO, |acc, i| acc + a[i] * b[i])
}

/// Multi threaded inner product
#[inline(always)]
fn inner_product_par<F: Field>(a: &[F], b: &[F]) -> F {
    profile!("inner_product_parallel");
    
    assert_eq!(a.len(), b.len());
    a.par_iter()
        .zip(b.par_iter())
        .map(|(&ai, &bi)| {
            profile!("hot loop");
            ai * bi
        })
        .reduce(|| F::ZERO, |acc, x| acc + x)
}


pub fn tensor_expand<F: Field>(challenges: &[F]) -> Vec<F> {
    if cfg!(feature = "parallel") {
        tensor_expand_par(challenges)
    } else {
        tensor_expand_seq(challenges)
    }
}


#[inline(always)]
fn tensor_expand_seq<F: Field>(challenges: &[F]) -> Vec<F> {
    profile!("tensor_expand");
    
    let mut eq_r = vec![F::ONE; 1 << challenges.len()];
    for i in 0..challenges.len() {
        for h in 0..(1 << i) {
            let temp = eq_r[h] * challenges[i];
            eq_r[1 << i | h] = temp;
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



pub fn fold_mle_low_to_high<F: Field>(mle: &mut Vec<F>, challenge: F) {
    if cfg!(feature = "parallel") {
        fold_mle_low_to_high_inplace_par(mle, challenge);
    } else {
        fold_mle_low_to_high_seq(mle, challenge)
    }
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

pub fn fold_mle_high_to_low<F: Field>(mle: &mut Vec<F>, challenge: F) {
    if cfg!(feature = "parallel") {
        fold_mle_high_to_low_par(mle, challenge);
    } else {
        fold_mle_high_to_low_seq(mle, challenge);
    }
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


pub fn fold_codeword_high_to_low<F: Field>(
    values: &mut Vec<F>,
    challenge: F,
    encoding_scheme: &RandomFoldableCode<F>,
    round: usize,
) {
    if cfg!(feature = "parallel") {
        fold_codeword_high_to_low_par(values, challenge, encoding_scheme, round);
    } else {
        fold_codeword_high_to_low_seq(values, challenge, encoding_scheme, round);
    }
}

fn fold_codeword_high_to_low_seq<F: Field>(
    values: &mut Vec<F>,
    challenge: F,
    encoding_scheme: &RandomFoldableCode<F>,
    round: usize,
) {
    profile!("FRI::fold_codeword_high_to_low_seq");

    let stage_idx = encoding_scheme.log_rate + (encoding_scheme.max_log_h - 1 - round);
    let level = encoding_scheme.get_level(stage_idx);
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
fn fold_codeword_high_to_low_par<F: Field>(
    values: &mut Vec<F>,
    challenge: F,
    encoding_scheme: &RandomFoldableCode<F>,
    round: usize,
) {
    profile!("FRI::fold_codeword_high_to_low_par");

    let stage_idx = encoding_scheme.log_rate + (encoding_scheme.max_log_h - 1 - round);
    let level = encoding_scheme.get_level(stage_idx);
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

pub fn quadratic_formula<F: Field>(a: F, b: F, c: F) -> (F, F) {
    let two = F::ONE + F::ONE;
    let four = two + two;
    let discriminant = b * b - four * a * c;
    let sqrt_discriminant = discriminant.sqrt().unwrap();
    (
        (-b + sqrt_discriminant) * (two * a).invert(),  
        (-b - sqrt_discriminant) * (two * a).invert()
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::baby_bear::BabyBearField;
    use rand::rngs::StdRng;
    use rand::SeedableRng;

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
    fn test_quadratic_formula() {
        let mut rng = StdRng::seed_from_u64(0);

        // (x - m)(x - n) = x^2 - (m + n)x + mn
        let m = BabyBearField::random(&mut rng);
        let n = BabyBearField::random(&mut rng);
        let a = BabyBearField::ONE;
        let b = -(m + n);
        let c = m * n;

        let (root_1, root_2) = quadratic_formula(a, b, c);

        assert_eq!(root_1, m);
        assert_eq!(root_2, n);  
    }
}