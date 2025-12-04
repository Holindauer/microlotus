

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field},
        core::{test_utils::random_mle, utils::{tensor_expand, inner_product}},
    };
    use rand::{SeedableRng, rngs::StdRng};

    const NUM_POLYNOMIALS: usize = 3;
    const LOG_N: usize = 8;
    const N: usize = 1 << LOG_N;

    type F = FermatPrimeField;
    type K = FermatTower<F>;

    #[test]
    fn test_hyperplonk_multi_open() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let polynomials: Vec<Vec<K>> = 
            (0..NUM_POLYNOMIALS).map(|_| random_mle::<K>(&mut rng, LOG_N) ).collect();

        let eval_points: Vec<Vec<K>> = 
            (0..NUM_POLYNOMIALS).map(|_| 
                (0..LOG_N).map(|_| K::random(&mut rng)).collect()
            ).collect();

        let eq_eval_points: Vec<Vec<K>> = 
            eval_points.iter().map(|eval_point| tensor_expand(eval_point)).collect();

        let eval_claims: Vec<K> = 
            eq_eval_points.iter().enumerate().map(|(i, eq_eval_point)| 
                inner_product(eq_eval_point, &polynomials[i])).collect();

        for poly_idx in 0..NUM_POLYNOMIALS {
            let mut sum = K::ZERO;
            for b in 0..N {
                sum += polynomials[poly_idx][b] * eq_eval_points[poly_idx][b];

            }
            
            assert_eq!(sum - eval_claims[poly_idx], K::ZERO);
        }
    }
}