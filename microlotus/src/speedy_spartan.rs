


#[cfg(test)]
mod tests {
    use std::iter::repeat_with;

    use rand::{rngs::StdRng, SeedableRng};
    use crate::field::{fermat::FermatPrimeField, fermat_tower::FermatTower, field::Field};

    use super::*;

    type F = FermatPrimeField;
    type K = FermatTower<F>;

    fn unit_vector(i: usize, length: usize) -> Vec<K> {
        let mut vec = vec![K::ZERO; length];
        vec[i] = K::ONE;
        vec
    }

    #[test]
    fn test_speedy_spartan() {
        let rng = StdRng::seed_from_u64(0);

    

        let m = 16;
        let n = 16;

        
        // constaint matrices
        let i = 0;
        let A: Vec<Vec<K>> = repeat_with(|| unit_vector(i, n)).take(m).collect();
        let B: Vec<Vec<K>> = repeat_with(|| unit_vector(i, n)).take(m).collect();
        let C: Vec<Vec<K>> = repeat_with(|| unit_vector(i, n)).take(m).collect();



    }
}