use crate::{
    field::{extension_field::ExtensionField, field::Field},
    profile,
};

/// Tensor Algebra element for an extension field F over a subfield SF
/// represented as a square matrix of subfield elements in the SF basis of F
#[derive(Debug)]
pub struct TensorAlgebra<SF: Field> {
    pub matrix: Vec<Vec<SF>>, // relative_degree × relative_degree
}

impl<SF: Field> TensorAlgebra<SF> {
    /// Construct from a row representation (vector of large field elems).
    /// `relative_degree` is the extension degree [L:K].
    pub fn from_row_representation<F: ExtensionField<SF>>(
        row: Vec<F>,
        relative_degree: usize,
    ) -> Self {
        profile!("TensorAlgebra::from_row_representation");

        assert_eq!(row.len(), relative_degree, "row length mismatch");

        let matrix: Vec<Vec<SF>> = row
            .into_iter()
            .map(|f| F::basis_decompose(f).collect())
            .collect();

        Self { matrix }
    }

    /// Convert back to row representation: recombine each row into one large field element.
    pub fn row_representation<F: ExtensionField<SF>>(&self) -> Vec<F> {
        profile!("TensorAlgebra::row_representation");
        self.matrix
            .iter()
            .map(|row| F::recombine_bases(row.clone()))
            .collect()
    }

    /// Convert to column representation: transpose then recombine.
    pub fn column_representation<F: ExtensionField<SF>>(&self) -> Vec<F> {
        profile!("TensorAlgebra::column_representation");
        self.transpose().row_representation()
    }

    /// Transpose the underlying matrix.
    fn transpose(&self) -> Self {
        profile!("TensorAlgebra::transpose");

        let n = self.matrix.len();
        let mut m = vec![vec![SF::ZERO; n]; n];
        for i in 0..n {
            for j in 0..n {
                m[j][i] = self.matrix[i][j];
            }
        }
        Self { matrix: m }
    }

    /// Decompose → transpose → recombine across opposite dimension
    pub fn decompose_transpose_recombine<F: ExtensionField<SF>>(&self) -> Vec<F> {
        profile!("TensorAlgebra::decompose_transpose_recombine");
        self.transpose().row_representation()
    }

    /// d x d identity matrix to tensor algebra element
    pub fn identity(d: usize) -> Self {
        profile!("TensorAlgebra::identity");

        let mut matrix = vec![vec![SF::ZERO; d]; d];
        for i in 0..d {
            matrix[i][i] = SF::ONE;
        }
        Self { matrix }
    }

    /// Componentwise addition
    pub fn add(&self, rhs: &Self) -> Self {
        profile!("TensorAlgebra::add");

        let n = self.matrix.len();
        let mut result = vec![vec![SF::ZERO; n]; n];

        for i in 0..n {
            for j in 0..n {
                result[i][j] = self.matrix[i][j] + rhs.matrix[i][j];
            }
        }
        Self { matrix: result }
    }

    /// Componentwise subtraction
    pub fn sub(&self, rhs: &Self) -> Self {
        profile!("TensorAlgebra::sub");

        let n = self.matrix.len();
        let mut result = vec![vec![SF::ZERO; n]; n];

        for i in 0..n {
            for j in 0..n {
                result[i][j] = self.matrix[i][j] - rhs.matrix[i][j];
            }
        }

        Self { matrix: result }
    }

    /// Scale matrix by a scalar
    pub fn scale_scalar(&self, c: SF) -> Self {
        profile!("TensorAlgebra::scale_scalar");

        let n = self.matrix.len();
        let mut result = vec![vec![SF::ZERO; n]; n];

        for i in 0..n {
            for j in 0..n {
                result[i][j] = self.matrix[i][j] * c;
            }
        }
        Self { matrix: result }
    }

    pub fn scale_vertical<F: ExtensionField<SF>>(&self, v: &F) -> Self {
        profile!("TensorAlgebra::scale_vertical");
        matmul_left(&left_mul_matrix::<SF, F>(v), &self.matrix)
    }

    pub fn scale_horizontal<F: ExtensionField<SF>>(&self, h: &F) -> Self {
        profile!("TensorAlgebra::scale_horizontal");
        self.transpose().scale_vertical::<F>(h).transpose()
    }

    pub fn fold_vertical<F: ExtensionField<SF>>(&self, coeffs: &[F]) -> F {
        profile!("TensorAlgebra::fold_vertical");

        let t = self.transpose();
        let mut acc = F::ZERO;
        for (col, &c) in t.matrix.iter().zip(coeffs.iter()) {
            let as_f = F::recombine_bases(col.clone());
            acc = acc + as_f * c;
        }

        acc
    }

    /// contruct tensor algebra element in from extension field elm in vertical sub ring
    pub fn from_vertical<F: ExtensionField<SF>>(x: F, d: usize) -> Self {
        profile!("TensorAlgebra::from_vertical");

        let mut matrix = vec![vec![SF::ZERO; d]; d];
        let first_row: Vec<SF> = F::basis_decompose(x).collect();

        for i in 0..d {
            matrix[i][0] = first_row[i];
        }

        Self { matrix }
    }
}

/// one hot vector of j as ext field coeffs
fn basis_unit_local<SF: Field, F: ExtensionField<SF>>(j: usize) -> F {
    let d = 1 << F::LOG_DEGREE;
    let mut coeffs = vec![SF::ZERO; d];
    coeffs[j] = SF::ONE;
    F::recombine_bases(coeffs)
}

#[allow(non_snake_case)]
fn left_mul_matrix<SF: Field, F: ExtensionField<SF>>(a: &F) -> Vec<Vec<SF>> {
    let d = 1 << F::LOG_DEGREE;
    let mut matrix = vec![vec![SF::ZERO; d]; d];

    for j in 0..d {
        let col: Vec<SF> = F::basis_decompose(*a * basis_unit_local::<SF, F>(j)).collect();
        for i in 0..d {
            matrix[i][j] = col[i];
        }
    }

    matrix
}

fn matmul_left<SF: Field>(l: &Vec<Vec<SF>>, r: &Vec<Vec<SF>>) -> TensorAlgebra<SF> {
    profile!("matmul_left");

    let n = l.len();
    let mut result = vec![vec![SF::ZERO; n]; n];

    for i in 0..n {
        for j in 0..n {
            let mut dot = SF::ZERO;
            for k in 0..n {
                dot = dot + l[i][k] * r[k][j];
            }
            result[i][j] = dot;
        }
    }

    TensorAlgebra { matrix: result }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{fermat::Fp257, trinomial_tower::TrinomialTower16};
    use rand::{SeedableRng, rngs::StdRng};

    type F = Fp257;
    type K = TrinomialTower16<F>;

    // test the homomorphism property between mul in the extension field and matmul in the tensor algebra
    #[test]
    fn test_tensor_algebra_matmul_homomorphism() {
        let mut rng = StdRng::seed_from_u64(123);

        let (a, b) = (K::random(&mut rng), K::random(&mut rng));

        let (ma, mb, mab) = (
            left_mul_matrix::<F, K>(&a),
            left_mul_matrix::<F, K>(&b),
            left_mul_matrix::<F, K>(&(a * b)),
        );

        // dense mul ma*mb
        let mut prod = vec![vec![F::ZERO; 1 << K::LOG_DEGREE]; 1 << K::LOG_DEGREE];
        for i in 0..(1 << K::LOG_DEGREE) {
            for j in 0..(1 << K::LOG_DEGREE) {
                let mut dot = F::ZERO;
                for k in 0..(1 << K::LOG_DEGREE) {
                    dot = dot + ma[i][k] * mb[k][j];
                }
                prod[i][j] = dot;
            }
        }
        assert_eq!(prod, mab);
    }

    #[test]
    fn test_horizontal_scale_equals_transpose_vertical_scale_transpose() {
        let mut rng = StdRng::seed_from_u64(0);

        let tensor_alg_elm = TensorAlgebra::from_row_representation::<K>(
            (0..(1 << K::LOG_DEGREE))
                .map(|_| K::random(&mut rng))
                .collect(),
            1 << K::LOG_DEGREE,
        );

        let h = K::random(&mut rng);
        let h_scale_horizontal = tensor_alg_elm.scale_horizontal::<K>(&h);

        let expected_from_transpose = tensor_alg_elm
            .transpose()
            .scale_vertical::<K>(&h)
            .transpose();

        assert_eq!(h_scale_horizontal.matrix, expected_from_transpose.matrix);
    }

    #[test]
    fn test_vertical_horizontal_commute() {
        let mut rng = StdRng::seed_from_u64(0);

        let tensor_alg_elm = TensorAlgebra::from_row_representation::<K>(
            (0..(1 << K::LOG_DEGREE))
                .map(|_| K::random(&mut rng))
                .collect(),
            1 << K::LOG_DEGREE,
        );

        let (a, b) = (K::random(&mut rng), K::random(&mut rng));

        assert_eq!(
            tensor_alg_elm
                .scale_vertical::<K>(&a)
                .scale_horizontal::<K>(&b)
                .matrix,
            tensor_alg_elm
                .scale_horizontal::<K>(&b)
                .scale_vertical::<K>(&a)
                .matrix
        );
    }

    #[test]
    fn test_from_vertical_encodes_column0() {
        let mut rng = StdRng::seed_from_u64(0);

        let x = K::random(&mut rng);

        // encode x in vertical subring
        let tensor_alg_elm = TensorAlgebra::from_vertical::<K>(x, 1 << K::LOG_DEGREE);

        // ensure first column is x, all others are zero
        let cols = tensor_alg_elm.column_representation::<K>();
        assert_eq!(cols[0], x);
        for i in 1..(1 << K::LOG_DEGREE) {
            assert_eq!(cols[i], K::ZERO);
        }
    }

    #[test]
    fn test_fold_vertical_matches_column_inner_product() {
        let mut rng = StdRng::seed_from_u64(0);

        let tensor_alg_elm = TensorAlgebra::from_row_representation::<K>(
            (0..(1 << K::LOG_DEGREE))
                .map(|_| K::random(&mut rng))
                .collect(),
            1 << K::LOG_DEGREE,
        );

        let coeffs: Vec<K> = (0..(1 << K::LOG_DEGREE))
            .map(|_| K::random(&mut rng))
            .collect();

        let fold = tensor_alg_elm.fold_vertical::<K>(&coeffs);
        let cols = tensor_alg_elm.column_representation::<K>();

        let mut expected = K::ZERO;
        for (col, &c) in cols.iter().zip(coeffs.iter()) {
            expected = expected + *col * c;
        }

        assert_eq!(fold, expected);
    }
}
