use crate::{field::{extension_field::ExtensionField, field::Field}, profile};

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
                m[j][i] = self.matrix[i][j].clone();
            }
        }
        Self { matrix: m }
    }

    /// Decompose → transpose → recombine across opposite dimension
    pub fn decompose_transpose_recombine<F: ExtensionField<SF>>(&self) -> Vec<F> {
        profile!("TensorAlgebra::decompose_transpose_recombine");
        self.transpose().row_representation()
    }
}