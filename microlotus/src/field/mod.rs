pub mod baby_bear;
pub mod extension_field;
pub mod falcon;
pub mod fermat;
pub mod field;
pub mod goldilocks;
pub mod test_macros;
pub mod tower;
pub mod univariate;

// backward-compatible module paths
pub use tower::odd_prime as odd_prime_tower;
pub use tower::trinomial as trinomial_tower;
pub use univariate::goldilocks_cubic;
pub use univariate::univariate_extension;

pub use baby_bear::BabyBearField;
pub use extension_field::ExtensionField;
pub use falcon::{Fp12289, Fp12289Mont};
pub use fermat::{Fp257, Fp65537};
pub use field::Field;
pub use goldilocks::GoldilocksField;
pub use tower::{
    FalconOddPrimeTower4, FalconOddPrimeTower8, FalconOddPrimeTower16, OddPrimeTower4,
    OddPrimeTower8, OddPrimeTower16, TrinomialTower8, TrinomialTower16,
};
pub use univariate::{GoldilocksCubic, UnivariateExtension};
