pub mod odd_prime;
pub mod trinomial;

pub use odd_prime::{
    FalconOddPrimeTower4, FalconOddPrimeTower8, FalconOddPrimeTower16, OddPrimeTower4,
    OddPrimeTower8, OddPrimeTower16,
};
pub use trinomial::{TrinomialTower8, TrinomialTower16};
