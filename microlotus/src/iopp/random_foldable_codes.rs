#[path = "random_foldable_codes_prebuilt.rs"]
pub mod prebuilt;
#[path = "random_foldable_codes_streaming.rs"]
pub mod streaming;

#[cfg(not(feature = "rfc_table_stream"))]
pub use prebuilt::{RandomFoldableCode, interpolate2_with_weight};
#[cfg(feature = "rfc_table_stream")]
pub use streaming::{RandomFoldableCode, interpolate2_with_weight};
