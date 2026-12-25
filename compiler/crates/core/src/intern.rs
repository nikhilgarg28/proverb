//! The hash used for the compiler's maps and sets.

use std::hash::BuildHasherDefault;

pub use proverb_store::fx::{FxHasher, FxMap};
pub type FxSet<K> = std::collections::HashSet<K, BuildHasherDefault<FxHasher>>;

/// Dense pending job numbers for live priority requests.
pub type JobPositions = proverb_work::Positions<BuildHasherDefault<FxHasher>>;
