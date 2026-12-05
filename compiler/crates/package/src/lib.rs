//! Repository objects and release candidates for the package resolver.

mod git;
mod refs;
mod releases;
mod requirement;
mod tree;

pub use git::{Repository, TreeEntry, TreeMode};
pub use refs::{Commit, References, ReleaseCandidate};
pub use releases::{Candidate, Demand, SelectionError, solve_releases, solve_releases_excluding};
pub use requirement::{GitHubLocation, GitRequirement, Snapshot};
pub use tree::{SourceTree, sha256, sha256_reader};
