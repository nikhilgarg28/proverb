//! Repository objects and release candidates for the package resolver.

mod git;
mod refs;
mod releases;
mod requirement;

pub use git::{Repository, TreeEntry, TreeMode};
pub use refs::{Commit, References, ReleaseCandidate};
pub use releases::{Candidate, Demand, SelectionError, solve_releases};
pub use requirement::{GitHubLocation, GitRequirement, Snapshot};
