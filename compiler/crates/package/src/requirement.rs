use semver::{Version, VersionReq};

#[derive(Debug, PartialEq, Eq)]
pub enum Snapshot<'a> {
    DefaultBranch,
    Branch(&'a str),
    Tag(&'a str),
    Revision(&'a str),
}

#[derive(Debug, PartialEq, Eq)]
pub enum GitRequirement<'a> {
    ReleaseRange(VersionReq),
    Snapshot {
        selector: Snapshot<'a>,
        version: Option<Version>,
    },
}

impl<'a> GitRequirement<'a> {
    /// A version alone is a range. A version alongside a selector is a full
    /// version assertion about that snapshot.
    pub fn parse(
        version: Option<&str>,
        branch: Option<&'a str>,
        tag: Option<&'a str>,
        rev: Option<&'a str>,
    ) -> Result<Self, String> {
        let mut selectors = [
            branch.map(Snapshot::Branch),
            tag.map(Snapshot::Tag),
            rev.map(Snapshot::Revision),
        ]
        .into_iter()
        .flatten();
        let selector = selectors.next();
        if selectors.next().is_some() {
            return Err("select at most one Git branch, tag or revision".into());
        }
        match (selector, version) {
            (None, Some(version)) => VersionReq::parse(version)
                .map(Self::ReleaseRange)
                .map_err(|error| format!("invalid version requirement: {error}")),
            (selector, version) => {
                let selector = selector.unwrap_or(Snapshot::DefaultBranch);
                match &selector {
                    Snapshot::Branch(name) | Snapshot::Tag(name) if name.is_empty() => {
                        return Err("a Git tag or branch cannot be empty".into());
                    }
                    Snapshot::Revision(value)
                        if !(4..=64).contains(&value.len())
                            || !value.bytes().all(|c| c.is_ascii_hexdigit()) =>
                    {
                        return Err(
                            "a Git revision needs a hexadecimal commit ID or abbreviation".into(),
                        );
                    }
                    _ => {}
                }
                let version = version.map(Version::parse).transpose().map_err(|error| {
                    format!("a Git snapshot version assertion needs one full version: {error}")
                })?;
                Ok(Self::Snapshot { selector, version })
            }
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct GitHubLocation<'a> {
    pub repository: String,
    pub subdirectory: &'a str,
}

impl<'a> GitHubLocation<'a> {
    /// GitHub's repository boundary is exactly owner/repository. An explicit
    /// locator may constrain the derived location but cannot replace it.
    /// Independent domains have a separate authorization protocol.
    pub fn from_identity(
        identity: &'a str,
        repository: Option<&str>,
        subdirectory: Option<&str>,
    ) -> Result<Option<Self>, String> {
        let Some(identity) = identity.strip_prefix("github.com/") else {
            return Ok(None);
        };
        let mut components = identity.splitn(3, '/');
        let owner = components
            .next()
            .expect("split includes the first component");
        let repo = components
            .next()
            .ok_or("a GitHub identity needs owner/repository")?;
        let package = components.next().unwrap_or("");
        let valid = |part: &str| {
            !matches!(part, "" | "." | "..")
                && !part.contains(['\\', ':', '?', '#', '%', '@'])
                && !part
                    .bytes()
                    .any(|b| b.is_ascii_control() || b.is_ascii_whitespace())
        };
        if !valid(owner)
            || !valid(repo)
            || (package.is_empty() && identity.ends_with('/'))
            || (!package.is_empty() && !package.split('/').all(valid))
            || !owner
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'-')
            || !repo
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
        {
            return Err("invalid GitHub package identity".into());
        }
        let root = format!("https://github.com/{owner}/{repo}");
        let canonical = format!("{root}.git");
        if repository.is_some_and(|url| url != root && url != canonical) {
            return Err("Git repository does not match the GitHub package authority".into());
        }
        if subdirectory.is_some_and(|dir| dir != package) {
            return Err("Git subdirectory does not match the GitHub package identity".into());
        }
        Ok(Some(Self {
            repository: canonical,
            subdirectory: package,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn github_repository_boundaries_and_explicit_constraints() {
        let root = GitHubLocation::from_identity("github.com/acme/toolkit", None, None)
            .unwrap()
            .unwrap();
        let nested = GitHubLocation::from_identity(
            "github.com/acme/toolkit/sublib/codec",
            Some("https://github.com/acme/toolkit"),
            Some("sublib/codec"),
        )
        .unwrap()
        .unwrap();
        assert_eq!(root.repository, nested.repository);
        assert_eq!(nested.subdirectory, "sublib/codec");
        assert!(
            GitHubLocation::from_identity("github.com/acme/toolkit/../other", None, None).is_err()
        );
        assert!(
            GitHubLocation::from_identity(
                "github.com/acme/toolkit/codec",
                Some("https://github.com/other/toolkit.git"),
                None,
            )
            .is_err()
        );
        assert!(
            GitHubLocation::from_identity("github.com/acme/toolkit/codec", None, Some("other"))
                .is_err()
        );
        assert_eq!(
            GitHubLocation::from_identity("acme.dev/codec", None, None).unwrap(),
            None
        );
    }

    #[test]
    fn git_selectors_do_not_turn_ranges_into_assertions() {
        assert!(matches!(
            GitRequirement::parse(Some("^1"), None, None, None),
            Ok(GitRequirement::ReleaseRange(_))
        ));
        assert!(matches!(
            GitRequirement::parse(Some("1.2.3"), None, Some("codec/v1.2.3"), None),
            Ok(GitRequirement::Snapshot {
                selector: Snapshot::Tag("codec/v1.2.3"),
                version: Some(_)
            })
        ));
        assert_eq!(
            GitRequirement::parse(None, None, None, None),
            Ok(GitRequirement::Snapshot {
                selector: Snapshot::DefaultBranch,
                version: None
            })
        );
        assert!(GitRequirement::parse(Some("^1"), Some("main"), None, None).is_err());
        assert!(GitRequirement::parse(None, Some("main"), Some("v1.0.0"), None).is_err());
        assert!(GitRequirement::parse(None, None, None, Some("HEAD~1")).is_err());
    }
}
