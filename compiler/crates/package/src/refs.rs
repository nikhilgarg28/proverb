use semver::{Version, VersionReq};
use std::collections::BTreeMap;
use std::fmt;
use std::io::{self, ErrorKind};
use std::str::FromStr;

/// A full Git object ID. Consumers verify its object type when opening it.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Commit(String);

impl Commit {
    pub fn as_str(&self) -> &str {
        &self.0
    }

    pub(crate) fn object_format(&self) -> &'static str {
        if self.0.len() == 40 { "sha1" } else { "sha256" }
    }
}

impl FromStr for Commit {
    type Err = io::Error;

    fn from_str(s: &str) -> io::Result<Self> {
        if !matches!(s.len(), 40 | 64) || !s.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(io::Error::new(
                ErrorKind::InvalidData,
                "expected a full Git object ID",
            ));
        }
        Ok(Self(s.to_ascii_lowercase()))
    }
}

impl fmt::Display for Commit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

#[derive(Debug, Default)]
pub struct References {
    head: Option<Commit>,
    branches: BTreeMap<String, Commit>,
    tags: BTreeMap<String, Commit>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct ReleaseCandidate {
    pub version: Version,
    pub tag: String,
    pub commit: Commit,
}

impl References {
    pub(crate) fn parse(output: &str) -> io::Result<Self> {
        let mut refs = Self::default();
        let mut peeled = BTreeMap::new();
        for line in output.lines() {
            let (object, name) = line.split_once('\t').ok_or_else(|| {
                io::Error::new(ErrorKind::InvalidData, "invalid git ls-remote record")
            })?;
            let id: Commit = object.parse()?;
            let previous = if name == "HEAD" {
                refs.head.replace(id)
            } else if let Some(branch) = name.strip_prefix("refs/heads/") {
                refs.branches.insert(branch.into(), id)
            } else if let Some(tag) = name.strip_prefix("refs/tags/") {
                if let Some(tag) = tag.strip_suffix("^{}") {
                    peeled.insert(tag.to_owned(), id)
                } else {
                    refs.tags.insert(tag.into(), id)
                }
            } else {
                continue;
            };
            if previous.is_some() {
                return Err(io::Error::new(
                    ErrorKind::InvalidData,
                    "duplicate Git reference",
                ));
            }
        }
        for (tag, commit) in peeled {
            let target = refs.tags.get_mut(&tag).ok_or_else(|| {
                io::Error::new(ErrorKind::InvalidData, "peeled object without a tag")
            })?;
            *target = commit;
        }
        Ok(refs)
    }

    pub(crate) fn any_commit(&self) -> Option<&Commit> {
        self.head()
            .or_else(|| self.branches.values().next())
            .or_else(|| self.tags.values().next())
    }

    pub fn head(&self) -> Option<&Commit> {
        self.head.as_ref()
    }

    pub fn branch(&self, name: &str) -> Option<&Commit> {
        self.branches.get(name)
    }

    pub fn tag(&self, name: &str) -> Option<&Commit> {
        self.tags.get(name)
    }

    /// Match tags owned by the package namespace, newest precedence first.
    /// Keep ties for the resolver to validate against the selected manifests.
    pub fn releases(&self, subdirectory: &str, requirement: &VersionReq) -> Vec<ReleaseCandidate> {
        let prefix = if subdirectory.is_empty() {
            "v".to_owned()
        } else {
            format!("{subdirectory}/v")
        };
        let mut candidates: Vec<_> = self
            .tags
            .iter()
            .filter_map(|(tag, commit)| {
                let version = Version::parse(tag.strip_prefix(&prefix)?).ok()?;
                requirement.matches(&version).then(|| ReleaseCandidate {
                    version,
                    tag: tag.clone(),
                    commit: commit.clone(),
                })
            })
            .collect();
        candidates.sort_by(|a, b| {
            b.version
                .cmp_precedence(&a.version)
                .then_with(|| a.tag.cmp(&b.tag))
        });
        candidates
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn release_namespaces_and_prerelease_selection() {
        let one = "1111111111111111111111111111111111111111";
        let two = "2222222222222222222222222222222222222222";
        let three = "3333333333333333333333333333333333333333";
        let refs = References::parse(&format!(
            "{one}\tHEAD\n{one}\trefs/heads/main\n\
             {one}\trefs/tags/v9.0.0\n{one}\trefs/tags/codec/v1.0.0\n\
             {two}\trefs/tags/codec/v1.1.0-beta.1\n{two}\trefs/tags/codec/v1.0.5\n\
             {three}\trefs/tags/codec/v1.0.5^{{}}\n{two}\trefs/tags/other/codec/v1.0.6\n\
             {two}\trefs/tags/codec/v1.0.5+rebuild\n{three}\trefs/tags/codec/module/v1.0.9\n"
        ))
        .unwrap();
        assert_eq!(refs.head(), refs.branch("main"));
        let releases = refs.releases("codec", &VersionReq::parse("^1.0").unwrap());
        assert_eq!(
            releases.iter().map(|r| r.tag.as_str()).collect::<Vec<_>>(),
            ["codec/v1.0.5", "codec/v1.0.5+rebuild", "codec/v1.0.0"]
        );
        assert_eq!(releases[0].commit.as_str(), three);
        let pre = refs.releases("codec", &VersionReq::parse("=1.1.0-beta.1").unwrap());
        assert_eq!(pre[0].commit.as_str(), two);
        assert_eq!(refs.releases("", &VersionReq::STAR)[0].tag, "v9.0.0");
        assert!(refs.releases("missing", &VersionReq::STAR).is_empty());
    }

    #[test]
    fn malformed_or_conflicting_refs_fail() {
        assert!("1234".parse::<Commit>().is_err());
        let id = "1111111111111111111111111111111111111111";
        assert!(References::parse(&format!("{id}\tHEAD\n{id}\tHEAD")).is_err());
        assert!(References::parse(&format!("{id}\trefs/tags/foo^{{}}")).is_err());
    }
}
