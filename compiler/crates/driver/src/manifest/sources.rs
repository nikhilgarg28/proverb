//! Authorize Git locators and read package metadata from verified snapshots.
use super::{
    bad,
    lockfile::{Git, Lock, Package, write_atomic},
    package_fields, read, string,
};
use crate::pipeline::{Failure, Result};
use proverb_package::{
    Commit, GitHubLocation, References, Repository, Snapshot as Selector, SourceTree, sha256,
};
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Location {
    pub git: String,
    pub subdirectory: String,
}

impl Location {
    pub fn recorded(record: &Package) -> Option<Self> {
        let (git, _) = record.git_source()?;
        Some(Self {
            git: git.into(),
            subdirectory: record.subdirectory.clone(),
        })
    }

    fn check(&self, spec: &Git, origin: &Path) -> Result<()> {
        validate_directory(&self.subdirectory).map_err(|error| bad(origin, error))?;
        if spec.git.as_ref().is_some_and(|git| git != &self.git)
            || spec
                .subdirectory
                .as_ref()
                .is_some_and(|dir| dir != &self.subdirectory)
        {
            return Err(bad(
                origin,
                "explicit Git locator disagrees with the package authority",
            ));
        }
        Ok(())
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Discovery {
    version: u32,
    identity: String,
    git: String,
    subdirectory: String,
}

struct Snapshot {
    git: String,
    commit: Commit,
    tree: SourceTree,
}

pub(super) struct Sources {
    pub root: PathBuf,
    pub offline: bool,
    snapshots: BTreeMap<PathBuf, Snapshot>,
    records: BTreeMap<PathBuf, Package>,
    authorities: BTreeMap<String, Location>,
    refs: BTreeMap<String, References>,
    selectors: BTreeMap<(Location, Git), Commit>,
}

impl Sources {
    pub fn new(root: PathBuf, offline: bool) -> Self {
        Self {
            root,
            offline,
            snapshots: BTreeMap::new(),
            records: BTreeMap::new(),
            authorities: BTreeMap::new(),
            refs: BTreeMap::new(),
            selectors: BTreeMap::new(),
        }
    }

    pub fn repository(&self, git: &str, path: &Path) -> Result<Repository> {
        Repository::https(git, &self.root.join("objects"), self.offline)
            .map_err(|error| bad(path, error.to_string()))
    }

    pub fn references(&mut self, git: &str, origin: &Path) -> Result<&References> {
        if !self.refs.contains_key(git) {
            let refs = self
                .repository(git, origin)?
                .references()
                .map_err(|error| bad(origin, format!("list Git refs for {git}: {error}")))?;
            self.refs.insert(git.to_owned(), refs);
        }
        Ok(&self.refs[git])
    }

    pub fn select(
        &mut self,
        location: &Location,
        spec: &Git,
        selector: &Selector<'_>,
        origin: &Path,
    ) -> Result<Commit> {
        let key = (location.clone(), spec.clone());
        if let Some(commit) = self.selectors.get(&key) {
            return Ok(commit.clone());
        }
        let commit = match selector {
            Selector::Revision(value) => self
                .repository(&location.git, origin)?
                .revision(value)
                .map_err(|error| bad(origin, format!("select Git revision: {error}")))?,
            _ => {
                let refs = self.references(&location.git, origin)?;
                match selector {
                    Selector::Branch(name) => refs.branch(name),
                    Selector::Tag(name) => refs.tag(name),
                    Selector::DefaultBranch => refs.head(),
                    Selector::Revision(_) => unreachable!(),
                }
                .cloned()
                .ok_or_else(|| bad(origin, "requested Git reference was not advertised"))?
            }
        };
        self.selectors.insert(key, commit.clone());
        Ok(commit)
    }

    pub fn location(
        &mut self,
        spec: &Git,
        prior: Option<Location>,
        origin: &Path,
    ) -> Result<Location> {
        if let Some(location) = GitHubLocation::from_identity(
            &spec.package,
            spec.git.as_deref(),
            spec.subdirectory.as_deref(),
        )
        .map_err(|error| bad(origin, error))?
        {
            return Ok(Location {
                git: location.repository,
                subdirectory: location.subdirectory.to_owned(),
            });
        }
        // A verified lock binds the exact authorized source for this edge.
        if let Some(location) = prior {
            location.check(spec, origin)?;
            return Ok(location);
        }
        if let Some(location) = self.authorities.get(&spec.package) {
            location.check(spec, origin)?;
            return Ok(location.clone());
        }
        let (domain, package) = spec
            .package
            .split_once('/')
            .expect("validated package identity");
        let url = format!("https://{domain}/.well-known/proverb/v1/{package}.toml");
        let file = self
            .root
            .join("discovery")
            .join(sha256(spec.package.as_bytes()).replace(':', "-"));
        let bytes = if self.offline {
            fs::read(&file).map_err(|error| {
                bad(
                    origin,
                    format!("no offline discovery record for {}: {error}", spec.package),
                )
            })?
        } else {
            let output = Command::new("curl")
                .args([
                    "-q",
                    "--globoff",
                    "--fail",
                    "--silent",
                    "--show-error",
                    "--proto",
                    "=https",
                    "--max-time",
                    "30",
                    "--max-filesize",
                    "65536",
                    "--write-out",
                    "\n%{response_code}",
                    "--",
                    &url,
                ])
                .stdin(Stdio::null())
                .output()
                .map_err(|error| {
                    bad(
                        origin,
                        format!(
                            "could not run HTTPS discovery for {}: {error}",
                            spec.package
                        ),
                    )
                })?;
            if !output.status.success() {
                return Err(bad(
                    origin,
                    format!(
                        "HTTPS discovery for {} failed: {}",
                        spec.package,
                        String::from_utf8_lossy(&output.stderr).trim()
                    ),
                ));
            }
            let mut output = output.stdout;
            if !output.ends_with(b"\n200") {
                return Err(bad(origin, "package discovery needs an HTTPS 200 response"));
            }
            output.truncate(output.len() - 4);
            output
        };
        if bytes.len() > 65_536 {
            return Err(bad(origin, "Git discovery record exceeds 64 KiB"));
        }
        let text = std::str::from_utf8(&bytes).map_err(|error| bad(origin, error.to_string()))?;
        let record: Discovery =
            toml::from_str(text).map_err(|error| bad(origin, error.to_string()))?;
        if record.version != 1 || record.identity != spec.package {
            return Err(bad(
                origin,
                "discovery must authorize the exact package identity using version 1",
            ));
        }
        let location = Location {
            git: record.git,
            subdirectory: record.subdirectory,
        };
        location.check(spec, origin)?;
        self.repository(&location.git, origin)?;
        if !self.offline {
            fs::create_dir_all(file.parent().expect("discovery folder"))
                .map_err(|error| Failure::io(&file, error))?;
            write_atomic(&file, &bytes).map_err(|error| Failure::io(&file, error))?;
        }
        self.authorities
            .insert(spec.package.clone(), location.clone());
        Ok(location)
    }

    pub fn snapshot(&self, manifest: &Path) -> Option<&Path> {
        self.snapshots
            .keys()
            .find(|root| manifest.starts_with(root))
            .map(PathBuf::as_path)
    }

    pub fn record(&self, manifest: &Path) -> Option<&Package> {
        self.records.get(manifest)
    }

    pub fn open(&mut self, location: &Location, commit: &Commit, origin: &Path) -> Result<PathBuf> {
        validate_directory(&location.subdirectory).map_err(|error| bad(origin, error))?;
        let repo_key = sha256(location.git.as_bytes()).replace(':', "-");
        let root = self
            .root
            .join("snapshots")
            .join(repo_key)
            .join(commit.as_str());
        if !self.snapshots.contains_key(&root) {
            let repo = self.repository(&location.git, origin)?;
            let tree = SourceTree::load(&repo, commit).map_err(|error| {
                bad(
                    origin,
                    format!("could not load {} at {commit}: {error}", location.git),
                )
            })?;
            tree.materialize(&root).map_err(|error| {
                bad(
                    origin,
                    format!("could not verify {} at {commit}: {error}", location.git),
                )
            })?;
            self.snapshots.insert(
                root.clone(),
                Snapshot {
                    git: location.git.clone(),
                    commit: commit.clone(),
                    tree,
                },
            );
        }
        let manifest = root.join(&location.subdirectory).join("Proverb.toml");
        self.record_snapshot(&manifest, &root)?;
        Ok(manifest)
    }

    pub fn sibling(&mut self, owner: &Path, candidate: &Path, lock: &Lock) -> Result<()> {
        if let Some(root) = self.snapshot(owner).map(Path::to_path_buf) {
            if !candidate.starts_with(&root)
                || !candidate
                    .canonicalize()
                    .is_ok_and(|path| path == candidate && path.starts_with(&root))
            {
                return Err(bad(
                    owner,
                    "a fetched path dependency must select a tracked package in the same Git snapshot",
                ));
            }
            self.record_snapshot(candidate, &root)?;
            let record = self.records[candidate].clone();
            let spec = Git {
                package: record
                    .identity
                    .clone()
                    .expect("distributed packages have an identity"),
                git: None,
                subdirectory: None,
                version: None,
                branch: None,
                tag: None,
                rev: None,
            };
            let prior = lock.package(&record.id()).and_then(Location::recorded);
            let selected = self.location(&spec, prior, owner)?;
            if record
                .git_source()
                .is_none_or(|(repository, _)| repository != selected.git)
                || selected.subdirectory != record.subdirectory
            {
                return Err(bad(
                    owner,
                    "fetched sibling does not belong to its declared package authority",
                ));
            }
        }
        Ok(())
    }

    fn record_snapshot(&mut self, path: &Path, root: &Path) -> Result<()> {
        if self.records.contains_key(path) {
            return Ok(());
        }
        let snapshot = &self.snapshots[root];
        let directory = path.parent().expect("manifest has directory");
        let subdirectory =
            super::lockfile::relative(directory, root).map_err(|error| Failure::io(path, error))?;
        let checksum = snapshot
            .tree
            .checksum(&subdirectory)
            .map_err(|error| bad(path, error.to_string()))?;
        let (_, manifest) = read(path)?;
        let (_, package) = package_fields(&manifest, path, Some(root))?;
        let name = string(&package, "name", path)?.expect("validated package name");
        let identity = string(&package, "identity", path)?.ok_or_else(|| {
            bad(
                path,
                "a fetched package must declare its canonical identity",
            )
        })?;
        validate_identity(identity).map_err(|error| bad(path, error))?;
        let version =
            string(&package, "version", path)?.expect("distributed package has a version");
        self.records.insert(
            path.to_path_buf(),
            Package {
                name: name.into(),
                version: Some(version.into()),
                identity: Some(identity.into()),
                source: Some(format!("git+{}#{}", snapshot.git, snapshot.commit)),
                path: None,
                subdirectory,
                checksum: Some(checksum),
                metadata_checksum: None,
                dependencies: Vec::new(),
            },
        );
        Ok(())
    }
}

pub(super) fn validate_identity(identity: &str) -> std::result::Result<(), &'static str> {
    let invalid = "a Git dependency needs a canonical package identity";
    let (authority, path) = identity.split_once('/').ok_or(invalid)?;
    if authority.len() > 253
        || !authority.contains('.')
        || authority.split('.').any(|label| {
            label.is_empty()
                || label.len() > 63
                || label.starts_with('-')
                || label.ends_with('-')
                || !label
                    .bytes()
                    .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'-')
        })
        || path.is_empty()
    {
        return Err(invalid);
    }
    validate_directory(path)?;
    if authority == "github.com"
        && path
            .split('/')
            .take(2)
            .any(|p| p.bytes().any(|b| b.is_ascii_uppercase()))
    {
        return Err("GitHub package identities spell the owner and repository in lowercase");
    }
    Ok(())
}

pub(super) fn validate_directory(path: &str) -> std::result::Result<(), &'static str> {
    if !path.is_empty()
        && path.split('/').any(|part| {
            matches!(part, "" | "." | "..")
                || part.eq_ignore_ascii_case(".git")
                || !part
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
        })
    {
        return Err("package path needs portable slash-separated components");
    }
    Ok(())
}
