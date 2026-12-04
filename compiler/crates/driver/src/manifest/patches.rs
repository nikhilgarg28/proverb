//! Root-owned replacement candidates for release range requirements.
use super::{
    bad,
    lockfile::{Git, PatchPin},
    sources::{self, Location, Sources},
    string, table,
};
use crate::pipeline::Result;
use proverb_package::{GitRequirement, Repository, sha256};
use std::path::{Path, PathBuf};
use toml::Table;

pub(super) struct Patches<'a> {
    root: &'a Path,
    entries: Vec<Patch>,
}

pub(super) struct Patch {
    origin: String,
    label: String,
    definition: String,
    identity: String,
    pub source: PatchSource,
}

pub(super) enum PatchSource {
    Local(PathBuf),
    Git(Git, Location),
}

impl<'a> Patches<'a> {
    pub fn read(root: &'a Path, manifest: &Table) -> Result<Self> {
        let mut entries = Vec::new();
        for (original, entries_table) in table(manifest, "patch", root)?.into_iter().flatten() {
            check_locator(original, root)?;
            let definitions = entries_table
                .as_table()
                .ok_or_else(|| bad(root, "patch source needs a table of candidate definitions"))?;
            for (label, value) in definitions {
                let fields = value
                    .as_table()
                    .ok_or_else(|| bad(root, "patch candidate needs a source table"))?;
                let entry = Patch::read(original, label, fields, root)?;
                entries.push(entry);
            }
        }
        Ok(Self { root, entries })
    }

    pub fn matching<'b>(
        &'b self,
        location: &'b Location,
        identity: &'b str,
    ) -> impl Iterator<Item = &'b Patch> {
        self.entries
            .iter()
            .filter(move |entry| entry.origin == location.git && entry.identity == identity)
    }

    pub fn report_unused<'b>(&self, selected: impl Iterator<Item = &'b PatchPin>) {
        let selected: std::collections::BTreeSet<_> = selected
            .map(|pin| (pin.repository.as_str(), pin.label.as_str()))
            .collect();
        for entry in &self.entries {
            if !selected.contains(&(entry.origin.as_str(), entry.label.as_str())) {
                eprintln!(
                    "warning: {}: patch `{}` for {} was not selected",
                    self.root.display(),
                    entry.label,
                    entry.identity,
                );
            }
        }
    }

    pub fn root(&self) -> &Path {
        self.root.parent().expect("root manifest directory")
    }
}

impl Patch {
    fn read(origin: &str, label: &str, entry: &Table, root: &Path) -> Result<Self> {
        let get = |field| string(entry, field, root).map(|part| part.map(str::to_owned));
        let identity = get("package")?
            .ok_or_else(|| bad(root, "patch candidate needs a canonical package identity"))?;
        sources::validate_identity(&identity).map_err(|error| bad(root, error))?;
        let source = if let Some(path) = get("path")? {
            if entry.len() != 2 || Path::new(&path).is_absolute() {
                return Err(bad(
                    root,
                    "a path patch needs only a package identity and relative path",
                ));
            }
            let directory = root.parent().expect("root manifest directory");
            PatchSource::Local(directory.join(path).join("Proverb.toml"))
        } else {
            for field in entry.keys() {
                if !matches!(
                    field.as_str(),
                    "package" | "git" | "subdirectory" | "version" | "branch" | "tag" | "rev"
                ) {
                    return Err(bad(root, format!("unsupported patch field `{field}`")));
                }
            }
            let git = get("git")?
                .ok_or_else(|| bad(root, "patch candidate needs a path or Git locator"))?;
            check_locator(&git, root)?;
            let subdirectory = get("subdirectory")?.unwrap_or_default();
            sources::validate_directory(&subdirectory).map_err(|error| bad(root, error))?;
            let mut spec = Git {
                package: identity.clone(),
                git: Some(git.clone()),
                subdirectory: Some(subdirectory.clone()),
                version: None,
                branch: get("branch")?,
                tag: get("tag")?,
                rev: get("rev")?,
            };
            spec.selection().map_err(|error| bad(root, error))?;
            spec.version = get("version")?;
            if let Some(version) = &spec.version {
                semver::VersionReq::parse(version).map_err(|error| {
                    bad(
                        root,
                        format!("invalid Git patch version assertion: {error}"),
                    )
                })?;
            }
            PatchSource::Git(spec, Location { git, subdirectory })
        };
        Ok(Self {
            origin: origin.into(),
            label: label.into(),
            definition: sha256(entry.to_string().as_bytes()),
            identity,
            source,
        })
    }

    pub fn pin(&self, original: &Location) -> PatchPin {
        PatchPin {
            label: self.label.clone(),
            definition: self.definition.clone(),
            repository: original.git.clone(),
            subdirectory: original.subdirectory.clone(),
        }
    }

    pub fn replace(
        &self,
        root: &Path,
        sources: &mut Sources,
        prior: Option<&super::lockfile::Package>,
    ) -> Result<PathBuf> {
        match &self.source {
            PatchSource::Local(path) => path.canonicalize().map_err(|error| {
                bad(
                    root,
                    format!("cannot load path patch `{}`: {error}", self.label),
                )
            }),
            PatchSource::Git(spec, location) => {
                let commit = if let Some(prior) = prior
                    && let Some((git, commit)) = prior.git_source()
                    && git == location.git
                    && prior.subdirectory == location.subdirectory
                {
                    commit
                } else {
                    // A patch with version alone asserts the default branch's
                    // version, since the replacement supplies one candidate.
                    let selector_spec = Git {
                        version: None,
                        ..spec.clone()
                    };
                    let GitRequirement::Snapshot { selector, .. } =
                        selector_spec.selection().expect("checked patch selector")
                    else {
                        unreachable!()
                    };
                    sources.select(location, &selector_spec, &selector, root)?
                };
                sources.open(location, &commit, root)
            }
        }
    }
}

fn check_locator(git: &str, root: &Path) -> Result<()> {
    Repository::https(git, root, true)
        .map(|_| ())
        .map_err(|error| bad(root, error.to_string()))
}
