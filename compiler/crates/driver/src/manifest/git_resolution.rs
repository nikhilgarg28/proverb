//! Map retained Git requirements to exact package instances.
use super::{
    bad,
    lockfile::{Edge, Git, Lock, Package, PatchPin},
    patches::{Patch, PatchSource, Patches},
    resolution::{EdgeKey, Metadata},
    sources::{Location, Sources},
};
use crate::{
    build_options::Options,
    pipeline::{Failure, Result},
};
use proverb_package::{
    Candidate, Commit, Demand, GitRequirement, ReleaseCandidate, SelectionError, Snapshot,
    solve_releases_excluding,
};
use semver::{Version, VersionReq};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub(super) struct Request {
    pub owner: String,
    pub edge: Edge,
    pub features: Vec<String>,
    pub spec: Git,
    pub host_binary: Option<String>,
}

// Private solver predicates are disjoint from user-declarable feature names.
pub(super) fn target_request(binary: Option<&str>) -> String {
    binary.map_or_else(|| "\0library".into(), |name| format!("\0binary:{name}"))
}

impl Request {
    fn prior<'a>(&self, lock: &'a Lock) -> Option<(&'a Edge, &'a Package)> {
        lock.selected(&self.owner, &self.edge.table, &self.edge.key)
    }

    fn prior_location(&self, lock: &Lock) -> Option<Location> {
        let (edge, record) = self.prior(lock)?;
        let spec = edge.request.as_ref()?;
        if spec.package != self.spec.package
            || spec.git != self.spec.git
            || spec.subdirectory != self.spec.subdirectory
        {
            return None;
        }
        if let Some(patch) = &edge.patch {
            return Some(Location {
                git: patch.repository.clone(),
                subdirectory: patch.subdirectory.clone(),
            });
        }
        Location::recorded(record)
    }

    fn verify_locked_edge(&self, lock: &Lock) -> Result<()> {
        let Some((prior, _)) = self.prior(lock) else {
            return Err(lock.stale(&self.owner));
        };
        let mut edge = self.edge.clone();
        edge.package.clone_from(&prior.package);
        edge.patch.clone_from(&prior.patch);
        if &edge != prior {
            return Err(lock.stale(&self.owner));
        }
        Ok(())
    }
}

#[derive(Clone, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct SelectedGit {
    pub path: PathBuf,
    pub patch: Option<PatchPin>,
}

struct Range<'a> {
    key: &'a EdgeKey,
    request: &'a Request,
    requirement: VersionReq,
}

pub(super) type Exclusions = BTreeSet<(EdgeKey, PathBuf)>;

pub(super) enum ChoiceError {
    Conflict(Failure),
    Fatal(Failure),
}

impl From<Failure> for ChoiceError {
    fn from(error: Failure) -> Self {
        Self::Fatal(error)
    }
}

struct ReleasePlan<'a> {
    lock: &'a Lock,
    options: &'a Options,
    patches: &'a Patches<'a>,
    excludes: &'a Exclusions,
}

pub(super) fn choose(
    requests: &BTreeMap<EdgeKey, Request>,
    lock: &Lock,
    sources: &mut Sources,
    options: &Options,
    patches: &Patches<'_>,
    excludes: &Exclusions,
) -> std::result::Result<BTreeMap<EdgeKey, SelectedGit>, ChoiceError> {
    let mut selected = BTreeMap::new();
    let mut ranges: BTreeMap<(&str, Location), Vec<Range<'_>>> = BTreeMap::new();
    for (key, request) in requests {
        if options.locked {
            request.verify_locked_edge(lock)?;
        }
        let origin = &key.0;
        let location = sources.location(
            &request.spec,
            (!options.refresh_sources)
                .then(|| request.prior_location(lock))
                .flatten(),
            origin,
        )?;
        match request.spec.selection().expect("validated Git requirement") {
            GitRequirement::ReleaseRange(requirement) => {
                ranges
                    .entry((&request.spec.package, location))
                    .or_default()
                    .push(Range {
                        key,
                        request,
                        requirement,
                    });
            }
            GitRequirement::Snapshot { selector, version } => {
                let path = select_snapshot(
                    request,
                    &location,
                    (&selector, version.as_ref()),
                    origin,
                    lock,
                    sources,
                    options,
                )?;
                selected.insert(key.clone(), SelectedGit { path, patch: None });
            }
        }
    }
    let plan = ReleasePlan {
        lock,
        options,
        patches,
        excludes,
    };
    for ((identity, location), demands) in ranges {
        selected.extend(select_releases(
            identity, &location, &demands, sources, &plan,
        )?);
    }
    Ok(selected)
}

fn select_snapshot(
    request: &Request,
    location: &Location,
    selection: (&Snapshot<'_>, Option<&Version>),
    origin: &Path,
    lock: &Lock,
    sources: &mut Sources,
    options: &Options,
) -> Result<PathBuf> {
    let (selector, version) = selection;
    if !options.refresh_sources
        && let Some((edge, record)) = request.prior(lock)
        && edge.patch.is_none()
        && edge.request.as_ref() == Some(&request.spec)
        && let Some(commit) = recorded_commit(location, record)
    {
        if let Snapshot::Revision(revision) = selector
            && !commit.as_str().starts_with(&revision.to_ascii_lowercase())
        {
            return Err(bad(
                &lock.path,
                "locked commit does not match the declared Git revision",
            ));
        }
        let (path, metadata) = inspect(
            location,
            &commit,
            &request.spec.package,
            version,
            sources,
            options,
            origin,
        )?;
        check_checksum(sources, &path, record, &lock.path)?;
        check_snapshot_features(request, &metadata, &path)?;
        return Ok(path);
    }
    if options.locked {
        return Err(lock.stale(&request.owner));
    }
    let commit = sources.select(location, &request.spec, selector, origin)?;
    let (path, metadata) = inspect(
        location,
        &commit,
        &request.spec.package,
        version,
        sources,
        options,
        origin,
    )?;
    check_snapshot_features(request, &metadata, &path)?;
    Ok(path)
}

fn check_snapshot_features(request: &Request, metadata: &Metadata, path: &Path) -> Result<()> {
    if !metadata.accepts(request.host_binary.as_deref(), &[]) {
        let message = request.host_binary.as_ref().map_or_else(
            || "Git dependency has no library target".into(),
            |name| format!("Git host tool has no binary target `{name}`"),
        );
        return Err(bad(path, message));
    }
    if !metadata.accepts(request.host_binary.as_deref(), &request.features) {
        return Err(bad(
            path,
            format!(
                "Git snapshot of {} lacks a requested feature",
                request.spec.package
            ),
        ));
    }
    Ok(())
}

fn select_releases(
    identity: &str,
    location: &Location,
    ranges: &[Range<'_>],
    sources: &mut Sources,
    plan: &ReleasePlan<'_>,
) -> std::result::Result<Vec<(EdgeKey, SelectedGit)>, ChoiceError> {
    let ReleasePlan {
        lock,
        options,
        patches,
        excludes,
    } = *plan;
    let origin = &ranges[0].key.0;
    let mut catalogue = ReleaseCatalogue {
        location,
        identity,
        origin,
        options,
        sources,
        candidates: Vec::new(),
        selected: Vec::new(),
        patch_root: patches.root(),
        indexes: BTreeMap::new(),
    };
    let mut demands = Vec::new();
    let required: Vec<_> = ranges
        .iter()
        .map(|range| {
            let mut names = range.request.features.clone();
            names.push(target_request(range.request.host_binary.as_deref()));
            names
        })
        .collect();
    for (range, names) in ranges.iter().zip(&required) {
        let mut locked = None;
        if !options.refresh_sources
            && let Some((edge, prior)) = range.request.prior(lock)
        {
            let version = prior
                .version
                .as_deref()
                .and_then(|version| Version::parse(version).ok());
            if let Some(version) = version
                && range.requirement.matches(&version)
                && prior.identity.as_deref() == Some(identity)
            {
                let candidate = if let Some(pin) = &edge.patch {
                    patches
                        .matching(location, identity)
                        .find(|entry| &entry.pin(location) == pin)
                        .map(|patch| catalogue.add_patch(patch, Some((prior, &lock.path))))
                        .transpose()?
                } else if let Some(commit) = recorded_commit(location, prior) {
                    let tag = if location.subdirectory.is_empty() {
                        format!("v{version}")
                    } else {
                        format!("{}/v{version}", location.subdirectory)
                    };
                    Some(catalogue.add(
                        ReleaseCandidate {
                            version,
                            tag,
                            commit,
                        },
                        Some((prior, &lock.path)),
                    )?)
                } else {
                    None
                };
                if let Some(id) = candidate
                    && catalogue.candidates[id].source == prior.id()
                    && names
                        .iter()
                        .all(|name| catalogue.candidates[id].features.contains(name))
                {
                    locked = Some(id);
                }
            }
        }
        demands.push(Demand {
            version: &range.requirement,
            features: names,
            locked,
        });
    }
    let solve = |catalogue: &ReleaseCatalogue<'_>| {
        solve_releases_excluding(&demands, &catalogue.candidates, |edge, candidate| {
            excludes.contains(&(
                ranges[edge].key.clone(),
                catalogue.selected[candidate].path.clone(),
            ))
        })
    };
    let mut solution = solve(&catalogue);
    let keeps_locks = solution.as_ref().is_ok_and(|ids| {
        ids.iter()
            .zip(&demands)
            .all(|(id, demand)| Some(*id) == demand.locked)
    });
    if !keeps_locks {
        if options.locked {
            return Err(lock.stale(&ranges[0].request.owner).into());
        }
        for patch in patches.matching(location, identity) {
            catalogue.add_patch(patch, None)?;
        }
        let mut releases = BTreeMap::new();
        let mut first_error = match catalogue.sources.references(&location.git, origin) {
            Ok(refs) => {
                for range in ranges {
                    for release in refs.releases(&location.subdirectory, &range.requirement) {
                        releases.entry(release.tag.clone()).or_insert(release);
                    }
                }
                None
            }
            Err(error) => Some(error),
        };
        for release in releases.into_values() {
            if let Err(error) = catalogue.add(release, None) {
                first_error.get_or_insert(error);
            }
        }
        solution = solve(&catalogue);
        if solution.is_err()
            && let Some(error) = first_error
        {
            return Err(ChoiceError::Conflict(error));
        }
    }
    let chosen = solution.map_err(|error| {
        let error = match error {
            SelectionError::UnsatisfiedDemand(index) => {
                let request = &ranges[index];
                bad(&request.key.0, format!("no verified release of {identity} satisfies {} and the requested features", request.requirement))
            }
            SelectionError::IncompatibleDemands => {
                let mut error = bad(origin, format!("incompatible version requirements in the same compatibility line for Git package {identity}"));
                for range in ranges {
                    error.help.push_str(&format!(
                        "\n  {} from {} [{}] `{}`",
                        range.requirement, range.key.0.display(), range.key.1, range.key.2,
                    ));
                }
                error
            }
            SelectionError::AmbiguousRelease(a, b) => {
                return ChoiceError::Fatal(bad(origin, format!(
                    "ambiguous Git releases for {identity}: `{}` and `{}` have equal precedence and different source",
                    catalogue.candidates[a].description, catalogue.candidates[b].description,
                )));
            }
        };
        ChoiceError::Conflict(error)
    })?;
    Ok(ranges
        .iter()
        .zip(chosen)
        .map(|(range, index)| (range.key.clone(), catalogue.selected[index].clone()))
        .collect())
}

struct ReleaseCatalogue<'a> {
    location: &'a Location,
    identity: &'a str,
    origin: &'a Path,
    options: &'a Options,
    sources: &'a mut Sources,
    candidates: Vec<Candidate>,
    selected: Vec<SelectedGit>,
    patch_root: &'a Path,
    indexes: BTreeMap<(Version, Commit), usize>,
}

impl ReleaseCatalogue<'_> {
    fn add(
        &mut self,
        release: ReleaseCandidate,
        expected: Option<(&Package, &Path)>,
    ) -> Result<usize> {
        let key = (release.version.clone(), release.commit.clone());
        if let Some(&index) = self.indexes.get(&key) {
            if let Some((record, lock)) = expected {
                check_checksum(self.sources, &self.selected[index].path, record, lock)?;
            }
            return Ok(index);
        }
        let (path, metadata) = inspect(
            self.location,
            &release.commit,
            self.identity,
            Some(&release.version),
            self.sources,
            self.options,
            self.origin,
        )?;
        if let Some((record, lock)) = expected {
            check_checksum(self.sources, &path, record, lock)?;
        }
        let index = self.candidates.len();
        self.candidates.push(Candidate {
            version: release.version,
            source: metadata.lock_record.id(),
            description: release.tag,
            features: metadata.candidate_capabilities(),
            content: self
                .sources
                .record(&path)
                .and_then(|record| record.checksum.clone()),
            patched: false,
        });
        self.selected.push(SelectedGit { path, patch: None });
        self.indexes.insert(key, index);
        Ok(index)
    }
    fn add_patch(&mut self, patch: &Patch, expected: Option<(&Package, &Path)>) -> Result<usize> {
        let pin = patch.pin(self.location);
        if let Some((index, _)) = self
            .selected
            .iter()
            .enumerate()
            .find(|(_, selected)| selected.patch.as_ref() == Some(&pin))
        {
            return Ok(index);
        }
        let path = patch.replace(
            self.origin,
            self.sources,
            expected.map(|(record, _)| record),
        )?;
        let metadata = Metadata::candidate(&path, self.options, self.sources, self.patch_root)?;
        let record = &metadata.lock_record;
        if record.identity.as_deref() != Some(self.identity) {
            return Err(bad(
                &path,
                format!("patch must declare identity `{}`", self.identity),
            ));
        }
        let version = record
            .version
            .as_deref()
            .and_then(|version| Version::parse(version).ok())
            .ok_or_else(|| bad(&path, "patch candidate needs a full package version"))?;
        if let PatchSource::Git(spec, _) = &patch.source
            && let Some(assertion) = &spec.version
            && !VersionReq::parse(assertion)
                .expect("validated patch version assertion")
                .matches(&version)
        {
            return Err(bad(
                &path,
                format!("Git patch version must match `{assertion}`"),
            ));
        }
        if let Some((prior, lock)) = expected
            && prior.source.is_some()
            && prior.id() == record.id()
        {
            check_checksum(self.sources, &path, prior, lock)?;
        }
        let source = record.id();
        if self
            .candidates
            .iter()
            .any(|other| other.patched && other.version == version && other.source != source)
        {
            return Err(bad(
                &path,
                format!(
                    "multiple patches for {} at version {version}",
                    self.identity
                ),
            ));
        }
        let index = self.candidates.len();
        self.candidates.push(Candidate {
            version,
            source,
            description: format!("patch {}", pin.label),
            features: metadata.candidate_capabilities(),
            content: record.checksum.clone(),
            patched: true,
        });
        self.selected.push(SelectedGit {
            path,
            patch: Some(pin),
        });
        Ok(index)
    }
}

fn recorded_commit(location: &Location, record: &Package) -> Option<Commit> {
    let (git, commit) = record.git_source()?;
    (git == location.git && record.subdirectory == location.subdirectory).then_some(commit)
}

fn check_checksum(sources: &Sources, path: &Path, expected: &Package, lock: &Path) -> Result<()> {
    if sources
        .record(path)
        .and_then(|record| record.checksum.as_ref())
        != expected.checksum.as_ref()
    {
        return Err(bad(
            lock,
            format!("Git source checksum mismatch for {}", expected.id()),
        ));
    }
    Ok(())
}

fn inspect(
    location: &Location,
    commit: &Commit,
    identity: &str,
    version: Option<&Version>,
    sources: &mut Sources,
    options: &Options,
    origin: &Path,
) -> Result<(PathBuf, Metadata)> {
    let path = sources.open(location, commit, origin)?;
    let record = sources.record(&path).expect("opened package recorded");
    if record.identity.as_deref() != Some(identity) {
        return Err(bad(
            &path,
            format!("Git package must declare identity `{identity}`"),
        ));
    }
    if let Some(expected) = version
        && record
            .version
            .as_deref()
            .and_then(|v| Version::parse(v).ok())
            .as_ref()
            != Some(expected)
    {
        return Err(bad(
            &path,
            format!("Git package version must match `{expected}`"),
        ));
    }
    let metadata = Metadata::candidate(&path, options, sources, Path::new(""))?;
    Ok((path, metadata))
}
