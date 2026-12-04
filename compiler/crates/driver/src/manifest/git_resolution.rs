//! Map retained Git requirements to exact package instances.
use super::{
    bad,
    lockfile::{Edge, Git, Lock, Package},
    resolution::{EdgeKey, Metadata},
    sources::{Location, Sources},
};
use crate::{build_options::Options, pipeline::Result};
use proverb_package::{
    Candidate, Commit, Demand, GitRequirement, ReleaseCandidate, SelectionError, Snapshot,
    solve_releases,
};
use semver::{Version, VersionReq};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub(super) struct Request {
    pub owner: String,
    pub edge: Edge,
    pub features: Vec<String>,
    pub spec: Git,
}

impl Request {
    fn prior<'a>(&self, lock: &'a Lock) -> Option<(&'a Edge, &'a Package)> {
        lock.selected(&self.owner, &self.edge.table, &self.edge.key)
    }

    fn prior_location<'a>(&self, lock: &'a Lock) -> Option<&'a Package> {
        let (edge, record) = self.prior(lock)?;
        let spec = edge.request.as_ref()?;
        (spec.package == self.spec.package
            && spec.git == self.spec.git
            && spec.subdirectory == self.spec.subdirectory)
            .then_some(record)
    }

    fn verify_locked_edge(&self, lock: &Lock) -> Result<()> {
        let Some((prior, _)) = self.prior(lock) else {
            return Err(lock.stale(&self.owner));
        };
        let mut edge = self.edge.clone();
        edge.package.clone_from(&prior.package);
        if &edge != prior {
            return Err(lock.stale(&self.owner));
        }
        Ok(())
    }
}

struct Range<'a> {
    key: &'a EdgeKey,
    request: &'a Request,
    requirement: VersionReq,
}

pub(super) fn choose(
    requests: &BTreeMap<EdgeKey, Request>,
    lock: &Lock,
    sources: &mut Sources,
    options: &Options,
) -> Result<BTreeMap<EdgeKey, PathBuf>> {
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
                selected.insert(key.clone(), path);
            }
        }
    }
    for ((identity, location), demands) in ranges {
        selected.extend(select_releases(
            identity, &location, &demands, lock, sources, options,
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
    if !metadata.accepts(&request.features) {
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
    lock: &Lock,
    sources: &mut Sources,
    options: &Options,
) -> Result<Vec<(EdgeKey, PathBuf)>> {
    let origin = &ranges[0].key.0;
    let mut catalogue = ReleaseCatalogue {
        location,
        identity,
        origin,
        options,
        sources,
        candidates: Vec::new(),
        paths: Vec::new(),
        indexes: BTreeMap::new(),
    };
    let mut demands = Vec::new();
    for range in ranges {
        let mut locked = None;
        if !options.refresh_sources
            && let Some((_, prior)) = range.request.prior(lock)
            && let Some(commit) = recorded_commit(location, prior)
            && prior.identity.as_deref() == Some(identity)
        {
            let version = Version::parse(
                prior
                    .version
                    .as_deref()
                    .expect("validated Git lock version"),
            )
            .expect("validated SemVer");
            if range.requirement.matches(&version) {
                let tag = if location.subdirectory.is_empty() {
                    format!("v{version}")
                } else {
                    format!("{}/v{version}", location.subdirectory)
                };
                let id = catalogue.add(
                    ReleaseCandidate {
                        version,
                        tag,
                        commit,
                    },
                    Some((prior, &lock.path)),
                )?;
                if range
                    .request
                    .features
                    .iter()
                    .all(|name| catalogue.candidates[id].features.contains(name))
                {
                    locked = Some(id);
                }
            }
        }
        demands.push(Demand {
            version: &range.requirement,
            features: &range.request.features,
            locked,
        });
    }
    let mut solution = solve_releases(&demands, &catalogue.candidates);
    let keeps_locks = solution.as_ref().is_ok_and(|ids| {
        ids.iter()
            .zip(&demands)
            .all(|(id, demand)| Some(*id) == demand.locked)
    });
    if !keeps_locks {
        if options.locked {
            return Err(lock.stale(&ranges[0].request.owner));
        }
        let refs = catalogue.sources.references(&location.git, origin)?;
        let mut releases = BTreeMap::new();
        for range in ranges {
            for release in refs.releases(&location.subdirectory, &range.requirement) {
                releases.entry(release.tag.clone()).or_insert(release);
            }
        }
        let mut first_error = None;
        for release in releases.into_values() {
            if let Err(error) = catalogue.add(release, None) {
                first_error.get_or_insert(error);
            }
        }
        solution = solve_releases(&demands, &catalogue.candidates);
        if solution.is_err()
            && let Some(error) = first_error
        {
            return Err(error);
        }
    }
    let chosen = solution.map_err(|error| match error {
        SelectionError::UnsatisfiedDemand(index) => {
            let request = &ranges[index];
            bad(&request.key.0, format!("no verified release of {identity} satisfies {} and the requested features", request.requirement))
        }
        SelectionError::IncompatibleDemands => bad(origin, format!("incompatible version requirements for Git package {identity}")),
        SelectionError::AmbiguousRelease(a, b) => bad(origin, format!(
            "ambiguous Git releases for {identity}: `{}` and `{}` have equal precedence and different source",
            catalogue.candidates[a].release.tag, catalogue.candidates[b].release.tag,
        )),
    })?;
    Ok(ranges
        .iter()
        .zip(chosen)
        .map(|(range, index)| (range.key.clone(), catalogue.paths[index].clone()))
        .collect())
}

struct ReleaseCatalogue<'a> {
    location: &'a Location,
    identity: &'a str,
    origin: &'a Path,
    options: &'a Options,
    sources: &'a mut Sources,
    candidates: Vec<Candidate>,
    paths: Vec<PathBuf>,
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
                check_checksum(self.sources, &self.paths[index], record, lock)?;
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
            release,
            features: metadata.feature_names(),
            content: self
                .sources
                .record(&path)
                .and_then(|record| record.checksum.clone()),
            patched: false,
        });
        self.paths.push(path);
        self.indexes.insert(key, index);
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
    let metadata = Metadata::candidate(&path, options, sources)?;
    if !metadata.accepts(&[]) {
        return Err(bad(&path, "Git dependency has no library target"));
    }
    Ok((path, metadata))
}
