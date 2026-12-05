//! Workspace-wide metadata closure. Build selection independently projects active edges.

use super::host_tasks::{self, HostTasks};
use super::{
    Dependency, DependencySource, FeatureDemand, Features, RequirementScope, Workspace, bad,
    boolean, build_cfg, dependencies, discover, feature_dependency_keys, package_fields, read,
    string, table, targets, unsupported_target_fields,
};
use super::{
    git_resolution::{self, ChoiceError, Exclusions, Request, SelectedGit},
    lockfile::{self, Lock},
    patches::Patches,
    sources::Sources,
};
use crate::build_options::Options;
use crate::{
    pipeline::{Failure, Result},
    toolchain::Toolchain,
};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub struct Resolution {
    pub inputs: BTreeSet<PathBuf>,
    pub cache_root: PathBuf,
    pub toolchain: Option<Toolchain>,
    entry: PathBuf,
    members: BTreeMap<PathBuf, Member>,
    defaults: BTreeSet<PathBuf>,
    workspace_root: bool,
    selected_edges: BTreeMap<EdgeKey, PathBuf>,
    snapshots: BTreeMap<PathBuf, PathBuf>,
}

struct Member {
    name: String,
    features: Features,
    has_library: bool,
    binaries: BTreeSet<String>,
    tests: BTreeSet<String>,
}

impl Member {
    fn has_target(&self, options: &Options) -> bool {
        (!options.lib || self.has_library)
            && options
                .bin
                .as_ref()
                .is_none_or(|name| self.binaries.contains(name))
            && options
                .integration
                .as_ref()
                .is_none_or(|name| self.tests.contains(name))
    }
}

pub(super) type EdgeKey = (PathBuf, String, String);

pub(super) struct Metadata {
    member: Member,
    workspace: Option<PathBuf>,
    requirements: Vec<Dependency>,
    host_targets: BTreeSet<String>,
    pub lock_record: lockfile::Package,
}

impl Metadata {
    fn load(
        path: &Path,
        options: &Options,
        root: bool,
        lock_root: &Path,
        sources: &Sources,
    ) -> Result<Self> {
        let (path, manifest) = read(path)?;
        let (workspace, package) = package_fields(&manifest, &path, sources.snapshot(&path))?;
        let name = string(&package, "name", &path)?.expect("validated package name");
        let lib = table(&manifest, "lib", &path)?;
        let tasks = HostTasks::read(&manifest, &path, workspace.as_ref())?;
        if let Some(lib) = lib {
            unsupported_target_fields(lib, &path)?;
            if let Some(source) = host_tasks::target_root(lib, &path)? {
                tasks.validate(&source, &path)?;
            }
        }
        let has_library = lib.is_some()
            || boolean(&package, "autolib", &path)?
                && path.with_file_name("src").join("lib.prvb").is_file();
        let (bin_paths, binaries) = targets(&manifest, &package, name, &path, false)?;
        let (test_paths, tests) = targets(&manifest, &package, name, &path, true)?;
        for source in bin_paths.values().chain(test_paths.values()) {
            tasks.validate(source, &path)?;
        }
        let crate_tables = binaries
            .iter()
            .map(|(name, table)| (*table, "bin", *name))
            .chain(tests.iter().map(|(name, table)| (*table, "test", *name)));
        let keys = feature_dependency_keys(
            &manifest,
            lib.into_iter()
                .chain(crate_tables.clone().map(|(table, _, _)| table)),
            &path,
        )?;
        let features = Features::read(&manifest, &keys, &path)?;
        let scope = if root {
            RequirementScope::ResolveRoot
        } else {
            RequirementScope::ResolveLibrary
        };
        let (configuration, _) = build_cfg(&manifest, options, &path)?;
        let mut requirements = dependencies(
            &manifest,
            lib.map(|t| (t, "lib", "")),
            &configuration,
            &path,
            scope,
            workspace.as_ref(),
        )?;
        requirements.extend(tasks.requirements);
        if root {
            for target in crate_tables {
                requirements.extend(dependencies(
                    &manifest,
                    Some(target),
                    &configuration,
                    &path,
                    scope,
                    workspace.as_ref(),
                )?);
            }
            requirements.sort();
            requirements.dedup();
        }
        let lock_record = if let Some(record) = sources.record(&path) {
            record.clone()
        } else {
            let mut normalized = manifest.clone();
            normalized.remove("patch");
            let mut input = normalized.to_string();
            if let Some(workspace) = &workspace
                && workspace.manifest != path
            {
                let (_, mut root_manifest) = read(&workspace.manifest)?;
                root_manifest.remove("patch");
                input.push('\0');
                input.push_str(&root_manifest.to_string());
            }
            let relative =
                lockfile::relative(&path, lock_root).map_err(|error| Failure::io(&path, error))?;
            lockfile::Package {
                name: name.into(),
                version: string(&package, "version", &path)?.map(str::to_owned),
                identity: string(&package, "identity", &path)?.map(str::to_owned),
                source: None,
                path: Some(relative),
                subdirectory: String::new(),
                checksum: None,
                metadata_checksum: Some(proverb_package::sha256(input.as_bytes())),
                dependencies: Vec::new(),
            }
        };
        Ok(Self {
            lock_record,
            member: Member {
                name: name.into(),
                features,
                has_library,
                binaries: bin_paths.into_keys().collect(),
                tests: test_paths.into_keys().collect(),
            },
            workspace: workspace.map(|w| w.manifest),
            requirements,
            host_targets: BTreeSet::new(),
        })
    }

    fn retain_host_binary(
        &mut self,
        binary: &str,
        path: &Path,
        options: &Options,
        sources: &Sources,
    ) -> Result<bool> {
        if !self.member.binaries.contains(binary) {
            return Err(bad(
                path,
                format!("host tool has no binary target `{binary}`"),
            ));
        }
        if !self.host_targets.insert(binary.into()) {
            return Ok(false);
        }
        let (_, data) = read(path)?;
        let (workspace, package) = package_fields(&data, path, sources.snapshot(path))?;
        let name = string(&package, "name", path)?.expect("validated package name");
        let (_, explicit) = targets(&data, &package, name, path, false)?;
        if let Some(entry) = explicit.get(binary) {
            let (cfg, _) = build_cfg(&data, options, path)?;
            self.requirements.extend(dependencies(
                &data,
                Some((entry, "bin", binary)),
                &cfg,
                path,
                RequirementScope::ResolveLibrary,
                workspace.as_ref(),
            )?);
            self.requirements.sort();
            self.requirements.dedup();
        }
        Ok(true)
    }
}

impl Resolution {
    pub fn load(options: &Options) -> Result<Option<Self>> {
        if options.core {
            return Ok(None);
        }
        let Some(path) = discover(options)? else {
            if options.workspace
                || !options.packages.is_empty()
                || options.lib
                || options.bin.is_some()
                || options.integration.is_some()
                || !options.cfg.is_empty()
                || !options.features.is_empty()
                || !options.default_features
                || options.locked
                || options.offline
                || options.toolchain.is_some()
            {
                return Err(bad(
                    Path::new("Proverb.toml"),
                    "package options need a manifest",
                ));
            }
            return Ok(None);
        };
        let (entry, manifest) = read(&path)?;
        let workspace_path = match table(&manifest, "package", &entry)? {
            Some(package) => Workspace::load(&entry, &manifest, package, None)?.map(|w| w.manifest),
            None if table(&manifest, "workspace", &entry)?.is_some() => {
                if table(&manifest, "build", &entry)?.is_some_and(|build| !build.is_empty()) {
                    return Err(bad(&entry, "host tasks must be declared by a package"));
                }
                Some(entry.clone())
            }
            None => {
                return Err(bad(
                    &entry,
                    "select a manifest declaring a package or workspace",
                ));
            }
        };
        let workspace_path = workspace_path.as_deref();
        let root_manifest = workspace_path.unwrap_or(&entry);
        let lock_root = root_manifest
            .parent()
            .expect("root manifest has a directory");
        let toolchain = options
            .toolchain
            .as_deref()
            .map(|name| Toolchain::load(lock_root, name, options))
            .transpose()?;
        let cache_root = lock_root.join("target").join("proverb-cache");
        let lock = Lock::read(lock_root, &cache_root, options.locked)?;
        let workspace_data;
        let root_data = if root_manifest == entry {
            &manifest
        } else {
            workspace_data = read(root_manifest)?.1;
            &workspace_data
        };
        let patches = Patches::read(root_manifest, root_data)?;
        let mut sources = Sources::new(cache_root.join("git"), options.offline);
        let mut options = options.clone();
        options.cfg.clear();
        let (roots, root_packages, defaults) = if let Some(path) = workspace_path {
            let (workspace, root_package) = Workspace::read_workspace(path)?;
            let listed = workspace.listed_members(root_package)?;
            let (roots, packages) =
                Self::members(&workspace, listed, &options, lock_root, &sources)?;
            let defaults = workspace.default_members(&roots, root_package)?;
            (roots, packages, defaults)
        } else {
            let metadata = Metadata::load(&entry, &options, true, lock_root, &sources)?;
            let roots = BTreeSet::from([entry.clone()]);
            (
                roots.clone(),
                BTreeMap::from([(entry.clone(), metadata)]),
                roots,
            )
        };
        if !roots.contains(&entry) && workspace_path != Some(entry.as_path()) {
            return Err(bad(
                &entry,
                format!(
                    "package is not a member of the enclosing workspace {}",
                    workspace_path
                        .expect("standalone package is a root")
                        .display(),
                ),
            ));
        }
        let mut graph = Closure::new(&roots, root_packages, &options, workspace_path, lock_root);
        let chosen = graph.solve(&entry, &lock, &mut sources, &patches)?;
        graph.publish(&lock, options.locked, &chosen)?;
        patches.report_unused(chosen.values().filter_map(|source| source.patch.as_ref()));
        let mut inputs = BTreeSet::from([lock.path.clone()]);
        inputs.extend(workspace_path.map(Path::to_path_buf));
        inputs.extend(toolchain.as_ref().map(|pin| pin.path.clone()));
        let mut members = BTreeMap::new();
        let mut snapshots = BTreeMap::new();
        for (path, metadata) in graph.packages {
            inputs.insert(path.clone());
            inputs.extend(metadata.workspace);
            if roots.contains(&path) {
                members.insert(path, metadata.member);
            } else if let Some(root) = sources.snapshot(&path) {
                snapshots.insert(path, root.to_path_buf());
            }
        }
        let workspace_root = workspace_path == Some(entry.as_path());
        let selected_edges = graph.selected;
        Ok(Some(Self {
            inputs,
            cache_root,
            toolchain,
            entry,
            members,
            defaults,
            workspace_root,
            selected_edges,
            snapshots,
        }))
    }

    pub fn dependency_path(&self, owner: &Path, entry: &Dependency) -> Result<&Path> {
        self.selected_edges
            .get(&(owner.to_path_buf(), entry.table.clone(), entry.key.clone()))
            .map(PathBuf::as_path)
            .ok_or_else(|| {
                bad(
                    owner,
                    format!(
                        "dependency `{}` was not retained during resolution",
                        entry.key
                    ),
                )
            })
    }

    pub fn snapshot(&self, path: &Path) -> Option<&Path> {
        self.snapshots.get(path).map(PathBuf::as_path)
    }

    pub fn select_packages(&self, options: &Options) -> Result<Vec<Options>> {
        let selected: BTreeSet<_> = if options.workspace {
            self.members.keys().cloned().collect()
        } else if !options.packages.is_empty() {
            options
                .packages
                .iter()
                .map(|name| self.named_member(self.members.keys(), name))
                .collect::<Result<_>>()?
        } else if !self.workspace_root {
            BTreeSet::from([self.entry.clone()])
        } else {
            self.defaults.clone()
        };
        if selected.is_empty() {
            return Err(bad(&self.entry, "no workspace packages were selected"));
        }
        let mut requests: BTreeMap<&PathBuf, Vec<String>> =
            selected.iter().map(|path| (path, Vec::new())).collect();
        for written in &options.features {
            if let Some((package, feature)) = written.split_once('/') {
                let path = self.named_member(selected.iter(), package)?;
                if !self.members[&path].features.declares(feature) {
                    return Err(bad(
                        &self.entry,
                        format!(
                            "requested feature `{feature}` is not declared by package `{package}`"
                        ),
                    ));
                }
                requests.get_mut(&path).unwrap().push(feature.into());
            } else {
                let mut declared = false;
                for (path, routed) in &mut requests {
                    if self.members[*path].features.declares(written) {
                        declared = true;
                        routed.push(written.clone());
                    }
                }
                if !declared {
                    return Err(bad(
                        &self.entry,
                        format!(
                            "requested feature `{written}` is not declared by any selected package"
                        ),
                    ));
                }
            }
        }
        if requests.len() > 1 {
            requests.retain(|path, _| self.members[*path].has_target(options));
            if requests.is_empty() {
                return Err(bad(
                    &self.entry,
                    "no matching target in the selected packages",
                ));
            }
        }
        Ok(requests
            .into_iter()
            .map(|(path, features)| {
                let mut config = options.clone();
                config.manifest = Some(path.clone());
                config.paths = vec![path.parent().expect("manifest has directory").to_path_buf()];
                config.packages.clear();
                config.workspace = false;
                config.features = features;
                config
            })
            .collect())
    }

    fn named_member<'a>(
        &self,
        paths: impl Iterator<Item = &'a PathBuf>,
        name: &str,
    ) -> Result<PathBuf> {
        let mut matches = paths.filter(|path| self.members[*path].name == name);
        let path = matches.next().ok_or_else(|| {
            bad(
                &self.entry,
                format!("no selected workspace package named `{name}`"),
            )
        })?;
        if matches.next().is_some() {
            return Err(bad(
                &self.entry,
                format!("workspace package name `{name}` is ambiguous"),
            ));
        }
        Ok(path.clone())
    }

    fn members(
        workspace: &Workspace,
        mut members: BTreeSet<PathBuf>,
        options: &Options,
        lock_root: &Path,
        sources: &Sources,
    ) -> Result<(BTreeSet<PathBuf>, BTreeMap<PathBuf, Metadata>)> {
        let mut packages = BTreeMap::new();
        let mut pending = members.clone();
        while let Some(path) = pending.pop_first() {
            let metadata = Metadata::load(&path, options, true, lock_root, sources)?;
            if metadata.workspace.as_ref() != Some(&workspace.manifest) {
                return Err(bad(
                    &path,
                    format!(
                        "package has conflicting workspace ownership with {}",
                        workspace.manifest.display()
                    ),
                ));
            }
            for edge in &metadata.requirements {
                if let DependencySource::Local(candidate) = &edge.source
                    && candidate.starts_with(workspace.root())
                    && !workspace.excludes(candidate)?
                    && members.insert(candidate.clone())
                {
                    pending.insert(candidate.clone());
                }
            }
            packages.insert(path, metadata);
        }
        Ok((members, packages))
    }
}

impl Metadata {
    pub fn candidate(
        path: &Path,
        options: &Options,
        sources: &Sources,
        lock_root: &Path,
    ) -> Result<Self> {
        Self::load(path, options, false, lock_root, sources)
    }

    pub fn accepts(&self, binary: Option<&str>, features: &[String]) -> bool {
        binary.map_or(self.member.has_library, |name| {
            self.member.binaries.contains(name)
        }) && features
            .iter()
            .all(|feature| self.member.features.declares(feature))
    }

    pub fn candidate_capabilities(&self) -> BTreeSet<String> {
        self.member
            .features
            .names()
            .map(str::to_owned)
            .chain(
                self.member
                    .has_library
                    .then(|| git_resolution::target_request(None)),
            )
            .chain(
                self.member
                    .binaries
                    .iter()
                    .map(|binary| git_resolution::target_request(Some(binary))),
            )
            .collect()
    }
}

impl Dependency {
    fn key(&self, owner: &Path) -> EdgeKey {
        (owner.to_path_buf(), self.table.clone(), self.key.clone())
    }

    fn lock_edge(&self, package: String) -> lockfile::Edge {
        let normalize = |values: &[String]| {
            values
                .iter()
                .cloned()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect()
        };
        lockfile::Edge {
            table: self.table.clone(),
            key: self.key.clone(),
            package,
            cfg: normalize(&self.cfg),
            features: normalize(&self.features),
            default_features: self.default_features,
            optional: self.optional,
            public: self.public,
            patch: None,
            request: match &self.source {
                DependencySource::Local(_) => None,
                DependencySource::Git(spec) => Some(spec.clone()),
            },
        }
    }
}

struct Closure<'a> {
    roots: &'a BTreeSet<PathBuf>,
    packages: BTreeMap<PathBuf, Metadata>,
    options: &'a Options,
    workspace_path: Option<&'a Path>,
    lock_root: &'a Path,
    requests: BTreeMap<EdgeKey, Request>,
    selected: BTreeMap<EdgeKey, PathBuf>,
}

impl<'a> Closure<'a> {
    fn new(
        roots: &'a BTreeSet<PathBuf>,
        packages: BTreeMap<PathBuf, Metadata>,
        options: &'a Options,
        workspace_path: Option<&'a Path>,
        lock_root: &'a Path,
    ) -> Self {
        Self {
            roots,
            packages,
            options,
            workspace_path,
            lock_root,
            requests: BTreeMap::new(),
            selected: BTreeMap::new(),
        }
    }

    fn solve(
        &mut self,
        entry: &Path,
        lock: &Lock,
        sources: &mut Sources,
        patches: &Patches<'_>,
    ) -> Result<BTreeMap<EdgeKey, SelectedGit>> {
        let mut pending = vec![Exclusions::new()];
        let mut tried = BTreeSet::new();
        let mut first_failure = None;
        while let Some(excludes) = pending.pop() {
            if !tried.insert(excludes.clone()) {
                continue;
            }
            let mut chosen = BTreeMap::new();
            let mut seen = BTreeSet::new();
            let failure = loop {
                self.collect(&chosen, lock, sources)?;
                match git_resolution::choose(
                    &self.requests,
                    lock,
                    sources,
                    self.options,
                    patches,
                    &excludes,
                ) {
                    Ok(next) if next == chosen => return Ok(chosen),
                    Ok(next) if seen.insert(next.clone()) => chosen = next,
                    Ok(_) => break bad(entry, "Git dependencies do not admit a stable resolution"),
                    Err(ChoiceError::Fatal(failure)) => return Err(failure),
                    Err(ChoiceError::Conflict(failure)) => break failure,
                }
            };
            if self.options.locked {
                return Err(failure);
            }
            first_failure.get_or_insert(failure);
            for (key, candidate) in &chosen {
                let is_range = self.requests.get(key).is_some_and(|request| {
                    matches!(
                        request.spec.selection(),
                        Ok(proverb_package::GitRequirement::ReleaseRange(_))
                    )
                });
                if is_range {
                    let mut retry = excludes.clone();
                    if retry.insert((key.clone(), candidate.path.clone())) {
                        pending.push(retry);
                    }
                }
            }
        }
        Err(first_failure.expect("at least one resolution attempt"))
    }

    fn collect(
        &mut self,
        chosen: &BTreeMap<EdgeKey, SelectedGit>,
        lock: &Lock,
        sources: &mut Sources,
    ) -> Result<()> {
        self.packages.retain(|path, _| self.roots.contains(path));
        self.requests.clear();
        self.selected.clear();
        let mut pending = self.roots.clone();
        let mut demands = BTreeMap::<PathBuf, FeatureDemand>::new();
        let mut parents = BTreeMap::<PathBuf, PathBuf>::new();
        while let Some(path) = pending.pop_first() {
            let root = self.roots.contains(&path);
            let metadata = &self.packages[&path];
            let owner = metadata.lock_record.id();
            let eligible_optional = metadata
                .requirements
                .iter()
                .filter(|edge| edge.optional)
                .map(|edge| edge.key.as_str())
                .collect();
            let projection = metadata.member.features.project(
                demands.entry(path.clone()).or_default(),
                &eligible_optional,
                root,
                &path,
            )?;
            let retained: Vec<_> = metadata
                .requirements
                .iter()
                .filter(|edge| {
                    root || !edge.optional || projection.activated.contains(edge.key.as_str())
                })
                .map(|edge| {
                    let names: BTreeSet<_> = edge
                        .features
                        .iter()
                        .map(String::as_str)
                        .chain(
                            projection
                                .forwarded
                                .get(edge.key.as_str())
                                .filter(|_| edge.host_binary.is_none())
                                .into_iter()
                                .flatten()
                                .copied(),
                        )
                        .map(str::to_owned)
                        .collect();
                    (edge.clone(), names.into_iter().collect::<Vec<_>>())
                })
                .collect();
            for (edge, names) in retained {
                let key = edge.key(&path);
                let origin = |mut error: Failure| {
                    error.help.push_str(&format!(
                        "\nRequirement `{}` is declared in {}.",
                        edge.key,
                        path.display()
                    ));
                    let mut parent = parents.get(&path);
                    while let Some(ancestor) = parent {
                        error
                            .help
                            .push_str(&format!("\n  required from {}", ancestor.display()));
                        parent = parents.get(ancestor);
                    }
                    error
                };
                let candidate = match &edge.source {
                    DependencySource::Local(candidate) => {
                        sources.sibling(&path, candidate, lock).map_err(&origin)?;
                        candidate
                    }
                    DependencySource::Git(spec) => {
                        self.requests.insert(
                            key.clone(),
                            Request {
                                owner: owner.clone(),
                                edge: edge.lock_edge(String::new()),
                                features: names.clone(),
                                spec: spec.clone(),
                                host_binary: edge.host_binary.clone(),
                            },
                        );
                        let Some(candidate) = chosen.get(&key) else {
                            continue;
                        };
                        &candidate.path
                    }
                };
                if candidate == &path {
                    return Err(origin(bad(
                        &path,
                        format!("dependency `{}` names its own package", edge.key),
                    )));
                }
                let new = !self.packages.contains_key(candidate);
                if new {
                    let external =
                        Metadata::load(candidate, self.options, false, self.lock_root, sources)
                            .map_err(&origin)?;
                    if external
                        .workspace
                        .as_deref()
                        .is_some_and(|owner| Some(owner) == self.workspace_path)
                    {
                        return Err(origin(bad(
                            candidate,
                            "dependency is not a member of this workspace",
                        )));
                    }
                    self.packages.insert(candidate.clone(), external);
                }
                let target = self
                    .packages
                    .get_mut(candidate)
                    .expect("retained package metadata");
                let new_host = if let Some(binary) = edge.host_binary.as_deref() {
                    target
                        .retain_host_binary(binary, candidate, self.options, sources)
                        .map_err(&origin)?
                } else if !target.member.has_library {
                    return Err(origin(bad(candidate, "dependency has no library target")));
                } else {
                    false
                };
                if let Some(name) = names
                    .iter()
                    .find(|name| !target.member.features.declares(name))
                {
                    if matches!(edge.source, DependencySource::Git(_)) {
                        // This assignment was made before all incoming feature
                        // requests were known. Solve again before following it.
                        continue;
                    }
                    return Err(origin(bad(
                        candidate,
                        format!("requested feature `{name}` is not declared"),
                    )));
                }
                self.selected.insert(key, candidate.clone());
                if new {
                    parents.insert(candidate.clone(), path.clone());
                }
                if new
                    | new_host
                    | demands
                        .entry(candidate.clone())
                        .or_default()
                        .include(names.iter().map(String::as_str), edge.default_features)
                {
                    pending.insert(candidate.clone());
                }
            }
        }
        Ok(())
    }

    fn publish(
        &self,
        lock: &Lock,
        locked: bool,
        chosen: &BTreeMap<EdgeKey, SelectedGit>,
    ) -> Result<()> {
        let mut packages = BTreeMap::new();
        for (path, metadata) in &self.packages {
            let mut package = metadata.lock_record.clone();
            for edge in &metadata.requirements {
                let key = edge.key(path);
                if let Some(candidate) = self.selected.get(&key) {
                    let mut record = edge.lock_edge(self.packages[candidate].lock_record.id());
                    record.patch = chosen.get(&key).and_then(|source| source.patch.clone());
                    package.dependencies.push(record);
                }
            }
            package.dependencies.sort();
            if packages.insert(package.id(), package).is_some() {
                return Err(bad(path, "duplicate canonical package instance"));
            }
        }
        lock.finish(packages, locked)
    }
}
