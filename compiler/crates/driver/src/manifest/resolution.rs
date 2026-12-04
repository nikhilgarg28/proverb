//! Local metadata closure. Build selection independently projects active edges.

use super::{
    FeatureDemand, Features, LocalDependency, RequirementScope, Workspace, bad, boolean, build_cfg,
    dependencies, discover, feature_dependency_keys, package_fields, read, string, table, targets,
    unsupported_target_fields,
};
use crate::build_options::Options;
use crate::pipeline::{Failure, Result};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub struct Resolution {
    pub inputs: BTreeSet<PathBuf>,
    pub cache_root: PathBuf,
    entry: PathBuf,
    members: BTreeMap<PathBuf, Member>,
    defaults: BTreeSet<PathBuf>,
    workspace_root: bool,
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

struct Metadata {
    member: Member,
    workspace: Option<PathBuf>,
    requirements: Vec<LocalDependency>,
}

impl Metadata {
    fn load(path: &Path, options: &Options, root: bool) -> Result<Self> {
        let (path, manifest) = read(path)?;
        let (workspace, package) = package_fields(&manifest, &path)?;
        let name = string(&package, "name", &path)?.expect("validated package name");
        let lib = table(&manifest, "lib", &path)?;
        if let Some(lib) = lib {
            unsupported_target_fields(lib, &path)?;
        }
        let has_library = lib.is_some()
            || boolean(&package, "autolib", &path)?
                && path.with_file_name("src").join("lib.prvb").is_file();
        let (bin_paths, binaries) = targets(&manifest, &package, name, &path, false)?;
        let (test_paths, tests) = targets(&manifest, &package, name, &path, true)?;
        let crate_tables = binaries.values().copied().chain(tests.values().copied());
        let keys = feature_dependency_keys(
            &manifest,
            lib.into_iter().chain(crate_tables.clone()),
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
            lib,
            &configuration,
            &path,
            scope,
            workspace.as_ref(),
        )?;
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
        Ok(Self {
            member: Member {
                name: name.into(),
                features,
                has_library,
                binaries: bin_paths.into_keys().collect(),
                tests: test_paths.into_keys().collect(),
            },
            workspace: workspace.map(|w| w.manifest),
            requirements,
        })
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
            Some(package) => Workspace::load(&entry, &manifest, package)?.map(|w| w.manifest),
            None if table(&manifest, "workspace", &entry)?.is_some() => Some(entry.clone()),
            None => {
                return Err(bad(
                    &entry,
                    "select a manifest declaring a package or workspace",
                ));
            }
        };
        let workspace_path = workspace_path.as_deref();
        let mut options = options.clone();
        options.cfg.clear();
        let (roots, mut packages, defaults) = if let Some(path) = workspace_path {
            let (workspace, root_package) = Workspace::read_workspace(path)?;
            let listed = workspace.listed_members(root_package)?;
            let (roots, packages) = Self::members(&workspace, listed, &options)?;
            let defaults = workspace.default_members(&roots, root_package)?;
            (roots, packages, defaults)
        } else {
            let metadata = Metadata::load(&entry, &options, true)?;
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
        let mut inputs = BTreeSet::new();
        inputs.extend(workspace_path.map(Path::to_path_buf));
        let mut demands = BTreeMap::new();
        let mut pending = roots.clone();
        let mut parents: BTreeMap<PathBuf, PathBuf> = BTreeMap::new();
        while let Some(path) = pending.pop_first() {
            let root = roots.contains(&path);
            let metadata = &packages[&path];
            let eligible_optional = metadata
                .requirements
                .iter()
                .filter(|edge| edge.optional)
                .map(|edge| edge.key.as_str())
                .collect();
            let demand = demands
                .entry(path.clone())
                .or_insert_with(FeatureDemand::default);
            let projection =
                metadata
                    .member
                    .features
                    .project(demand, &eligible_optional, root, &path)?;
            let retained: Vec<_> = metadata
                .requirements
                .iter()
                .filter(|edge| {
                    root || !edge.optional || projection.activated.contains(edge.key.as_str())
                })
                .map(|edge| {
                    let forwarded = projection
                        .forwarded
                        .get(edge.key.as_str())
                        .into_iter()
                        .flatten();
                    let features = edge
                        .features
                        .iter()
                        .map(String::as_str)
                        .chain(forwarded.copied())
                        .map(str::to_owned)
                        .collect::<Vec<_>>();
                    (
                        edge.path.clone(),
                        edge.key.clone(),
                        features,
                        edge.default_features,
                    )
                })
                .collect();
            for (candidate, key, names, defaults) in retained {
                let origin = |mut error: Failure| {
                    error.help.push_str(&format!(
                        "\nRequirement `{key}` is declared in {}.",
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
                let new = !packages.contains_key(&candidate);
                if new {
                    let external = Metadata::load(&candidate, &options, false).map_err(&origin)?;
                    if external
                        .workspace
                        .as_deref()
                        .is_some_and(|owner| Some(owner) == workspace_path)
                    {
                        return Err(origin(bad(
                            &candidate,
                            "dependency is not a member of this workspace",
                        )));
                    }
                    packages.insert(candidate.clone(), external);
                    pending.insert(candidate.clone());
                }
                let target = &packages[&candidate];
                if !target.member.has_library {
                    return Err(origin(bad(&candidate, "dependency has no library target")));
                }
                for name in &names {
                    if !target.member.features.declares(name) {
                        return Err(origin(bad(
                            &candidate,
                            format!("requested feature `{name}` is not declared"),
                        )));
                    }
                }
                if new {
                    parents.insert(candidate.clone(), path.clone());
                }
                if demands
                    .entry(candidate.clone())
                    .or_default()
                    .include(names.iter().map(String::as_str), defaults)
                {
                    pending.insert(candidate);
                }
            }
        }
        let mut members = BTreeMap::new();
        for (path, metadata) in packages {
            inputs.insert(path.clone());
            inputs.extend(metadata.workspace);
            if roots.contains(&path) {
                members.insert(path, metadata.member);
            }
        }
        let workspace_root = workspace_path == Some(entry.as_path());
        Ok(Some(Self {
            inputs,
            cache_root: workspace_path
                .unwrap_or(&entry)
                .with_file_name("target")
                .join("proverb-cache"),
            entry,
            members,
            defaults,
            workspace_root,
        }))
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
    ) -> Result<(BTreeSet<PathBuf>, BTreeMap<PathBuf, Metadata>)> {
        let mut packages = BTreeMap::new();
        let mut pending = members.clone();
        while let Some(path) = pending.pop_first() {
            let metadata = Metadata::load(&path, options, true)?;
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
                if edge.path.starts_with(workspace.root())
                    && !workspace.excludes(&edge.path)?
                    && members.insert(edge.path.clone())
                {
                    pending.insert(edge.path.clone());
                }
            }
            packages.insert(path, metadata);
        }
        Ok((members, packages))
    }
}
