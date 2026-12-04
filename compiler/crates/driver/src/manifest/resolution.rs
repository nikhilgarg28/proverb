//! Local metadata closure. Build selection independently projects active edges.

use super::{
    FeatureDemand, Features, LocalDependency, RequirementScope, Selected, Workspace, bad, boolean,
    build_cfg, dependencies, feature_dependency_keys, package_fields, read, string, table, targets,
    unsupported_target_fields,
};
use crate::build_options::Options;
use crate::pipeline::{Failure, Result};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub struct Resolution {
    pub inputs: BTreeSet<PathBuf>,
}

struct Metadata {
    workspace: Option<PathBuf>,
    has_library: bool,
    features: Features,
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
        let (_, binaries) = targets(&manifest, &package, name, &path, false)?;
        let (_, tests) = targets(&manifest, &package, name, &path, true)?;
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
            workspace: workspace.map(|w| w.manifest),
            has_library,
            features,
            requirements,
        })
    }
}

impl Resolution {
    pub fn load(selected: &Selected, options: &Options) -> Result<Self> {
        let mut options = options.clone();
        options.cfg.clear();
        let workspace_path = selected.workspace_manifest.as_deref();
        let (roots, mut packages) = if let Some(path) = workspace_path {
            let (workspace, root_package) = Workspace::read_workspace(path)?;
            let listed = workspace.listed_members(root_package)?;
            Self::members(&workspace, listed, &options)?
        } else {
            let path = selected.manifest.clone();
            let metadata = Metadata::load(&path, &options, true)?;
            (
                BTreeSet::from([path.clone()]),
                BTreeMap::from([(path, metadata)]),
            )
        };
        if !roots.contains(&selected.manifest) {
            return Err(bad(
                &selected.manifest,
                format!(
                    "package is not a member of the enclosing workspace {}",
                    workspace_path
                        .expect("standalone package is a root")
                        .display()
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
            let projection = metadata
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
                if !target.has_library {
                    return Err(origin(bad(&candidate, "dependency has no library target")));
                }
                for name in &names {
                    if !target.features.declares(name) {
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
        for (path, metadata) in packages {
            inputs.insert(path);
            inputs.extend(metadata.workspace);
        }
        Ok(Self { inputs })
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
