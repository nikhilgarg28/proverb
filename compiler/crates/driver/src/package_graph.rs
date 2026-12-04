//! Selected local package graph over canonical manifest locations.

use crate::{
    build_options::{Mode, Options},
    manifest::{self, FeatureDemand, LocalDependency, Selected},
    pipeline::{Failure, Result},
};
use proverb_resolve::{CrateEdges, PackageId};
use std::collections::BTreeMap;
use std::path::PathBuf;

pub struct PackageGraph {
    pub units: Vec<Selected>,
    pub edges: Vec<CrateEdges>,
}

enum Visit {
    Active,
    Done(usize),
}

impl PackageGraph {
    pub fn load(root: Selected, options: &Options) -> Result<Self> {
        let mut graph = Self {
            units: vec![],
            edges: vec![],
        };
        let mut demand = FeatureDemand::default();
        demand.include(&options.features, options.default_features);
        let mut demands = BTreeMap::from([(root.manifest.clone(), demand)]);
        graph.insert(root, options, &mut BTreeMap::new(), &mut demands)?;
        // Features use a package-wide union. Keep it separate from exact cfg
        // while checking graph edges, then apply it to each crate before parsing.
        for unit in &mut graph.units {
            unit.features.configure(
                &demands[&unit.manifest],
                &mut unit.configuration,
                &unit.manifest,
            )?;
        }
        Ok(graph)
    }

    fn insert(
        &mut self,
        mut unit: Selected,
        options: &Options,
        visited: &mut BTreeMap<(PathBuf, bool), Visit>,
        demands: &mut BTreeMap<PathBuf, FeatureDemand>,
    ) -> Result<usize> {
        let key = (unit.manifest.clone(), unit.library);
        match visited.get(&key) {
            Some(Visit::Active) => {
                return Err(Failure::io(&key.0, "cycle in selected crate dependencies"));
            }
            Some(Visit::Done(id)) => {
                if self.units[*id].configuration.enabled != unit.configuration.enabled {
                    return Err(Failure::io(
                        &key.0,
                        "conflicting exact cfg selections for one package instance",
                    ));
                }
                return Ok(*id);
            }
            None => {}
        }
        let id = self.units.len();
        visited.insert(key.clone(), Visit::Active);
        let dependencies = std::mem::take(&mut unit.dependencies);
        let own_library = unit.own_library.then(|| LocalDependency {
            key: String::new(),
            path: key.0.clone(),
            cfg: options.cfg.clone(),
            public: true,
            features: vec![],
            default_features: false,
        });
        let reqs = own_library
            .into_iter()
            .map(|entry| (entry, true))
            .chain(dependencies.into_iter().map(|entry| (entry, false)));

        let mut edges = CrateEdges {
            library: unit.library && !unit.test_build,
            aliases: BTreeMap::new(),
        };
        self.units.push(unit);
        self.edges.push(CrateEdges::default());
        let mut own_alias = None;
        for (entry, same_package) in reqs {
            let LocalDependency {
                key,
                path,
                cfg,
                public,
                features,
                default_features,
            } = entry;
            let mut dependency = options.clone();
            dependency.mode = Mode::Check;
            dependency.test_build = false;
            dependency.executable_check = false;
            dependency.manifest = Some(path.clone());
            dependency.paths.clear();
            dependency.lib = true;
            dependency.bin = None;
            dependency.integration = None;
            dependency.cfg = cfg;
            let target = manifest::select(&dependency)?
                .ok_or_else(|| Failure::io(&path, "dependency did not select a library"))?;
            let alias = if same_package {
                own_alias = Some(target.name.clone());
                target.name.clone()
            } else {
                if own_alias.as_ref() == Some(&key) {
                    return Err(Failure::io(
                        &path,
                        format!("dependency `{key}` collides with the own-library alias"),
                    ));
                }
                key
            };
            demands
                .entry(target.manifest.clone())
                .or_default()
                .include(&features, default_features);
            let child = PackageId(self.insert(target, &dependency, visited, demands)? as u32);
            match edges.aliases.entry(alias) {
                std::collections::btree_map::Entry::Vacant(slot) => {
                    slot.insert((child, public));
                }
                std::collections::btree_map::Entry::Occupied(mut slot) => {
                    let (prior, prior_public) = slot.get_mut();
                    if *prior != child {
                        return Err(Failure::io(
                            &path,
                            "one dependency alias selects different instances",
                        ));
                    }
                    *prior_public |= public;
                }
            }
        }
        self.edges[id] = edges;
        visited.insert(key, Visit::Done(id));
        Ok(id)
    }
}
