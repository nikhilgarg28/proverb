//! Selected local package graph over canonical manifest locations.

use crate::{
    build_options::{Mode, Options},
    manifest::{self, Selected},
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
        graph.insert(root, options, &mut BTreeMap::new())?;
        Ok(graph)
    }

    fn insert(
        &mut self,
        unit: Selected,
        options: &Options,
        visited: &mut BTreeMap<(PathBuf, bool), Visit>,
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
        let mut reqs: Vec<_> = unit
            .dependencies
            .iter()
            .map(|d| (Some(d.key.clone()), d.path.clone(), d.cfg.clone(), d.public))
            .collect();
        if unit.own_library {
            reqs.insert(0, (None, key.0.clone(), options.cfg.clone(), true));
        }

        let mut edges = CrateEdges {
            library: unit.library && !unit.test_build,
            aliases: BTreeMap::new(),
        };
        self.units.push(unit);
        self.edges.push(CrateEdges::default());
        let mut own_alias = None;
        for (key, path, cfg, public) in reqs {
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
            let alias = match key {
                Some(key) => {
                    if own_alias.as_ref() == Some(&key) {
                        return Err(Failure::io(
                            &path,
                            format!("dependency `{key}` collides with the own-library alias"),
                        ));
                    }
                    key
                }
                None => {
                    own_alias = Some(target.name.clone());
                    target.name.clone()
                }
            };
            let child = PackageId(self.insert(target, &dependency, visited)? as u32);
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
