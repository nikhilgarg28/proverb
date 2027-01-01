//! Selected local package graph over canonical manifest locations.

use crate::{
    build_options::{Mode, Options},
    manifest::{self, FeatureDemand, Resolution, Selected},
    pipeline::{Failure, Result},
};
use proverb_resolve::{CrateEdges, PackageId};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub struct PackageGraph {
    pub units: Vec<Selected>,
    pub edges: Vec<CrateEdges>,
    active_optional: Vec<BTreeSet<usize>>,
}

pub struct Reachable<'a> {
    pub units: Vec<&'a Selected>,
    pub edges: Vec<CrateEdges>,
    ids: Vec<usize>,
    graph: &'a PackageGraph,
}

impl Reachable<'_> {
    pub fn declarations(&self, id: usize) -> impl Iterator<Item = &manifest::Dependency> {
        let active_optional = &self.graph.active_optional[self.ids[id]];
        self.units[id]
            .dependencies
            .iter()
            .enumerate()
            .filter_map(|(index, entry)| {
                (!entry.optional || active_optional.contains(&index)).then_some(entry)
            })
    }
}

#[derive(Default)]
struct Package {
    units: Vec<usize>,
    library: Option<usize>,
    demand: FeatureDemand,
    enabled: BTreeSet<String>,
}

struct Selection<'a> {
    resolution: &'a Resolution,
    options: &'a Options,
    graph: PackageGraph,
    packages: BTreeMap<PathBuf, Package>,
    pending: BTreeSet<PathBuf>,
}

impl PackageGraph {
    pub fn load(roots: &[Options], resolution: &Resolution) -> Result<Self> {
        let mut selection = Selection {
            resolution,
            options: roots.first().expect("the build context has a root crate"),
            graph: Self {
                units: vec![],
                edges: vec![],
                active_optional: vec![],
            },
            packages: BTreeMap::new(),
            pending: BTreeSet::new(),
        };
        for options in roots {
            let unit = manifest::select(options)?.expect("root has a selected package manifest");
            let manifest = unit.manifest.clone();
            selection.add_unit(unit);
            selection
                .packages
                .get_mut(&manifest)
                .unwrap()
                .demand
                .include(
                    options.features.iter().map(String::as_str),
                    options.default_features,
                );
        }
        // All selected crates are registered first, so a normal library
        // selected by a command can also satisfy another crate's library edge.
        for (id, options) in roots.iter().enumerate() {
            if selection.graph.units[id].own_library {
                selection.add_own_library(id, &options.cfg)?;
            }
        }

        // Both demands and active edges grow monotonically. A package is
        // visited when first reached and again if an incoming request grows.
        while let Some(path) = selection.pending.pop_first() {
            selection.advance(&path)?;
        }
        selection.add_rust()?;
        selection.graph.check_cycles()?;
        for unit in &mut selection.graph.units {
            unit.features.configure(
                &mut unit.configuration,
                &selection.packages[&unit.manifest].enabled,
            );
        }
        Ok(selection.graph)
    }

    /// The reachable graph for one artifact, using the context-wide cfg union.
    pub fn reachable(&self, root: usize) -> Reachable<'_> {
        let mut reached = BTreeSet::from([root]);
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            for (target, _) in self.edges[id].aliases.values() {
                let child = target.0 as usize;
                if reached.insert(child) {
                    pending.push(child);
                }
            }
        }
        reached.remove(&root);
        let ids: Vec<_> = std::iter::once(root).chain(reached).collect();
        let local: BTreeMap<_, _> = ids
            .iter()
            .enumerate()
            .map(|(local, global)| (*global, PackageId(local as u32)))
            .collect();
        let units = ids.iter().map(|id| &self.units[*id]).collect();
        let edges = ids
            .iter()
            .map(|id| {
                let global = &self.edges[*id];
                CrateEdges {
                    library: global.library,
                    aliases: global
                        .aliases
                        .iter()
                        .map(|(alias, (target, public))| {
                            (alias.clone(), (local[&(target.0 as usize)], *public))
                        })
                        .collect(),
                }
            })
            .collect();
        Reachable {
            units,
            edges,
            ids,
            graph: self,
        }
    }

    fn check_cycles(&self) -> Result<()> {
        let mut incoming = vec![0usize; self.units.len()];
        for edges in &self.edges {
            for (target, _) in edges.aliases.values() {
                incoming[target.0 as usize] += 1;
            }
        }
        let mut ready: Vec<_> = (0..self.units.len())
            .filter(|i| incoming[*i] == 0)
            .collect();
        while let Some(source) = ready.pop() {
            for (target, _) in self.edges[source].aliases.values() {
                let count = &mut incoming[target.0 as usize];
                *count -= 1;
                if *count == 0 {
                    ready.push(target.0 as usize);
                }
            }
        }
        if let Some(id) = incoming.iter().position(|count| *count != 0) {
            return Err(Failure::io(
                &self.units[id].manifest,
                "cycle in selected crate dependencies",
            ));
        }
        Ok(())
    }
}

impl Selection<'_> {
    /// Each crate that lists Rust crates has a module `rust` with those: a
    /// package that is made for it, over one for the whole program (`rust.names`).
    fn add_rust(&mut self) -> Result<()> {
        let Some(bridge) = &self.resolution.rust else {
            return Ok(());
        };
        for id in 0..self.graph.units.len() {
            if self.graph.units[id].rust.is_empty() {
                continue;
            }
            let Some(made) = bridge.made()? else {
                return Ok(());
            };
            let view = made.view(&self.graph.units[id].rust)?;
            let all = PackageId(self.library(&made.manifest, &[])? as u32);
            let view = self.library(&view, &[])?;
            let below = &mut self.graph.edges[view].aliases;
            below.insert(crate::rust_bridge::ALL.into(), (all, true));
            let target = (PackageId(view as u32), true);
            let own = &mut self.graph.edges[id].aliases;
            own.insert("rust".into(), target);
            // what the compiler writes for a closure names a trait where it is
            own.insert(crate::rust_bridge::ALL.into(), (all, true));
        }
        Ok(())
    }

    fn add_own_library(&mut self, id: usize, cfg: &[String]) -> Result<()> {
        let manifest = self.graph.units[id].manifest.clone();
        let library = self.library(&manifest, cfg)?;
        let alias = self.graph.units[library].name.clone();
        if let Some(entry) = self.graph.units[id]
            .dependencies
            .iter()
            .find(|entry| entry.alias == alias)
        {
            let mut error = Failure::new(
                903,
                format!(
                    "dependency `{}` conflicts with the automatic library alias `{alias}`",
                    entry.key
                ),
                "Rename the external dependency alias or the library target.",
            );
            error.file = Some(manifest);
            return Err(error);
        }
        self.graph.edges[id]
            .aliases
            .insert(alias, (PackageId(library as u32), true));
        Ok(())
    }

    fn add_unit(&mut self, unit: Selected) -> usize {
        let id = self.graph.units.len();
        let package = self.packages.entry(unit.manifest.clone()).or_default();
        package.units.push(id);
        if unit.library && !unit.test_build {
            package.library = Some(id);
        }
        self.pending.insert(unit.manifest.clone());
        self.graph.edges.push(CrateEdges {
            library: unit.library && !unit.test_build,
            aliases: BTreeMap::new(),
        });
        self.graph.units.push(unit);
        self.graph.active_optional.push(BTreeSet::new());
        id
    }

    fn library(&mut self, path: &Path, cfg: &[String]) -> Result<usize> {
        if let Some(package) = self.packages.get(path) {
            let exact = manifest::exact_requests(cfg, path)?;
            if exact != self.graph.units[package.units[0]].exact {
                return Err(Failure::io(
                    path,
                    "conflicting exact cfg selections for one package instance",
                ));
            }
            if let Some(id) = package.library {
                return Ok(id);
            }
        }
        let mut options = self.options.clone();
        options.mode = Mode::Check;
        options.test_build = false;
        options.executable_check = false;
        options.manifest = Some(path.into());
        options.paths.clear();
        options.lib = true;
        options.bin = None;
        options.integration = None;
        options.cfg = cfg.into();
        let unit = manifest::select_library(&options, self.resolution.snapshot(path))?
            .ok_or_else(|| Failure::io(path, "dependency did not select a library"))?;
        Ok(self.add_unit(unit))
    }

    fn advance(&mut self, path: &Path) -> Result<()> {
        let package = &self.packages[path];
        let units = package.units.clone();
        let catalogue = &self.graph.units[units[0]].features;
        let eligible_optional = units
            .iter()
            .flat_map(|id| &self.graph.units[*id].dependencies)
            .filter(|entry| entry.optional)
            .map(|entry| entry.key.as_str())
            .collect();
        let projection = catalogue.project(&package.demand, &eligible_optional, false, path)?;

        let mut active = Vec::new();
        for id in units {
            for (index, entry) in self.graph.units[id].dependencies.iter().enumerate() {
                if !entry.optional || projection.activated.contains(entry.key.as_str()) {
                    if entry.optional {
                        self.graph.active_optional[id].insert(index);
                    }
                    let forwarded = projection
                        .forwarded
                        .get(entry.key.as_str())
                        .into_iter()
                        .flatten()
                        .map(|name| (*name).to_owned())
                        .collect::<Vec<_>>();
                    active.push((id, entry.clone(), forwarded));
                }
            }
        }
        self.packages
            .get_mut(path)
            .expect("processing a selected package")
            .enabled = projection
            .enabled
            .iter()
            .map(|name| (*name).to_owned())
            .collect();
        for (source, entry, forwarded) in active {
            let dependency = self.resolution.dependency_path(path, &entry)?.to_path_buf();
            let child = self.library(&dependency, &entry.cfg)?;
            let target = PackageId(child as u32);
            let requests = entry.features.iter().chain(&forwarded).map(String::as_str);
            let package = self
                .packages
                .get_mut(&dependency)
                .expect("dependency library was registered");
            if package.demand.include(requests, entry.default_features) {
                self.pending.insert(dependency);
            }

            match self.graph.edges[source].aliases.entry(entry.alias) {
                std::collections::btree_map::Entry::Vacant(slot) => {
                    slot.insert((target, entry.public));
                }
                std::collections::btree_map::Entry::Occupied(mut slot) => {
                    let (prior, public) = slot.get_mut();
                    if *prior != target {
                        return Err(Failure::io(
                            path,
                            "one dependency alias selects different instances",
                        ));
                    }
                    *public |= entry.public;
                }
            }
        }
        Ok(())
    }
}
