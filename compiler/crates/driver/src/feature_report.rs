//! Inspect the actual build projection, without source loading or proof checking.

use crate::{
    build_options::{Mode, Options},
    manifest::{self, Member, Resolution},
    package_graph::PackageGraph,
    pipeline::{Failure, Result},
};
use proverb_syntax::configuration::Atom;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::ExitCode;

const HELP: &str = "usage: proverb features [<directory>] [--manifest-path PATH]
       [--workspace | --package NAME] [--lib | --bin NAME]
       [--features NAMES] [--no-default-features] [--locked|--offline|--frozen] [--test] [--json]

Explain which root requests, manifest edges and feature groups enable features.
--test shows the distinct production and test graphs.
";

#[derive(Default, Serialize)]
struct Report {
    contexts: BTreeMap<&'static str, BTreeMap<String, Package>>,
}

#[derive(Default, Serialize)]
struct Package {
    features: BTreeMap<String, BTreeSet<Cause>>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Cause {
    Root {
        default: bool,
    },
    Group {
        name: String,
    },
    Dependency {
        from: String,
        target: String,
        table: String,
        key: String,
        activated_by: Vec<String>,
        default: bool,
    },
    Forwarded {
        from: String,
        group: String,
        target: String,
        table: String,
        key: String,
        activated_by: Vec<String>,
        weak: bool,
    },
}

impl Package {
    fn add(&mut self, feature: &str, cause: Cause) {
        self.features
            .entry(feature.to_owned())
            .or_default()
            .insert(cause);
    }
}

fn collect(roots: &[Options], resolution: &Resolution) -> Result<BTreeMap<String, Package>> {
    let graph = PackageGraph::load(roots, resolution)?;
    let mut by_manifest = BTreeMap::<&Path, Vec<usize>>::new();
    for (index, unit) in graph.units.iter().enumerate() {
        by_manifest.entry(&unit.manifest).or_default().push(index);
    }
    let mut report: BTreeMap<_, Package> = by_manifest
        .keys()
        .map(|path| (path.display().to_string(), Package::default()))
        .collect();
    for (root, unit) in roots.iter().zip(&graph.units) {
        let package = report
            .get_mut(unit.manifest.to_string_lossy().as_ref())
            .unwrap();
        for name in &root.features {
            package.add(name, Cause::Root { default: false });
        }
        if root.default_features && unit.features.declares("default") {
            package.add("default", Cause::Root { default: true });
        }
    }
    for (manifest, indexes) in by_manifest {
        let optional = indexes
            .iter()
            .flat_map(|id| &graph.units[*id].dependencies)
            .filter(|entry| entry.optional)
            .map(|entry| entry.key.as_str())
            .collect();
        let unit = &graph.units[indexes[0]];
        let enabled: Vec<_> = unit
            .configuration
            .enabled
            .iter()
            .filter_map(|option| match option {
                Atom::Value(key, name) if key == "feature" => Some(name.as_str()),
                _ => None,
            })
            .collect();
        let mut activations = BTreeMap::<&str, BTreeSet<&str>>::new();
        for &group in &enabled {
            for key in unit
                .features
                .members(group)
                .iter()
                .filter_map(Member::activation)
            {
                activations.entry(key).or_default().insert(group);
            }
        }
        let package = report.get_mut(manifest.to_string_lossy().as_ref()).unwrap();
        for &group in &enabled {
            for member in unit.features.members(group) {
                if let Some(name) = member.local_name(&unit.features, &optional) {
                    package.add(name, Cause::Group { name: group.into() });
                }
            }
        }
        for id in indexes {
            let unit = &graph.units[id];
            for entry in &unit.dependencies {
                let activated_by: Vec<String> = if entry.optional {
                    let Some(groups) = activations.get(entry.key.as_str()) else {
                        continue;
                    };
                    groups.iter().map(|group| (*group).to_owned()).collect()
                } else {
                    Vec::new()
                };
                let Some(&(target, _)) = graph.edges[id].aliases.get(&entry.alias) else {
                    continue;
                };
                let child = &graph.units[target.0 as usize];
                let package = report
                    .get_mut(child.manifest.to_string_lossy().as_ref())
                    .unwrap();
                for (name, default) in entry
                    .features
                    .iter()
                    .map(|name| (name.as_str(), false))
                    .chain(
                        (entry.default_features && child.features.declares("default"))
                            .then_some(("default", true)),
                    )
                {
                    package.add(
                        name,
                        Cause::Dependency {
                            from: manifest.display().to_string(),
                            target: unit.name.clone(),
                            table: entry.table.clone(),
                            key: entry.key.clone(),
                            activated_by: activated_by.clone(),
                            default,
                        },
                    );
                }
                for &group in &enabled {
                    for member in unit.features.members(group) {
                        if let Member::Forward { key, feature, weak } = member
                            && key == &entry.key
                        {
                            package.add(
                                feature,
                                Cause::Forwarded {
                                    from: manifest.display().to_string(),
                                    group: group.into(),
                                    target: unit.name.clone(),
                                    table: entry.table.clone(),
                                    key: key.clone(),
                                    activated_by: activated_by.clone(),
                                    weak: *weak,
                                },
                            );
                        }
                    }
                }
            }
        }
    }
    Ok(report)
}

fn inspect(options: &Options, tests: bool) -> Result<Report> {
    let resolution = Resolution::load(options)?.ok_or_else(|| {
        Failure::new(
            903,
            "feature inspection needs Proverb.toml",
            "Select a manifest package.",
        )
    })?;
    let roots = resolution.select_packages(options)?;
    let mut report = Report::default();
    if tests {
        let mut production = Vec::new();
        let mut test = Vec::new();
        for root in &roots {
            let (_, normal, tests) = manifest::test_targets(root)?;
            production.extend(normal);
            test.extend(tests);
        }
        if production.is_empty() && test.is_empty() {
            return Err(Failure::new(
                903,
                "no matching test targets in the selected packages",
                "Check the package and target selectors.",
            ));
        }
        if !production.is_empty() {
            report
                .contexts
                .insert("production", collect(&production, &resolution)?);
        }
        if !test.is_empty() {
            report.contexts.insert("test", collect(&test, &resolution)?);
        }
    } else {
        report
            .contexts
            .insert("production", collect(&roots, &resolution)?);
    }
    Ok(report)
}

fn print_text(report: Report) {
    for (context, packages) in report.contexts {
        println!("{context}");
        for (manifest, package) in packages {
            println!("  {manifest}");
            for (feature, causes) in package.features {
                println!("    {feature}");
                for cause in causes {
                    match cause {
                        Cause::Root { default: true } => println!("      selected root defaults"),
                        Cause::Root { default: false } => {
                            println!("      selected root --features")
                        }
                        Cause::Group { name } => println!("      local group {name}"),
                        Cause::Dependency {
                            from,
                            target,
                            table,
                            key,
                            activated_by,
                            default,
                        } => {
                            let request = if default { "defaults" } else { "features" };
                            println!("      {request} of {table}.{key} for {target} in {from}");
                            print_activation(&activated_by);
                        }
                        Cause::Forwarded {
                            from,
                            group,
                            target,
                            table,
                            key,
                            activated_by,
                            weak,
                        } => {
                            let operator = if weak { "?/" } else { "/" };
                            println!(
                                "      group {group} forwards {key}{operator}{feature} via {table}.{key} for {target} in {}",
                                from
                            );
                            print_activation(&activated_by);
                        }
                    }
                }
            }
        }
    }
}

fn print_activation(groups: &[String]) {
    if !groups.is_empty() {
        println!("        optional edge activated by {}", groups.join(", "));
    }
}

pub fn command(args: &[String]) -> ExitCode {
    if args.iter().any(|arg| arg == "--help" || arg == "-h") {
        print!("{HELP}");
        return ExitCode::SUCCESS;
    }
    let tests = args.iter().any(|arg| arg == "--test");
    let args: Vec<_> = args
        .iter()
        .filter(|arg| *arg != "--test")
        .cloned()
        .collect();
    let options = match Options::parse(Mode::Check, &args) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("error: {error}\n\n{HELP}");
            return ExitCode::from(2);
        }
    };
    match inspect(&options, tests) {
        Ok(report) => {
            if options.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).expect("feature report serializes")
                );
            } else {
                print_text(report);
            }
            ExitCode::SUCCESS
        }
        Err(error) => {
            crate::pipeline::render_failure(&error, &options);
            ExitCode::FAILURE
        }
    }
}
