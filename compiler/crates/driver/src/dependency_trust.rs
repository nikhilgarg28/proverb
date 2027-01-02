//! Check explicit approvals against the cfg-selected crate graph.

use crate::manifest::Resolution;
use crate::package_graph::Reachable;
use crate::pipeline::{Failure, Result};
use proverb_resolve::organization::FileInput;
use proverb_syntax::Kind;
use std::collections::VecDeque;
use std::path::PathBuf;

#[derive(Clone)]
pub struct Declaration {
    /// `function` or `struct`
    kind: &'static str,
    name: String,
    file: PathBuf,
}

impl Declaration {
    /// Rust requires approval even when no item was imported.
    pub fn rust(unit: &crate::manifest::Selected) -> Option<Self> {
        let name = unit
            .rust
            .iter()
            .find(|name| *name != "std")
            .or_else(|| unit.rust.first())?;
        Some(Self {
            kind: "Rust dependency",
            name: name.clone(),
            file: unit.manifest.clone(),
        })
    }

    /// The first one in a file.
    pub fn of(file: &FileInput) -> Option<Self> {
        file.parsed.tree.all().find_map(|node| {
            let kind = match node.kind() {
                Kind::FnItem => "function",
                Kind::StructItem => "struct",
                _ => return None,
            };
            node.child(Kind::TrustedNote)?;
            Some(Self {
                kind,
                name: node.child(Kind::Ident)?.text(&file.text).into(),
                file: file.module.physical_path.clone(),
            })
        })
    }
}

pub fn check(
    graph: &Reachable<'_>,
    resolution: &Resolution,
    declarations: &[Option<Declaration>],
) -> Result<()> {
    let mut queue = VecDeque::new();
    let mut next: Vec<_> = declarations
        .iter()
        .enumerate()
        .map(|(id, declaration)| {
            declaration.as_ref().map(|_| {
                queue.push_back(id);
                id
            })
        })
        .collect();
    if queue.is_empty() {
        return Ok(());
    }

    // Each discovered crate points one step closer to a trusted declaration.
    // Propagate through own-library edges too, but only explicit edges can
    // carry an approval.
    let mut parents = vec![Vec::new(); graph.units.len()];
    for (id, edges) in graph.edges.iter().enumerate() {
        for (target, _) in edges.aliases.values() {
            parents[target.0 as usize].push(id);
        }
    }
    while let Some(child) = queue.pop_front() {
        for &parent in &parents[child] {
            if next[parent].is_none() {
                next[parent] = Some(child);
                queue.push_back(parent);
            }
        }
    }

    for (id, from) in graph.units.iter().enumerate() {
        if next[id].is_none() {
            continue;
        }
        for edge in graph.declarations(id) {
            let (target, _) = graph.edges[id].aliases[&edge.alias];
            let target = target.0 as usize;
            if next[target].is_none() {
                continue;
            }
            let selected = graph.units[target];
            let version = resolution.version(&selected.manifest);
            let requirement = edge.trusted.as_deref();
            let approved = requirement.zip(version).is_some_and(|(need, found)| {
                let requirement = semver::VersionReq::parse(need)
                    .expect("manifest validated the trust requirement");
                let version = semver::Version::parse(found)
                    .expect("manifest resolution validated the selected version");
                requirement.matches(&version)
            });
            if approved {
                continue;
            }
            let mut path: Vec<_> = path_from_root(graph, id)
                .into_iter()
                .map(|id| graph.units[id].name.as_str())
                .collect();
            let mut at = target;
            let declaration = loop {
                path.push(&graph.units[at].name);
                if let Some(declaration) = &declarations[at] {
                    break declaration;
                }
                at = next[at].expect("a reachable declaration has a trust path");
            };
            let owner = format!("[{}].{}", edge.table, edge.key);
            let fix = match version {
                Some(version) => format!(
                    "Review the assumptions before writing trusted = \"={version}\" or an explicit version range on `{owner}`."
                ),
                None => format!(
                    "Declare a package version in {} and review its assumptions before approving it on `{owner}`.",
                    selected.manifest.display()
                ),
            };
            let reason = match (requirement, version) {
                (_, None) => "resolves to a package with no version".into(),
                (None, Some(version)) => {
                    format!("needs a `trusted` approval for version {version}")
                }
                (Some(requirement), Some(version)) => {
                    format!(
                        "has `trusted = {requirement:?}`, which does not cover resolved version {version}"
                    )
                }
            };
            let mut error = Failure::new(
                905,
                format!(
                    "dependency `{owner}` {reason}\n  = trust path: {} (trusted {} `{}` in {})",
                    path.join(" -> "),
                    declaration.kind,
                    declaration.name,
                    declaration.file.display()
                ),
                fix,
            );
            error.file = Some(from.manifest.clone());
            return Err(error);
        }
    }
    Ok(())
}

fn path_from_root(graph: &Reachable<'_>, target: usize) -> Vec<usize> {
    let mut parent = vec![None; graph.units.len()];
    parent[0] = Some(0);
    let mut queue = VecDeque::from([0]);
    while let Some(id) = queue.pop_front() {
        if id == target {
            break;
        }
        for (child, _) in graph.edges[id].aliases.values() {
            let child = child.0 as usize;
            if parent[child].is_none() {
                parent[child] = Some(id);
                queue.push_back(child);
            }
        }
    }
    let mut path = vec![target];
    let mut id = target;
    while id != 0 {
        id = parent[id].expect("the crate is reachable from this root");
        path.push(id);
    }
    path.reverse();
    path
}
