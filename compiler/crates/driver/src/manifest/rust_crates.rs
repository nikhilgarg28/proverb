//! Rust crates that manifests list (RFC 0228, `rust.package`, `rust.resolve`).
//!
//! Each table of dependencies may hold a table `rust`, whose entries are
//! written as in Cargo's own `[dependencies]`. Cargo resolves them, once for
//! every package of the program: the compiler writes a cargo workspace with
//! one member for each scope and asks for its metadata.

use super::{Workspace, bad, lockfile, table};
use crate::pipeline::{Failure, Result};
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::{fs, io::ErrorKind};
use toml::{Table, Value};

/// The key that is a table of Rust crates, and so no Proverb dependency.
pub const KEY: &str = "rust";
/// The one version of Rust that this release of Proverb uses.
pub const VERSION: &str = "1.101.0";
const LOCK: &str = "Proverb.rust.lock";

/// One entry, with its place in the manifest.
#[derive(Clone, PartialEq)]
pub struct Entry {
    /// The crate that it's for, as `bin."tool"`, or nothing for a whole package.
    owner: String,
    platform: Option<String>,
    development: bool,
    key: String,
    /// As Cargo reads it, with an absolute `path`.
    value: Table,
}

/// The table that holds an entry.
pub struct Place<'a> {
    pub owner: &'a str,
    pub platform: Option<&'a str>,
    pub development: bool,
}

/// The entries of one `rust` table.
pub fn read(
    value: &Value,
    place: &Place<'_>,
    workspace: Option<&Workspace>,
    path: &Path,
) -> Result<Vec<Entry>> {
    let crates = value.as_table().ok_or_else(|| {
        bad(
            path,
            "`rust` in a table of dependencies is a table of Rust crates, such as \
             `[dependencies.rust]`",
        )
    })?;
    crates
        .iter()
        .map(|(key, value)| {
            let mut value = entry(key, value, path)?;
            let mut directory = path;
            if let Some(inherits) = value.remove("workspace") {
                if inherits != Value::Boolean(true) {
                    return Err(bad(
                        path,
                        "`dependency.workspace` must be true when specified",
                    ));
                }
                let root = workspace
                    .ok_or_else(|| bad(path, "dependency inheritance needs a workspace"))?;
                value = inherit(key, value, root, path)?;
                directory = &root.manifest;
            }
            if value.contains_key("optional") {
                return Err(bad(
                    path,
                    format!("the package compiler does not support `optional` on the Rust crate `{key}` yet"),
                ));
            }
            if let Some(source) = value.get_mut("path") {
                let folder = source
                    .as_str()
                    .filter(|folder| !Path::new(folder).is_absolute())
                    .ok_or_else(|| {
                        bad(
                            path,
                            format!("the `path` of the Rust crate `{key}` must be relative to its manifest"),
                        )
                    })?;
                let folder = directory
                    .parent()
                    .expect("absolute manifest has a parent")
                    .join(folder);
                let folder = folder.canonicalize().map_err(|error| {
                    bad(path, format!("the Rust crate `{key}`: {}: {error}", folder.display()))
                })?;
                let folder = folder
                    .to_str()
                    .ok_or_else(|| bad(path, "the path of a Rust crate must be Unicode"))?;
                *source = Value::String(folder.into());
            }
            Ok(Entry {
                owner: place.owner.trim_end_matches('.').into(),
                platform: place.platform.map(str::to_owned),
                development: place.development,
                key: key.clone(),
                value,
            })
        })
        .collect()
}

fn entry(key: &str, value: &Value, path: &Path) -> Result<Table> {
    match value {
        Value::String(version) => Ok(Table::from_iter([(
            "version".into(),
            Value::String(version.clone()),
        )])),
        Value::Table(table) => Ok(table.clone()),
        _ => Err(bad(
            path,
            format!("the Rust crate `{key}` needs a version or a table, as in Cargo.toml"),
        )),
    }
}

/// An entry with `workspace = true` adds its features to the workspace's entry.
fn inherit(key: &str, local: Table, workspace: &Workspace, path: &Path) -> Result<Table> {
    let shared = table(&workspace.data, "dependencies", &workspace.manifest)?
        .and_then(|table| table.get(KEY))
        .and_then(|crates| crates.get(key))
        .ok_or_else(|| bad(path, format!("workspace Rust crate `{key}` is not defined")))?;
    let mut shared = entry(key, shared, &workspace.manifest)?;
    for (field, value) in local {
        if field != "features" {
            return Err(bad(
                path,
                format!("an inherited Rust crate may only add `features`, not `{field}`"),
            ));
        }
        let mut all = value.as_array().cloned().unwrap_or_default();
        if let Some(Value::Array(first)) = shared.get("features") {
            all.splice(0..0, first.iter().cloned());
        }
        shared.insert(field, Value::Array(all));
    }
    Ok(shared)
}

/// What one Proverb package lists.
pub struct Package<'a> {
    pub manifest: &'a Path,
    pub name: &'a str,
    /// Tells packages of one name apart, and is the same on every computer.
    pub id: String,
    pub entries: &'a [Entry],
}

pub struct Request<'a> {
    /// The manifest beside which the lock file is.
    pub root: &'a Path,
    pub state_root: &'a Path,
    pub cache_root: &'a Path,
    pub locked: bool,
    pub offline: bool,
    pub refresh: bool,
}

/// Let Cargo choose the versions, and keep its lock file. Gives the lock
/// file's path, or nothing if no package lists a Rust crate.
pub fn resolve(packages: &[Package<'_>], request: &Request<'_>) -> Result<Option<PathBuf>> {
    if packages.iter().all(|package| package.entries.is_empty()) {
        return Ok(None);
    }
    let (toolchain, host) = toolchain(request.root)?;
    let cargo = toolchain.join("bin/cargo");
    let folder = request.cache_root.join("rust");
    let members = write_workspace(packages, &folder)?;

    let kept = request.state_root.join(LOCK);
    let before = match fs::read(&kept) {
        Ok(text) => Some(text),
        Err(error) if error.kind() == ErrorKind::NotFound && !request.locked => None,
        Err(error) if error.kind() == ErrorKind::NotFound => {
            return Err(bad(&kept, format!("--locked needs an existing {LOCK}")));
        }
        Err(error) => return Err(Failure::io(&kept, error)),
    };
    let working = folder.join("Cargo.lock");
    match &before {
        Some(text) if !request.refresh => write(&working, text)?,
        _ => match fs::remove_file(&working) {
            Err(error) if error.kind() != ErrorKind::NotFound => {
                return Err(Failure::io(&working, error));
            }
            _ => {}
        },
    }

    let mut command = Command::new(&cargo);
    command
        // Without a platform, Cargo downloads the crates of every platform.
        // The lock file has them all in either case.
        .args([
            "metadata",
            "--format-version",
            "1",
            "--filter-platform",
            &host,
        ])
        .current_dir(&folder)
        .env("RUSTC", cargo.with_file_name("rustc"));
    for name in [
        "RUSTUP_TOOLCHAIN",
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
    ] {
        command.env_remove(name);
    }
    for (flag, on) in [("--locked", request.locked), ("--offline", request.offline)] {
        if on {
            command.arg(flag);
        }
    }
    let output = command
        .output()
        .map_err(|error| Failure::io(&cargo, error))?;
    if !output.status.success() {
        let mut failure = bad(
            request.root,
            if request.locked {
                format!(
                    "Cargo cannot resolve the Rust crates with this {LOCK}, and --locked forbids a change"
                )
            } else {
                "Cargo cannot resolve the Rust crates of this program".into()
            },
        );
        failure.help = String::from_utf8_lossy(&output.stderr).trim().into();
        return Err(failure);
    }
    let metadata: Json = serde_json::from_slice(&output.stdout)
        .map_err(|error| Failure::io(&cargo, format!("unreadable metadata: {error}")))?;
    check(&metadata, &members)?;

    let after = fs::read(&working).map_err(|error| Failure::io(&working, error))?;
    if before.as_ref() != Some(&after) {
        lockfile::write_atomic(&kept, &after).map_err(|error| Failure::io(&kept, error))?;
    }
    Ok(Some(kept))
}

/// The folder of Proverb's own Rust, and the platform that it runs on.
fn toolchain(root: &Path) -> Result<(PathBuf, String)> {
    let missing = |found: String| {
        let mut failure = bad(
            root,
            format!("this program uses Rust crates, which need Rust {VERSION}{found}"),
        );
        failure.help = format!(
            "Proverb can't download it yet. Set PROVERB_RUST to the folder of an installed Rust \
             {VERSION}, which `rustc --print sysroot` prints."
        );
        failure
    };
    let folder =
        PathBuf::from(std::env::var_os("PROVERB_RUST").ok_or_else(|| missing(String::new()))?);
    let rustc = folder.join("bin/rustc");
    let output = Command::new(&rustc)
        .arg("-vV")
        .output()
        .map_err(|error| missing(format!(", and {} doesn't run: {error}", rustc.display())))?;
    let said = String::from_utf8_lossy(&output.stdout);
    match said.split(' ').nth(1) {
        Some(VERSION) => {
            let host = said.lines().find_map(|line| line.strip_prefix("host: "));
            Ok((folder, host.unwrap_or_default().into()))
        }
        _ => Err(missing(format!(
            ", and PROVERB_RUST has {:?}",
            said.lines().next().unwrap_or_default()
        ))),
    }
}

/// A member of the generated workspace, and the manifest it stands for.
struct Member<'a> {
    name: String,
    manifest: &'a Path,
    entries: Vec<&'a Entry>,
}

/// One member for each package, and one for each of its crates that lists more.
fn write_workspace<'a>(packages: &[Package<'a>], folder: &Path) -> Result<Vec<Member<'a>>> {
    let mut members = Vec::new();
    let mut names = BTreeSet::new();
    for package in packages {
        let mut owners: BTreeMap<&str, Vec<&Entry>> = BTreeMap::new();
        for entry in package.entries {
            owners.entry(&entry.owner).or_default().push(entry);
        }
        for (owner, entries) in owners {
            let mut name = format!("proverb-{}", package.name);
            if !owner.is_empty() {
                write!(name, "-{owner}").unwrap();
            }
            name.retain(|c| c != '"');
            let mut name = name.replace(|c: char| !c.is_ascii_alphanumeric() && c != '_', "-");
            if !names.insert(name.clone()) {
                let id = proverb_package::sha256(format!("{}\0{owner}", package.id).as_bytes());
                write!(name, "-{}", &id[..12]).unwrap();
                names.insert(name.clone());
            }
            members.push(Member {
                name,
                manifest: package.manifest,
                entries,
            });
        }
    }
    // Resolver 3 avoids versions that need a newer Rust than `rust-version`.
    let list = members.iter().map(|member| member.name.clone().into());
    let workspace = Table::from_iter([
        ("members".to_string(), Value::Array(list.collect())),
        ("resolver".to_string(), "3".into()),
    ]);
    let root = Table::from_iter([("workspace".to_string(), Value::Table(workspace))]);
    write(&folder.join("Cargo.toml"), root.to_string().as_bytes())?;
    for member in &members {
        let folder = folder.join(&member.name);
        write(
            &folder.join("Cargo.toml"),
            manifest(member).to_string().as_bytes(),
        )?;
        write(&folder.join("src/lib.rs"), b"")?;
    }
    Ok(members)
}

fn manifest(member: &Member<'_>) -> Table {
    let mut out = Table::new();
    let package = [
        ("name", member.name.as_str()),
        ("version", "0.0.0"),
        ("edition", "2024"),
        ("rust-version", VERSION),
    ];
    let package = package.map(|(key, value)| (key.to_string(), value.into()));
    out.insert("package".into(), Value::Table(Table::from_iter(package)));
    for entry in &member.entries {
        let mut at = &mut out;
        let kind = if entry.development {
            "dev-dependencies"
        } else {
            "dependencies"
        };
        let platform = entry.platform.iter().flat_map(|p| ["target", p.as_str()]);
        for part in platform.chain([kind]) {
            at = at
                .entry(part)
                .or_insert_with(|| Value::Table(Table::new()))
                .as_table_mut()
                .expect("only tables are inserted");
        }
        at.insert(entry.key.clone(), Value::Table(entry.value.clone()));
    }
    out
}

/// Every listed crate has a library, and works with this version of Rust.
fn check(metadata: &Json, members: &[Member<'_>]) -> Result<()> {
    let packages: BTreeMap<&str, &Json> = list(&metadata["packages"])
        .map(|package| (text(&package["id"]), package))
        .collect();
    let edges: BTreeMap<&str, &Json> = list(&metadata["resolve"]["nodes"])
        .map(|node| (text(&node["id"]), node))
        .collect();
    let dependencies = |id: &str| {
        edges
            .get(id)
            .into_iter()
            .flat_map(|node| list(&node["deps"]).map(|dep| text(&dep["pkg"])))
            .collect::<Vec<_>>()
    };
    let ours = semver::Version::parse(VERSION).expect("a constant version");
    for member in members {
        let Some((id, _)) = packages
            .iter()
            .find(|(_, package)| package["name"] == *member.name)
        else {
            return Err(bad(
                member.manifest,
                format!("Cargo's metadata has no package `{}`", member.name),
            ));
        };
        for entry in &member.entries {
            let wanted = entry.value.get("package").and_then(Value::as_str);
            let wanted = wanted.unwrap_or(&entry.key);
            let Some(found) = dependencies(id)
                .into_iter()
                .find(|id| text(&packages[id]["name"]) == wanted)
            else {
                if entry.platform.is_some() {
                    continue; // it may be for another platform than this one
                }
                return Err(bad(
                    member.manifest,
                    format!("the Rust crate `{}` has no library", entry.key),
                ));
            };
            let macros = list(&packages[found]["targets"])
                .any(|target| list(&target["kind"]).any(|kind| kind == "proc-macro"));
            if macros {
                return Err(bad(
                    member.manifest,
                    format!(
                        "the Rust crate `{}` has only macros, which Proverb code can't call",
                        entry.key
                    ),
                ));
            }
            let mut reached = BTreeSet::from([found]);
            let mut pending = vec![found];
            while let Some(id) = pending.pop() {
                let package = packages[id];
                if let Some(needs) = package["rust_version"].as_str()
                    && newer(needs, &ours)
                {
                    let through = if id == found {
                        String::new()
                    } else {
                        format!(" through `{}`", text(&package["name"]))
                    };
                    return Err(bad(
                        member.manifest,
                        format!(
                            "the Rust crate `{}` needs Rust {needs}{through}, and this release of \
                             Proverb uses {VERSION}",
                            entry.key
                        ),
                    ));
                }
                pending.extend(dependencies(id).into_iter().filter(|id| reached.insert(id)));
            }
        }
    }
    Ok(())
}

/// Whether `needs`, such as `1.85`, is a newer version than ours.
fn newer(needs: &str, ours: &semver::Version) -> bool {
    let mut parts = needs.split('.').map(|part| part.parse::<u64>().ok());
    let mut next = || parts.next().flatten().unwrap_or(0);
    (next(), next(), next()) > (ours.major, ours.minor, ours.patch)
}

fn list(value: &Json) -> impl Iterator<Item = &Json> {
    value.as_array().into_iter().flatten()
}

fn text(value: &Json) -> &str {
    value.as_str().unwrap_or_default()
}

/// Leaves a file alone that has the text already, so that Cargo sees no change.
fn write(path: &Path, bytes: &[u8]) -> Result<()> {
    if fs::read(path).is_ok_and(|old| old == bytes) {
        return Ok(());
    }
    let folder = path.parent().expect("a file in the build directory");
    fs::create_dir_all(folder).map_err(|error| Failure::io(folder, error))?;
    fs::write(path, bytes).map_err(|error| Failure::io(path, error))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn this_repository_builds_with_the_version_that_programs_get() {
        let pinned = include_str!("../../../../../rust-toolchain.toml");
        assert!(pinned.contains(&format!("channel = \"{VERSION}\"")));
    }

    #[test]
    fn versions_compare_by_number() {
        let ours = semver::Version::new(1, 101, 0);
        for (needs, is) in [
            ("1.85", false),
            ("1.101", false),
            ("1.101.1", true),
            ("1.102", true),
            ("2", true),
        ] {
            assert_eq!(newer(needs, &ours), is, "{needs}");
        }
    }
}
