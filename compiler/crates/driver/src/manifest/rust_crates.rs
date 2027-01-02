//! Rust crates that manifests list (RFC 0228, `rust.package`, `rust.resolve`).
//!
//! Each table of dependencies may hold a table `rust`, whose entries are
//! written as in Cargo's own `[dependencies]`. Cargo resolves them, once for
//! every package of the program: the compiler writes a cargo workspace with
//! one member for each scope and asks for its metadata.

use super::{Workspace, bad, rust_toolchain, table};
use crate::pipeline::{Failure, Result};
use rust_toolchain::VERSION;
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet, btree_map};
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::{fs, io::ErrorKind};
use toml::{Table, Value};

/// The key that is a table of Rust crates, and so no Proverb dependency.
pub const KEY: &str = "rust";

/// What the bridge needs to know of the Rust crates of a program.
pub struct Crates {
    /// What Cargo's lock file holds, which `Proverb.lock` keeps.
    pub lock: Table,
    /// The folder of the Rust to use, and of what is made for Rust.
    pub toolchain: std::sync::OnceLock<PathBuf>,
    pub folder: PathBuf,
    /// By name in Proverb. An entry is written as in a cargo manifest.
    pub listed: BTreeMap<String, Listed>,
    /// The other crates that these are built from, since their types may cross
    /// too. By a name that no other crate here has, with an entry that names
    /// exactly this version.
    pub found: BTreeMap<String, Table>,
    /// The libraries that use Tokio, Tokio among them.
    pub tokio: BTreeSet<String>,
}

pub struct Listed {
    pub key: String,
    pub value: Table,
    pub version: String,
    /// Cargo's identity of the package.
    package: String,
}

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

impl Entry {
    /// The crate's name in Proverb.
    pub fn name(&self) -> String {
        self.key.replace('-', "_")
    }
}

/// Leave the toolchain switch out of the local manifest checksum too.
/// Prune only the tables made empty by dropping that switch.
pub(super) fn without_std(manifest: &mut Table) {
    fn remove(scope: &mut Table, path: &[&str]) -> bool {
        let Some((key, rest)) = path.split_first() else {
            return scope.remove("std").is_some();
        };
        let Some(child) = scope.get_mut(*key).and_then(Value::as_table_mut) else {
            return false;
        };
        let changed = remove(child, rest);
        if changed && child.is_empty() {
            scope.remove(*key);
        }
        changed
    }
    fn switches(scope: &mut Table) -> bool {
        // Visit both even if the first one has a switch.
        remove(scope, &["dependencies", KEY]) | remove(scope, &["dev-dependencies", KEY])
    }
    fn strip(scope: &mut Table) -> bool {
        let mut changed = switches(scope);
        if let Some(targets) = scope.get_mut("target").and_then(Value::as_table_mut) {
            let before = targets.len();
            targets.retain(|_, target| {
                !target
                    .as_table_mut()
                    .is_some_and(|t| switches(t) && t.is_empty())
            });
            if before > 0 && targets.is_empty() {
                scope.remove("target");
                changed = true;
            }
        }
        changed
    }
    strip(manifest);
    if let Some(lib) = manifest.get_mut("lib").and_then(Value::as_table_mut)
        && strip(lib)
        && lib.is_empty()
    {
        manifest.remove("lib");
    }
    for kind in ["bin", "test"] {
        if let Some(items) = manifest.get_mut(kind).and_then(Value::as_array_mut) {
            for item in items.iter_mut().filter_map(Value::as_table_mut) {
                strip(item);
            }
        }
    }
}

/// The table that holds an entry.
pub struct Place<'a> {
    pub owner: &'a str,
    pub platform: Option<&'a str>,
    pub development: bool,
}

/// The entries of one `rust` table.
pub(super) fn read(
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
            let mut value = if key == "std" {
                if value.as_bool() != Some(true) {
                    return Err(bad(path, "Rust's standard library comes with Rust. Write `std = true` to use it"));
                }
                // Keep the scope like any other entry, but never pass it to Cargo.
                Table::new()
            } else {
                entry(key, value, path)?
            };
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
    /// The manifest of the program's root.
    pub root: &'a Path,
    /// The path of `Proverb.lock`, and what it has of Cargo's.
    pub lock: &'a Path,
    pub before: Option<&'a Table>,
    pub cache_root: &'a Path,
    /// The platform to build for, as rustc names it.
    pub target: &'a str,
    /// Whether no option changes a fact of that platform.
    pub whole_target: bool,
    pub locked: bool,
    pub offline: bool,
    pub refresh: bool,
    /// Whether Cargo's own lock file is newer, since `proverb cargo update` ran.
    pub updated: bool,
}

/// Let Cargo choose the versions. Gives what its lock file holds, which
/// `Proverb.lock` keeps, or nothing if no package lists a Rust crate.
pub fn resolve(packages: &[Package<'_>], request: &Request<'_>) -> Result<Option<Crates>> {
    if packages.iter().all(|package| package.entries.is_empty()) {
        return Ok(None);
    }
    // Resolution visits even unselected tests, targets and workspace members.
    // With only std there are no versions to resolve. Find Rust at build time.
    if packages
        .iter()
        .flat_map(|p| p.entries)
        .all(|entry| entry.key == "std")
    {
        return Ok(Some(Crates {
            lock: Table::new(),
            toolchain: Default::default(),
            folder: request.cache_root.join("rust"),
            listed: BTreeMap::new(),
            found: BTreeMap::new(),
            tokio: BTreeSet::new(),
        }));
    }
    if !request.whole_target {
        return Err(bad(
            request.root,
            "this program uses Rust crates, which need a target that rustc knows. Use --target \
             without --pointer-width or --endian",
        ));
    }
    let (toolchain, _) = rust_toolchain::find(request.root, request.target, request.offline)?;
    let cargo = toolchain.join("bin/cargo");
    let folder = request.cache_root.join("rust");
    let members = write_workspace(packages, &folder)?;

    if request.locked && request.before.is_none() {
        return Err(bad(
            request.lock,
            "Proverb.lock has no Rust crates yet, and --locked forbids a change",
        ));
    }
    let working = folder.join("Cargo.lock");
    match request.before {
        _ if request.updated => {}
        Some(before) if !request.refresh => write(&working, before.to_string().as_bytes())?,
        _ => match fs::remove_file(&working) {
            Err(error) if error.kind() != ErrorKind::NotFound => {
                return Err(Failure::io(&working, error));
            }
            _ => {}
        },
    }

    let mut command = command(&cargo);
    command
        // Without a platform, Cargo downloads the crates of every platform.
        // The lock file has them all in either case.
        .args([
            "metadata",
            "--format-version",
            "1",
            "--filter-platform",
            request.target,
        ])
        .current_dir(&folder);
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
                "Cargo cannot resolve the Rust crates with this Proverb.lock, and --locked forbids a change"
            } else {
                "Cargo cannot resolve the Rust crates of this program"
            },
        );
        failure.help = String::from_utf8_lossy(&output.stderr).trim().into();
        return Err(failure);
    }
    let metadata: Json = serde_json::from_slice(&output.stdout)
        .map_err(|error| Failure::io(&cargo, format!("unreadable metadata: {error}")))?;
    let listed = check(&metadata, &members)?;

    let after = fs::read_to_string(&working).map_err(|error| Failure::io(&working, error))?;
    let lock = after
        .parse()
        .map_err(|error| Failure::io(&working, format!("unreadable lock file: {error}")))?;
    let (found, tokio) = libraries(&metadata, &listed);
    Ok(Some(Crates {
        lock,
        toolchain: toolchain.into(),
        folder,
        listed,
        found,
        tokio,
    }))
}

/// Cargo, with the rustc beside it.
pub fn command(cargo: &Path) -> Command {
    let mut command = Command::new(cargo);
    command.env("RUSTC", cargo.with_file_name("rustc"));
    for name in [
        "RUSTUP_TOOLCHAIN",
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
        "CARGO_TARGET_DIR",
    ] {
        command.env_remove(name);
    }
    command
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
        for entry in package.entries.iter().filter(|e| e.key != "std") {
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
/// Gives them by their names in Proverb.
fn check(metadata: &Json, members: &[Member<'_>]) -> Result<BTreeMap<String, Listed>> {
    let mut listed = BTreeMap::new();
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
            let version = text(&packages[found]["version"]);
            list_one(&mut listed, entry, (found, version), member.manifest)?;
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
    Ok(listed)
}

/// Packages that list a crate under one name share it, with the features that
/// any of them asks for, as Cargo does it.
fn list_one(
    listed: &mut BTreeMap<String, Listed>,
    entry: &Entry,
    (package, version): (&str, &str),
    path: &Path,
) -> Result<()> {
    let new = Listed {
        key: entry.key.clone(),
        value: entry.value.clone(),
        version: version.into(),
        package: package.into(),
    };
    let known = match listed.entry(entry.name()) {
        btree_map::Entry::Vacant(slot) => {
            slot.insert(new);
            return Ok(());
        }
        btree_map::Entry::Occupied(slot) => slot.into_mut(),
    };
    if known.package != new.package {
        return Err(bad(
            path,
            format!(
                "`{}` is another Rust crate, or another version of it, in another package of this \
                 program, which the compiler doesn't support yet",
                entry.key
            ),
        ));
    }
    let features = |of: &Table| {
        let features = of.get("features").and_then(Value::as_array);
        features.cloned().unwrap_or_default()
    };
    let mut all = features(&known.value);
    for feature in features(&new.value) {
        if !all.contains(&feature) {
            all.push(feature);
        }
    }
    known.value.insert("features".into(), all.into());
    if new.value.get("default-features") != Some(&false.into()) {
        known.value.remove("default-features");
    }
    Ok(())
}

/// The libraries below the listed ones, without those that only build
/// scripts, macros or tests use. Also the libraries that use Tokio.
fn libraries(
    metadata: &Json,
    listed: &BTreeMap<String, Listed>,
) -> (BTreeMap<String, Table>, BTreeSet<String>) {
    let nodes: BTreeMap<_, _> = list(&metadata["resolve"]["nodes"])
        .map(|node| (text(&node["id"]), node))
        .collect();
    let mut entries = BTreeMap::new();
    let mut names = BTreeMap::new();
    for package in list(&metadata["packages"]) {
        let library = list(&package["targets"])
            .find(|target| list(&target["kind"]).any(|kind| kind == "lib" || kind == "rlib"));
        let Some(library) = library else { continue };
        let name = text(&library["name"]).replace('-', "_");
        names.insert(text(&package["id"]), name.clone());
        let mut entry = Table::from_iter([
            ("package".to_string(), text(&package["name"]).into()),
            ("default-features".to_string(), false.into()),
        ]);
        let mut set = |key: &str, value: &str| entry.insert(key.into(), value.into());
        match package["source"].as_str() {
            None => {
                let manifest = Path::new(text(&package["manifest_path"]));
                let folder = manifest.parent().unwrap_or(manifest);
                set("path", &folder.to_string_lossy());
            }
            Some(source) => {
                if let Some(git) = source.strip_prefix("git+") {
                    let url = git.split('#').next().unwrap_or(git);
                    let (url, at) = url.split_once('?').unwrap_or((url, ""));
                    set("git", url);
                    if let Some((kind, name)) = at.split_once('=') {
                        set(kind, name);
                    }
                } else {
                    set("version", &format!("={}", text(&package["version"])));
                }
            }
        }
        entries.insert(text(&package["id"]), (name, entry));
    }
    let mut pending: Vec<_> = listed.values().map(|c| c.package.as_str()).collect();
    let mut seen: BTreeSet<_> = pending.iter().copied().collect();
    let mut below = BTreeSet::new();
    while let Some(id) = pending.pop() {
        for dep in nodes.get(id).into_iter().flat_map(|n| list(&n["deps"])) {
            let id = text(&dep["pkg"]);
            let used = list(&dep["dep_kinds"]).any(|kind| kind["kind"].is_null());
            if used && entries.contains_key(id) && seen.insert(id) {
                below.insert(id);
                pending.push(id);
            }
        }
    }
    let mut found = BTreeMap::new();
    for id in below {
        let (name, entry) = &entries[id];
        // Another version may have the name, or a crate that a package lists.
        let free = |name: &String| !listed.contains_key(name) && !found.contains_key(name);
        let numbered = (2..).map(|i| format!("{name}_{i}"));
        let name = std::iter::once(name.clone()).chain(numbered).find(free);
        found.insert(name.expect("one is free"), entry.clone());
    }
    // the packages that depend on Tokio, through others or not
    let mut tokio: BTreeSet<&str> = names
        .iter()
        .filter_map(|(id, name)| (name == "tokio").then_some(*id))
        .collect();
    loop {
        let more: Vec<_> = list(&metadata["resolve"]["nodes"])
            .filter(|node| {
                !tokio.contains(text(&node["id"]))
                    && list(&node["deps"]).any(|dep| tokio.contains(text(&dep["pkg"])))
            })
            .map(|node| text(&node["id"]))
            .collect();
        if more.is_empty() {
            break;
        }
        tokio.extend(more);
    }
    let tokio = tokio.iter().filter_map(|id| names.get(id).cloned());
    let tokio = tokio.collect();
    (found, tokio)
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
pub fn write(path: &Path, bytes: &[u8]) -> Result<()> {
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
