//! Manifest command roots, source targets and declared cfg inputs.

pub mod edit;
mod features;
mod git_resolution;
mod lockfile;
mod patches;
mod resolution;
pub mod rust_crates;
pub(crate) mod rust_toolchain;
mod script;
mod sources;
mod workspace;

pub use features::{FeatureDemand, Features, Member};
pub use resolution::Resolution;
pub use script::{is_script, state_root};
use workspace::Workspace;

use crate::build_options::Options;
use crate::pipeline::{Failure, Result};
use proverb_syntax::configuration::{Atom, Configuration, Predicate, parse_predicate};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use toml::{Table, Value};

pub struct Selected {
    pub manifest: PathBuf,
    pub workspace_manifest: Option<PathBuf>,
    pub root: PathBuf,
    pub name: String,
    pub configuration: Configuration,
    pub exact: BTreeSet<Atom>,
    pub library: bool,
    pub test_build: bool,
    pub own_library: bool,
    pub dependencies: Vec<Dependency>,
    pub features: Features,
    pub native: Vec<crate::native::Library>,
    /// The Rust crates that it may use, by their names in Proverb.
    pub rust: BTreeSet<String>,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Dependency {
    pub table: String,
    pub key: String,
    pub alias: String,
    source: DependencySource,
    pub cfg: Vec<String>,
    pub public: bool,
    pub features: Vec<String>,
    pub default_features: bool,
    pub optional: bool,
    pub trusted: Option<String>,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum DependencySource {
    Local(PathBuf),
    Git(lockfile::Git),
}

impl DependencySource {
    fn family(&self) -> (&str, &Path) {
        match self {
            Self::Local(path) => ("", path),
            Self::Git(spec) => (&spec.package, Path::new("")),
        }
    }
}

pub(crate) fn bad(path: &Path, message: impl Into<String>) -> Failure {
    let mut failure = Failure::new(
        903,
        message,
        "Check the package manifest and selected target.",
    );
    failure.file = Some(path.into());
    failure
}

pub(crate) fn table<'a>(manifest: &'a Table, name: &str, path: &Path) -> Result<Option<&'a Table>> {
    manifest
        .get(name)
        .map(|v| {
            v.as_table()
                .ok_or_else(|| bad(path, format!("`{name}` must be a table")))
        })
        .transpose()
}

pub(crate) fn string<'a>(entry: &'a Table, name: &str, path: &Path) -> Result<Option<&'a str>> {
    entry
        .get(name)
        .map(|v| {
            v.as_str()
                .ok_or_else(|| bad(path, format!("`{name}` must be a string")))
        })
        .transpose()
}

fn boolean(entry: &Table, name: &str, path: &Path) -> Result<bool> {
    entry.get(name).map_or(Ok(true), |v| {
        v.as_bool()
            .ok_or_else(|| bad(path, format!("`{name}` must be Boolean")))
    })
}

/// The directory a package's commands write under: `target` beside its
/// manifest, or for a single-file package, in its per-user cache directory.
pub fn target_root(manifest: &Path) -> Result<PathBuf> {
    if is_script(manifest) {
        return Ok(state_root(manifest)?.join("target"));
    }
    Ok(manifest
        .parent()
        .expect("absolute manifest has a parent")
        .join("target"))
}

/// Follow the exact explicit manifest or the first ancestor candidate.
/// Errors reading the nearer manifest cannot select an outer package.
fn discover(options: &Options) -> Result<Option<PathBuf>> {
    if let Some(path) = &options.manifest {
        if path.file_name().and_then(|s| s.to_str()) != Some("Proverb.toml") && !is_script(path) {
            return Err(bad(
                path,
                "--manifest-path must name Proverb.toml or a single `.prvb` file",
            ));
        }
        return Ok(Some(path.clone()));
    }
    // A `.prvb` path selects a single-file package (`pkg.script`).
    let mut scripts = options
        .paths
        .iter()
        .filter(|path| is_script(path) && !path.is_dir());
    if let Some(script) = scripts.next() {
        if options.paths.len() != 1 {
            return Err(bad(
                script,
                "a command takes one single-file package and no other source path",
            ));
        }
        return Ok(Some(script.clone()));
    }
    if options.paths.len() != 1 || !options.paths[0].is_dir() {
        return Err(bad(
            Path::new("Proverb.toml"),
            "expected one package directory or a single .prvb file",
        ));
    }
    let directory = options.paths[0]
        .canonicalize()
        .map_err(|e| Failure::io(&options.paths[0], e))?;
    for ancestor in directory.ancestors() {
        let path = ancestor.join("Proverb.toml");
        match path.symlink_metadata() {
            Ok(_) => return Ok(Some(path)),
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) => return Err(Failure::io(&path, e)),
        }
    }
    if options.default_source_path && options.standard.is_some() {
        return Ok(None);
    }
    Err(bad(
        &directory,
        "no Proverb.toml found. Pass a single .prvb file or create a package",
    ))
}

fn named(name: &str, path: &Path) -> Result<String> {
    let normalized = name.replace('-', "_");
    let lexed = proverb_syntax::lex::lex(&normalized);
    if name.is_empty()
        || !lexed.diags.is_empty()
        || lexed.toks.len() != 2
        || lexed.toks[0].kind != proverb_syntax::Kind::Ident
        || lexed.toks[0].end as usize != normalized.len()
        || matches!(
            normalized.as_str(),
            "std" | "foundation" | "crate" | "self" | "super" | "mod"
        )
    {
        return Err(bad(
            path,
            format!("{name:?} needs a valid source target name"),
        ));
    }
    Ok(normalized)
}

fn append_words(value: &Value, name: &str, path: &Path) -> Result<Vec<String>> {
    value
        .as_array()
        .and_then(|a| a.iter().map(|v| v.as_str().map(str::to_owned)).collect())
        .ok_or_else(|| bad(path, format!("`{name}` must be an array of strings")))
}

pub fn exact_requests(cfg: &[String], path: &Path) -> Result<BTreeSet<Atom>> {
    cfg.iter()
        .map(|option| exact_request(option, path))
        .collect()
}

fn exact_request(option: &str, path: &Path) -> Result<Atom> {
    match parse_predicate(option).map_err(|e| bad(path, e))? {
        Predicate::Atom(atom) => Ok(atom),
        _ => Err(bad(
            path,
            "exact cfg needs one declared flag or key/value setting",
        )),
    }
}

fn build_cfg(
    manifest: &Table,
    options: &Options,
    path: &Path,
) -> Result<(Configuration, BTreeSet<Atom>)> {
    let mut configuration = Configuration::default();
    let reserved_flags = ["test", "debug_assertions", "proc_macro", "unix", "windows"];
    let reserved_keys = [
        "feature",
        "target_arch",
        "target_os",
        "target_family",
        "target_env",
        "target_abi",
        "target_vendor",
        "target_endian",
        "target_pointer_width",
        "target_feature",
        "target_has_atomic",
        "panic",
    ];
    for flag in reserved_flags {
        configuration.declared.insert(Atom::Flag(flag.into()));
    }
    let families: Vec<&str> = options.platform.values("target_family").collect();
    for (flag, active) in [
        ("debug_assertions", !options.release),
        ("test", options.test_build),
        ("unix", families.contains(&"unix")),
        ("windows", families.contains(&"windows")),
    ] {
        if active {
            configuration.enabled.insert(Atom::Flag(flag.into()));
        }
    }
    let pointer = options.target.pointer_width.bits().to_string();
    let endian = match options.target.endian {
        proverb_target::Endian::Little => "little",
        proverb_target::Endian::Big => "big",
    };
    let value = |key: &str, value: &str| Atom::Value(key.into(), value.into());
    // `--pointer-width` and `--endian` may say otherwise than the platform.
    for (key, active, allowed) in [
        ("panic", "abort", ["abort", "unwind"]),
        ("target_endian", endian, ["little", "big"]),
        ("target_pointer_width", pointer.as_str(), ["32", "64"]),
    ] {
        configuration.enabled.insert(value(key, active));
        configuration
            .declared
            .extend(allowed.map(|v| value(key, v)));
    }
    for key in [
        "target_arch",
        "target_os",
        "target_family",
        "target_env",
        "target_abi",
        "target_vendor",
        "target_feature",
        "target_has_atomic",
    ] {
        let active: Vec<Atom> = options
            .platform
            .values(key)
            .map(|v| value(key, v))
            .collect();
        configuration.enabled.extend(active.iter().cloned());
        configuration.declared.extend(active);
        let known = proverb_target::Platform::known(key);
        configuration.declared.extend(known.map(|v| value(key, v)));
    }
    // Features a processor may have, whether or not some target promises them.
    configuration.declared.extend(
        [
            "fxsr", "sse", "sse2", "sse3", "ssse3", "sse4.1", "sse4.2", "avx", "avx2", "avx512f",
            "neon", "fp16", "aes", "crc", "simd128",
        ]
        .map(|feature| value("target_feature", feature)),
    );
    // An atomic of the pointers' own width follows the pointer width.
    let pointer_atomic = value("target_has_atomic", "ptr");
    if configuration
        .enabled
        .contains(&value("target_has_atomic", &pointer))
    {
        configuration.enabled.insert(pointer_atomic.clone());
    }
    configuration.declared.insert(pointer_atomic);

    let mut user = BTreeSet::new();
    if let Some(cfg) = table(manifest, "cfg", path)? {
        for key in cfg.keys() {
            if !matches!(key.as_str(), "flags" | "values") {
                return Err(bad(path, format!("unknown cfg definition `{key}`")));
            }
        }
        if let Some(flags) = cfg.get("flags") {
            for flag in append_words(flags, "cfg.flags", path)? {
                if reserved_flags.contains(&flag.as_str()) || reserved_keys.contains(&flag.as_str())
                {
                    return Err(bad(path, format!("reserved configuration name `{flag}`")));
                }
                user.insert(Atom::Flag(flag));
            }
        }
        if let Some(values) = table(cfg, "values", path)? {
            for (key, values) in values {
                if reserved_flags.contains(&key.as_str()) || reserved_keys.contains(&key.as_str()) {
                    return Err(bad(path, format!("reserved configuration name `{key}`")));
                }
                for value in append_words(values, key, path)? {
                    user.insert(Atom::Value(key.clone(), value));
                }
            }
        }
    }
    let mut exact = BTreeSet::new();
    for option in &options.cfg {
        let a = exact_request(option, path)?;
        if !user.contains(&a) {
            return Err(bad(
                path,
                format!("configuration request `{option}` is not a declared user option"),
            ));
        }
        exact.insert(a);
    }
    configuration.enabled.extend(exact.iter().cloned());
    configuration.declared.extend(user);
    Ok((configuration, exact))
}

fn read(path: &Path) -> Result<(PathBuf, Table)> {
    if is_script(path) {
        let path = script::absolute(path)?;
        let text = fs::read_to_string(&path).map_err(|e| Failure::io(&path, e))?;
        return Ok((path.clone(), script::manifest(&text, &path)?));
    }
    let path = path.canonicalize().map_err(|e| Failure::io(path, e))?;
    let text = fs::read_to_string(&path).map_err(|e| Failure::io(&path, e))?;
    Ok((path.clone(), parse(&text, &path)?))
}

fn parse(text: &str, path: &Path) -> Result<Table> {
    let manifest = text
        .parse::<Table>()
        .map_err(|e| bad(path, e.to_string()))?;
    if manifest
        .get("manifest-version")
        .is_some_and(|v| v.as_integer() != Some(1))
    {
        return Err(bad(path, "manifest-version must be 1"));
    }
    Ok(manifest)
}

fn validate_metadata(package: &Table, path: &Path) -> Result<()> {
    for (key, value) in package {
        let valid = match key.as_str() {
            "metadata" => value.is_table(),
            "name" | "identity" | "version" | "workspace" | "description" | "license"
            | "license-file" | "repository" | "homepage" | "documentation" => value.is_str(),
            "publish" | "autolib" | "autobins" | "autotests" => value.is_bool(),
            "readme" => value.is_str() || value.is_bool(),
            "authors" | "keywords" | "categories" => {
                if !value
                    .as_array()
                    .is_some_and(|values| values.iter().all(Value::is_str))
                {
                    return Err(bad(path, format!("{key} must be a list of strings")));
                }
                true
            }
            _ => {
                crate::pipeline::emit(
                    false,
                    format!(
                        "warning: {}: unused manifest key `package.{key}`",
                        path.display()
                    ),
                );
                true
            }
        };
        if !valid {
            return Err(bad(path, format!("invalid type for `package.{key}`")));
        }
    }
    Ok(())
}

fn package_fields(
    manifest: &Table,
    path: &Path,
    snapshot: Option<&Path>,
) -> Result<(Option<Workspace>, Table)> {
    let package = table(manifest, "package", path)?
        .ok_or_else(|| bad(path, "select a package manifest containing [package]"))?;
    let workspace = Workspace::load(path, manifest, package, snapshot)?;
    let package = Workspace::package_fields(workspace.as_ref(), package, path)?;
    validate_metadata(&package, path)?;
    string(&package, "name", path)?.ok_or_else(|| bad(path, "package.name is required"))?;
    let version = string(&package, "version", path)?;
    if let Some(version) = version {
        semver::Version::parse(version)
            .map_err(|e| bad(path, format!("invalid package version: {e}")))?;
    }
    if string(&package, "identity", path)?.is_some() && version.is_none() {
        return Err(bad(path, "a distributed package identity needs a version"));
    }
    for key in manifest.keys() {
        match key.as_str() {
            "manifest-version" | "package" | "lib" | "bin" | "test" | "cfg" | "dependencies"
            | "target" | "dev-dependencies" | "workspace" | "features" | "native" => {}
            "patch" => {
                table(manifest, "patch", path)?;
            }
            "build" | "overrides" => {
                if !manifest[key].as_table().is_some_and(toml::Table::is_empty) {
                    return Err(bad(
                        path,
                        format!("the package compiler does not support `{key}` yet"),
                    ));
                }
            }
            _ => crate::pipeline::emit(
                false,
                format!("warning: {}: unused manifest key `{key}`", path.display()),
            ),
        }
    }
    Ok((workspace, package))
}

pub fn select(options: &Options) -> Result<Option<Selected>> {
    select_inner(options, false, None)
}

pub fn select_library(options: &Options, snapshot: Option<&Path>) -> Result<Option<Selected>> {
    select_inner(options, true, snapshot)
}

fn select_inner(
    options: &Options,
    dependency: bool,
    snapshot: Option<&Path>,
) -> Result<Option<Selected>> {
    let Some(path) = discover(options)? else {
        if options.lib
            || options.bin.is_some()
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
    let (path, manifest) = read(&path)?;
    let (workspace, package) = package_fields(&manifest, &path, snapshot)?;
    let package = &package;
    let name = string(package, "name", &path)?.expect("validated package name");
    let dir = path.parent().expect("absolute manifest has a parent");
    let lib = table(&manifest, "lib", &path)?;
    let lib_exists =
        lib.is_some() || boolean(package, "autolib", &path)? && dir.join("src/lib.prvb").is_file();
    let (binaries, explicit) = targets(&manifest, package, name, &path, false)?;
    let (integrations, explicit_tests) = targets(&manifest, package, name, &path, true)?;
    let chosen_test = options.integration.as_deref();
    let chosen_bin = options.bin.as_deref().or_else(|| {
        if options.lib || chosen_test.is_some() || binaries.is_empty() {
            None
        } else if options.needs_entry() && binaries.contains_key(name) {
            Some(name)
        } else if binaries.len() == 1 && (!lib_exists || options.needs_entry()) {
            binaries.keys().map(String::as_str).next()
        } else {
            None
        }
    });
    let (root, crate_name) = if let Some(test) = chosen_test {
        (
            integrations
                .get(test)
                .cloned()
                .ok_or_else(|| bad(&path, format!("no integration test target `{test}`")))?,
            named(test, &path)?,
        )
    } else if let Some(bin) = chosen_bin {
        (
            binaries
                .get(bin)
                .cloned()
                .ok_or_else(|| bad(&path, format!("no binary target `{bin}`")))?,
            named(bin, &path)?,
        )
    } else {
        if !lib_exists || !options.lib && !binaries.is_empty() {
            return Err(bad(
                &path,
                "select one package target with --lib or --bin NAME",
            ));
        }
        let empty = Table::new();
        let lib = lib.unwrap_or(&empty);
        unsupported_target_fields(lib, &path)?;
        (
            PathBuf::from(string(lib, "path", &path)?.unwrap_or("src/lib.prvb")),
            named(string(lib, "name", &path)?.unwrap_or(name), &path)?,
        )
    };
    if root.is_absolute() {
        return Err(bad(&path, "target path must be relative to its package"));
    }
    let (configuration, exact) = build_cfg(&manifest, options, &path)?;
    let library = chosen_bin.is_none() && chosen_test.is_none();
    let own_library = lib_exists && !library;
    let target = if let Some(test) = chosen_test {
        explicit_tests.get(test).map(|t| (*t, "test", test))
    } else if let Some(bin) = chosen_bin {
        explicit.get(bin).map(|t| (*t, "bin", bin))
    } else {
        lib.map(|t| (t, "lib", ""))
    };
    let (dependencies, rust) = dependencies(
        &manifest,
        target,
        &configuration,
        options.platform.triple(),
        &path,
        if dependency {
            RequirementScope::BuildLibrary
        } else {
            RequirementScope::BuildRoot(options.test_build)
        },
        workspace.as_ref(),
    )?;
    let mut rust: BTreeSet<_> = rust.iter().map(rust_crates::Entry::name).collect();
    if !rust.is_empty() {
        let triple = options.platform.triple();
        if options.target != options.platform.target() {
            return Err(bad(
                &path,
                "Rust needs a target that rustc knows. Use --target without --pointer-width or --endian",
            ));
        }
        if rust_toolchain::supports_std(triple) {
            rust.insert("std".into());
        } else if rust.contains("std") {
            return Err(bad(
                &path,
                format!(
                    "Rust has no standard library for {triple}. Remove `std = true` for this target"
                ),
            ));
        }
    }
    let feature_keys = feature_dependency_keys(
        &manifest,
        lib.into_iter()
            .chain(explicit.values().copied())
            .chain(explicit_tests.values().copied()),
        &path,
    )?;
    let features = Features::read(&manifest, &feature_keys, &path)?;
    Ok(Some(Selected {
        native: crate::native::read(&manifest, &path)?,
        workspace_manifest: workspace.map(|root| root.manifest),
        manifest: path,
        root,
        name: crate_name,
        configuration,
        exact,
        library,
        test_build: options.test_build,
        own_library,
        dependencies,
        features,
        rust,
    }))
}

/// Read the package-wide feature keys independently of crate and platform selection.
fn feature_dependency_keys<'a>(
    manifest: &'a Table,
    targets: impl Iterator<Item = &'a Table>,
    path: &Path,
) -> Result<BTreeMap<String, bool>> {
    let mut keys = BTreeMap::new();
    let mut collect = |owner: &Table, kind: &str| -> Result<()> {
        for (key, entry) in table(owner, kind, path)?.into_iter().flatten() {
            if key == rust_crates::KEY {
                continue;
            }
            let entry = entry
                .as_table()
                .ok_or_else(|| bad(path, format!("dependency `{key}` needs a source table")))?;
            let optional = match entry.get("optional") {
                Some(Value::Boolean(value)) => *value,
                None => false,
                _ => {
                    return Err(bad(
                        path,
                        format!("dependency `{key}` needs Boolean `optional`"),
                    ));
                }
            };
            if optional && kind == "dev-dependencies" {
                return Err(bad(
                    path,
                    format!("development dependency `{key}` must be private and non-optional"),
                ));
            }
            *keys.entry(key.clone()).or_default() |= optional;
        }
        Ok(())
    };
    for owner in std::iter::once(manifest).chain(targets) {
        collect(owner, "dependencies")?;
        collect(owner, "dev-dependencies")?;
        for (_, platform) in table(owner, "target", path)?.into_iter().flatten() {
            let platform = platform
                .as_table()
                .ok_or_else(|| bad(path, "target selector needs a table"))?;
            collect(platform, "dependencies")?;
            collect(platform, "dev-dependencies")?;
        }
    }
    Ok(keys)
}

type TargetPaths = std::collections::BTreeMap<String, PathBuf>;
type TargetTables<'a> = std::collections::BTreeMap<&'a str, &'a Table>;

fn targets<'a>(
    manifest: &'a Table,
    package: &Table,
    name: &str,
    path: &Path,
    integration: bool,
) -> Result<(TargetPaths, TargetTables<'a>)> {
    let directory = path.parent().expect("manifest has a parent");
    let (table_name, directory_name, switch) = if integration {
        ("test", "tests", "autotests")
    } else {
        ("bin", "src/bin", "autobins")
    };
    let mut paths = TargetPaths::new();
    if boolean(package, switch, path)? {
        if !integration && directory.join("src/main.prvb").is_file() {
            paths.insert(name.into(), PathBuf::from("src/main.prvb"));
        }
        let scan = directory.join(directory_name);
        if scan.try_exists().map_err(|e| Failure::io(&scan, e))? {
            for entry in fs::read_dir(&scan).map_err(|e| Failure::io(&scan, e))? {
                let file = entry.map_err(|e| Failure::io(&scan, e))?.path();
                let (name, root) = if file.is_dir() && file.join("main.prvb").is_file() {
                    (file.file_name(), file.join("main.prvb"))
                } else if file.extension().is_some_and(|s| s == "prvb") && file.is_file() {
                    (file.file_stem(), file.clone())
                } else {
                    continue;
                };
                let name = name
                    .and_then(|n| n.to_str())
                    .ok_or_else(|| bad(path, "target name must be Unicode"))?;
                let root = root.strip_prefix(directory).expect("target within package");
                if paths.insert(name.into(), root.into()).is_some() {
                    return Err(bad(
                        path,
                        format!("duplicate inferred {table_name} target `{name}`"),
                    ));
                }
            }
        }
    }
    let mut tables = TargetTables::new();
    let explicit = manifest
        .get(table_name)
        .map(|v| {
            v.as_array().ok_or_else(|| {
                bad(
                    path,
                    format!("`{table_name}` must be a list of target tables"),
                )
            })
        })
        .transpose()?;
    for entry in explicit.into_iter().flatten() {
        let entry = entry
            .as_table()
            .ok_or_else(|| bad(path, "expected a target table"))?;
        unsupported_target_fields(entry, path)?;
        let name = string(entry, "name", path)?.ok_or_else(|| bad(path, "target needs a name"))?;
        if tables.insert(name, entry).is_some() {
            return Err(bad(path, format!("duplicate {table_name} target `{name}`")));
        }
        let root = string(entry, "path", path)?
            .map(PathBuf::from)
            .or_else(|| paths.get(name).cloned())
            .ok_or_else(|| bad(path, format!("{table_name} target `{name}` needs a path")))?;
        paths.retain(|other, candidate| other == name || *candidate != root);
        paths.insert(name.into(), root);
    }
    Ok((paths, tables))
}

pub fn test_targets(options: &Options) -> Result<(PathBuf, Vec<Options>, Vec<Options>)> {
    let path = discover(options)?
        .ok_or_else(|| bad(Path::new("Proverb.toml"), "tests need a package manifest"))?;
    let (path, manifest) = read(&path)?;
    let package = table(&manifest, "package", &path)?
        .ok_or_else(|| bad(&path, "test targets need a package"))?;
    let name =
        string(package, "name", &path)?.ok_or_else(|| bad(&path, "package.name is required"))?;
    let directory = path.parent().expect("absolute manifest has a parent");
    let mut production = Vec::new();
    let selection = options.lib || options.bin.is_some() || options.integration.is_some();
    let mut base = options.clone();
    base.manifest = Some(path.clone());
    base.paths.clear();
    base.lib = false;
    base.bin = None;
    base.integration = None;
    let has_lib = table(&manifest, "lib", &path)?.is_some()
        || boolean(package, "autolib", &path)? && directory.join("src/lib.prvb").is_file();
    if has_lib && (!selection || options.lib || options.integration.is_some()) {
        let mut lib = base.clone();
        lib.lib = true;
        production.push(lib);
    } else if options.lib {
        return Err(bad(&path, "this package has no library"));
    }
    let (binaries, _) = targets(&manifest, package, name, &path, false)?;
    if let Some(bin) = &options.bin
        && !binaries.contains_key(bin)
    {
        return Err(bad(&path, format!("no binary target `{bin}`")));
    }
    for bin in binaries
        .into_keys()
        .filter(|bin| !selection || options.bin.as_ref() == Some(bin))
    {
        let mut config = base.clone();
        config.bin = Some(bin);
        production.push(config);
    }
    let mut tests = if options.integration.is_none() {
        production.clone()
    } else {
        vec![]
    };
    let (integrations, _) = targets(&manifest, package, name, &path, true)?;
    if let Some(test) = &options.integration
        && !integrations.contains_key(test)
    {
        return Err(bad(&path, format!("no integration test target `{test}`")));
    }
    for test in integrations
        .into_keys()
        .filter(|test| !selection || options.integration.as_ref() == Some(test))
    {
        let mut config = base.clone();
        config.integration = Some(test);
        tests.push(config);
    }
    for config in &mut tests {
        config.test_build = true;
    }
    Ok((directory.to_path_buf(), production, tests))
}

#[derive(Clone, Copy)]
enum RequirementScope {
    BuildRoot(bool),
    BuildLibrary,
    ResolveRoot,
    ResolveLibrary,
}

impl RequirementScope {
    fn resolution(self) -> bool {
        matches!(self, Self::ResolveRoot | Self::ResolveLibrary)
    }

    fn keeps_dev(self) -> bool {
        matches!(self, Self::BuildRoot(_) | Self::ResolveRoot)
    }

    fn dev_active(self) -> bool {
        matches!(self, Self::BuildRoot(true) | Self::ResolveRoot)
    }
}

fn dependencies(
    manifest: &Table,
    target: Option<(&Table, &str, &str)>,
    cfg: &Configuration,
    triple: &str,
    path: &Path,
    scope: RequirementScope,
    workspace: Option<&Workspace>,
) -> Result<(Vec<Dependency>, Vec<rust_crates::Entry>)> {
    let mut entries = Vec::new();
    let mut crates = Vec::new();
    let empty = Table::new();
    let shared = table(manifest, "dependencies", path)?.unwrap_or(&empty);
    let local = target
        .and_then(|(t, _, _)| t.get("dependencies"))
        .map(|v| {
            v.as_table()
                .ok_or_else(|| bad(path, "`dependencies` must be a table"))
        })
        .transpose()?
        .unwrap_or(&empty);
    let listed = |table: &Table| -> BTreeSet<String> {
        let crates = table.get(rust_crates::KEY).and_then(Value::as_table);
        crates.map_or_else(BTreeSet::new, |crates| crates.keys().cloned().collect())
    };
    if let Some(key) = listed(shared)
        .intersection(&listed(local))
        .find(|key| *key != "std")
    {
        return Err(bad(
            path,
            format!("Rust crate `{key}` occurs in both unconditional tables"),
        ));
    }
    if let Some(key) = shared
        .keys()
        .find(|key| *key != rust_crates::KEY && local.contains_key(*key))
    {
        return Err(bad(
            path,
            format!("dependency `{key}` occurs in both unconditional tables"),
        ));
    }
    if scope.keeps_dev()
        && let Some(dev) = table(manifest, "dev-dependencies", path)?
    {
        entries.extend(dev.iter().map(|(k, v)| {
            (
                k,
                v,
                scope.dev_active(),
                true,
                "dev-dependencies".into(),
                "".into(),
                None,
            )
        }));
    }
    let mut target_only = cfg.clone();
    for set in [&mut target_only.declared, &mut target_only.enabled] {
        set.retain(|a| match a {
            Atom::Flag(name) => name == "unix" || name == "windows",
            Atom::Value(key, _) => key.starts_with("target_"),
        });
    }
    for (owner, crate_target) in std::iter::once((manifest, None))
        .chain(target.map(|(t, kind, name)| (t, Some((kind, name)))))
    {
        let prefix = crate_target.map_or_else(String::new, |(kind, name)| {
            if kind == "lib" {
                "lib.".into()
            } else {
                format!("{kind}.{name:?}.")
            }
        });
        if let Some(deps) = table(owner, "dependencies", path)? {
            entries.extend(deps.iter().map(|(k, v)| {
                (
                    k,
                    v,
                    true,
                    false,
                    format!("{prefix}dependencies"),
                    prefix.clone(),
                    None,
                )
            }));
        }
        if let Some(platforms) = table(owner, "target", path)? {
            for (selector, data) in platforms {
                let data = data
                    .as_table()
                    .ok_or_else(|| bad(path, "target selector needs a table"))?;
                let active = if let Some(predicate) = selector
                    .strip_prefix("cfg(")
                    .and_then(|s| s.strip_suffix(')'))
                {
                    let predicate = parse_predicate(predicate).map_err(|e| bad(path, e))?;
                    let matches = target_only.evaluate(&predicate).map_err(|unknown| {
                        bad(
                            path,
                            format!("unsupported target predicate option {unknown:?}"),
                        )
                    })?;
                    scope.resolution() || matches
                } else if selector.starts_with("cfg(") {
                    return Err(bad(
                        path,
                        format!("missing `)` in target selector `{selector}`"),
                    ));
                } else {
                    scope.resolution() || selector == triple
                };
                for key in data.keys() {
                    let development = match key.as_str() {
                        "dependencies" => false,
                        "dev-dependencies" if crate_target.is_none() => true,
                        _ => return Err(bad(path, format!("unsupported platform table `{key}`"))),
                    };
                    if let Some(deps) = table(data, key, path)? {
                        if development && !scope.keeps_dev() {
                            continue;
                        }
                        let selected = active && (!development || scope.dev_active());
                        entries.extend(deps.iter().map(|(k, v)| {
                            (
                                k,
                                v,
                                selected,
                                development,
                                format!("{prefix}target.{selector:?}.{key}"),
                                prefix.clone(),
                                Some(selector.as_str()),
                            )
                        }));
                    }
                }
            }
        }
    }

    let mut aliases = BTreeMap::new();
    let mut families = BTreeMap::new();
    let directory = path.parent().expect("absolute manifest has a parent");
    let mut output = Vec::new();
    for (key, value, active, development, table, owner, platform) in entries {
        if key == rust_crates::KEY {
            if active {
                let place = rust_crates::Place {
                    owner: &owner,
                    platform,
                    development,
                };
                crates.extend(rust_crates::read(value, &place, workspace, path)?);
            }
            continue;
        }
        let alias = named(key, path)?;
        if aliases
            .insert(alias.clone(), key)
            .is_some_and(|prior| prior != key)
        {
            return Err(bad(
                path,
                format!("dependency aliases collide as `{alias}`"),
            ));
        }
        let entry = value
            .as_table()
            .ok_or_else(|| bad(path, format!("dependency `{key}` needs a source table")))?;
        let inherited;
        let (entry, directory) = match entry.get("workspace") {
            Some(Value::Boolean(true)) => {
                let root = workspace
                    .ok_or_else(|| bad(path, "dependency inheritance needs a workspace"))?;
                inherited = root.dependency(key, entry, path)?;
                (
                    &inherited,
                    root.manifest
                        .parent()
                        .expect("workspace manifest has a parent"),
                )
            }
            Some(_) => {
                return Err(bad(
                    path,
                    "`dependency.workspace` must be true when specified",
                ));
            }
            None => (entry, directory),
        };
        for field in entry.keys() {
            if !matches!(
                field.as_str(),
                "path"
                    | "cfg"
                    | "public"
                    | "optional"
                    | "trusted"
                    | "features"
                    | "default-features"
                    | "package"
                    | "git"
                    | "subdirectory"
                    | "version"
                    | "branch"
                    | "tag"
                    | "rev"
            ) {
                return Err(bad(path, format!("unsupported dependency field `{field}`")));
            }
        }
        let bool_field = |name, default| {
            entry.get(name).map_or(Ok(default), |v| {
                v.as_bool()
                    .ok_or_else(|| bad(path, format!("dependency `{key}` needs Boolean `{name}`")))
            })
        };
        let trusted = string(entry, "trusted", path)?
            .map(|requirement| {
                semver::VersionReq::parse(requirement).map_err(|error| {
                    bad(path, format!("invalid `trusted` version requirement on dependency `{key}` in [{table}]: {error}"))
                })?;
                Ok::<_, Failure>(requirement.to_owned())
            })
            .transpose()?;
        let optional = bool_field("optional", false)?;
        let public = bool_field("public", false)?;
        if development && (optional || public) {
            return Err(bad(
                path,
                format!("development dependency `{key}` must be private and non-optional"),
            ));
        }
        let default_features = bool_field("default-features", true)?;
        let features = entry
            .get("features")
            .map(|value| append_words(value, "features", path))
            .transpose()?
            .unwrap_or_default();
        let source = if [
            "package",
            "git",
            "subdirectory",
            "version",
            "branch",
            "tag",
            "rev",
        ]
        .into_iter()
        .any(|field| entry.contains_key(field))
        {
            DependencySource::Git(git_requirement(entry, path)?)
        } else {
            let source = string(entry, "path", path)?
                .ok_or_else(|| bad(path, "a dependency needs a path or a Git package"))?;
            if Path::new(source).is_absolute() {
                return Err(bad(
                    path,
                    "dependency paths must be relative to their manifest",
                ));
            }
            let source = directory.join(source).join("Proverb.toml");
            // Outside the retained graph the manifest need not exist.
            let source = source.canonicalize().unwrap_or(source);
            if source == path {
                return Err(bad(
                    path,
                    format!("dependency `{key}` names its own package"),
                ));
            }
            DependencySource::Local(source)
        };
        if families
            .insert(key, source.clone())
            .is_some_and(|prior: DependencySource| prior.family() != source.family())
        {
            return Err(bad(
                path,
                format!("dependency `{key}` has conflicting source locations"),
            ));
        }
        let exact = entry
            .get("cfg")
            .map(|v| append_words(v, "cfg", path))
            .transpose()?
            .unwrap_or_default();
        if active {
            output.push(Dependency {
                table,
                key: key.clone(),
                alias,
                source,
                cfg: exact,
                public,
                features,
                default_features,
                optional,
                trusted,
            });
        }
    }
    Ok((output, crates))
}

fn git_requirement(entry: &Table, path: &Path) -> Result<lockfile::Git> {
    let identity = string(entry, "package", path)?
        .ok_or_else(|| bad(path, "a Git dependency needs a canonical package identity"))?;
    sources::validate_identity(identity).map_err(|error| bad(path, error))?;
    if entry.contains_key("path") {
        return Err(bad(
            path,
            "a dependency selects either a path or a Git package",
        ));
    }
    let get = |field| string(entry, field, path).map(|part| part.map(str::to_owned));
    let requirement = lockfile::Git {
        package: identity.to_owned(),
        git: get("git")?,
        subdirectory: get("subdirectory")?,
        version: get("version")?,
        branch: get("branch")?,
        tag: get("tag")?,
        rev: get("rev")?,
    };
    proverb_package::GitHubLocation::from_identity(
        identity,
        requirement.git.as_deref(),
        requirement.subdirectory.as_deref(),
    )
    .map_err(|error| bad(path, error))?;
    requirement.selection().map_err(|error| bad(path, error))?;
    Ok(requirement)
}

fn unsupported_target_fields(entry: &Table, path: &Path) -> Result<()> {
    if let Some(key) = entry
        .keys()
        .find(|key| !matches!(key.as_str(), "name" | "path" | "dependencies" | "target"))
    {
        return Err(bad(path, format!("unsupported target field `{key}`")));
    }
    Ok(())
}

/// Select source roots for formatting without resolving or fetching dependencies.
pub fn format_roots(path: &Path, all: bool) -> Result<Vec<PathBuf>> {
    let (path, parsed) = read(path)?;
    let package = table(&parsed, "package", &path)?;
    if all || package.is_none() {
        let workspace = match package {
            Some(pkg) => Workspace::load(&path, &parsed, pkg, None)?,
            None => Some(Workspace::read_workspace(&path)?.0),
        };
        if let Some(ws) = workspace {
            let members = ws.listed_members(read(&ws.manifest)?.1.contains_key("package"))?;
            return Ok(members
                .into_iter()
                .map(|p| p.parent().unwrap().to_owned())
                .collect());
        }
    }
    Ok(vec![path.parent().unwrap().to_owned()])
}
