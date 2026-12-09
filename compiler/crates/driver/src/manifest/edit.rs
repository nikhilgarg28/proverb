//! Comment-preserving dependency edits, validated by ordinary workspace resolution.

use super::{Resolution, Workspace, bad, discover, lockfile, named, parse, string, table};
use crate::build_options::{Mode, Options};
use crate::pipeline::{self, Failure, Result};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use toml::Table;
use toml_edit::{Array, DocumentMut, InlineTable, Item, TableLike, value};

const ADD: &str = "usage: proverb add [OPTIONS] [PACKAGE[@VERSION] ...]
       proverb add --path PATH [OPTIONS]

Sources are local packages, workspace dependencies, or canonical Git package
identities such as github.com/acme/toolkit/codec. Without a version requirement
or a snapshot selector, a new Git dependency tracks the repository default branch.

  --path PATH                  local package directory, relative to the invocation
  --git URL                    repository URL for the canonical package identity
  --branch NAME | --tag NAME | --rev COMMIT
  --subdirectory PATH          constrain the Git package directory
  --rename NAME                use a different dependency key
  -F, --features NAMES         enable dependency features (comma or space separated)
  --no-default-features | --default-features
  --optional | --no-optional   control feature activation
  --public | --no-public       control dependency visibility
  --trusted REQUIREMENT        approve trusted assumptions for this version requirement
  --dev                        edit development dependencies
  --target SELECTOR            edit a platform dependency table
  -p, --package NAME           edit a named workspace member
  --manifest-path PATH         select an exact Proverb.toml
  --dry-run                    resolve without writing the manifest or lock
  --locked | --offline | --frozen
";

const REMOVE: &str = "usage: proverb remove [OPTIONS] DEPENDENCY ...   (alias: rm)

  --dev                        edit development dependencies
  --target SELECTOR            edit a platform dependency table
  -p, --package NAME           edit a named workspace member
  --manifest-path PATH         select an exact Proverb.toml
  --dry-run                    resolve without writing the manifest or lock
  --locked | --offline | --frozen
";

pub(super) struct ManifestEdit {
    path: PathBuf,
    original: String,
    updated: String,
    data: Table,
}

pub(super) fn read(path: &Path, edit: Option<&ManifestEdit>) -> Result<(PathBuf, Table)> {
    match edit {
        Some(edit) if path == edit.path => Ok((edit.path.clone(), edit.data.clone())),
        _ => super::read(path),
    }
}

impl ManifestEdit {
    pub(super) fn commit(&self, lock: &lockfile::Lock, update: Option<&str>) -> Result<()> {
        let now = fs::read_to_string(&self.path).map_err(|error| Failure::io(&self.path, error))?;
        if now != self.original {
            return Err(bad(
                &self.path,
                "manifest changed during this edit; retry the command",
            ));
        }
        if self.updated == self.original {
            return lock.publish(update);
        }
        let write = |text: &str| {
            lockfile::write_atomic(&self.path, text.as_bytes())
                .map_err(|error| Failure::io(&self.path, error))
        };
        write(&self.updated)?;
        if let Err(error) = lock.publish(update) {
            write(&self.original)?;
            return Err(error);
        }
        Ok(())
    }
}

#[derive(Default)]
struct Arguments {
    names: Vec<String>,
    path: Option<PathBuf>,
    source: Vec<(String, String)>,
    rename: Option<String>,
    features: Vec<String>,
    default_features: Option<bool>,
    optional: Option<bool>,
    public: Option<bool>,
    trusted: Option<String>,
    dev: bool,
    platform: Option<String>,
    dry_run: bool,
    common: Vec<String>,
}

impl Arguments {
    fn parse(add: bool, args: &[String]) -> std::result::Result<Self, String> {
        let split: Vec<_> = args
            .iter()
            .flat_map(|arg| {
                if arg.starts_with("--")
                    && let Some((flag, value)) = arg.split_once('=')
                {
                    return vec![flag, value];
                }
                vec![arg.as_str()]
            })
            .collect();
        let mut args = split.into_iter();
        let mut result = Self::default();
        while let Some(arg) = args.next() {
            let mut next = || args.next().ok_or_else(|| format!("{arg} needs a value"));
            match arg {
                "--dev" | "-D" => result.dev = true,
                "--target" => result.platform = Some(next()?.into()),
                "--dry-run" => result.dry_run = true,
                "--locked" | "--offline" | "--frozen" => result.common.push(arg.into()),
                "-p" | "--package" | "--manifest-path" => {
                    result.common.extend([arg.into(), next()?.into()]);
                }
                "--path" if add => result.path = Some(next()?.into()),
                "--git" | "--tag" | "--branch" | "--rev" | "--subdirectory" if add => {
                    let field = arg.trim_start_matches("--");
                    let value = next()?;
                    if result.source.iter().any(|(key, _)| key == field) {
                        return Err(format!("{arg} was supplied more than once"));
                    }
                    result.source.push((field.into(), value.into()));
                }
                "--rename" if add => result.rename = Some(next()?.into()),
                "-F" | "--features" if add => result.features.extend(
                    next()?
                        .split(|c: char| c.is_whitespace() || c == ',')
                        .filter(|name| !name.is_empty())
                        .map(str::to_owned),
                ),
                "--no-default-features" | "--default-features" if add => {
                    set_switch(
                        &mut result.default_features,
                        arg == "--default-features",
                        arg,
                    )?;
                }
                "--trusted" if add => result.trusted = Some(next()?.into()),
                "--optional" | "--no-optional" if add => {
                    set_switch(&mut result.optional, arg == "--optional", arg)?;
                }
                "--public" | "--no-public" if add => {
                    set_switch(&mut result.public, arg == "--public", arg)?;
                }
                "--" => {
                    result.names.extend(args.map(str::to_owned));
                    break;
                }
                name if !name.starts_with('-') => result.names.push(name.into()),
                _ => return Err(format!("unsupported dependency edit option {arg:?}")),
            }
        }
        if result.names.is_empty() && result.path.is_none() {
            return Err("specify a dependency or --path".into());
        }
        if result.names.len() > 1
            && (result.rename.is_some()
                || result.path.is_some()
                || !result.source.is_empty()
                || !result.features.is_empty())
        {
            return Err("source, rename and feature options need a single dependency".into());
        }
        if result.path.is_some() && !result.source.is_empty() {
            return Err("choose either --path or Git source options".into());
        }
        Ok(result)
    }
}

fn set_switch(
    flag: &mut Option<bool>,
    enabled: bool,
    option: &str,
) -> std::result::Result<(), String> {
    if flag.replace(enabled).is_some_and(|prior| prior != enabled) {
        return Err(format!("conflicting {option} options"));
    }
    Ok(())
}

pub fn command(add: bool, args: &[String]) -> ExitCode {
    let help = if add { ADD } else { REMOVE };
    if args
        .iter()
        .take_while(|arg| arg.as_str() != "--")
        .any(|arg| arg == "--help" || arg == "-h")
    {
        print!("{help}");
        return ExitCode::SUCCESS;
    }
    let parsed = Arguments::parse(add, args).and_then(|edit| {
        let options = Options::parse(Mode::Check, &edit.common)?;
        if options.packages.len() > 1 {
            return Err("select a single package with -p".into());
        }
        Ok((options, edit))
    });
    let (mut options, args) = match parsed {
        Ok(parsed) => parsed,
        Err(error) => {
            eprintln!("error: {error}\n{help}");
            return ExitCode::from(2);
        }
    };
    match run(add, &mut options, &args) {
        Ok(names) => {
            let action = match (add, args.dry_run) {
                (true, false) => "Added",
                (false, false) => "Removed",
                (true, true) => "Would add",
                (false, true) => "Would remove",
            };
            for name in names {
                eprintln!("{action} {name}");
            }
            ExitCode::SUCCESS
        }
        Err(error) => {
            pipeline::render_failure(&error, &options);
            ExitCode::FAILURE
        }
    }
}

fn run(add: bool, options: &mut Options, args: &Arguments) -> Result<Vec<String>> {
    let invocation = discover(options)?.ok_or_else(|| {
        bad(
            Path::new("Proverb.toml"),
            "dependency edits need a package manifest",
        )
    })?;
    if super::is_script(&invocation) {
        return Err(bad(
            &invocation,
            "a single-file package's manifest is its frontmatter; edit its dependencies there",
        ));
    }
    let path = match options.packages.first() {
        Some(name) => Resolution::edit_member(&invocation, name, options)?,
        None => invocation,
    };
    let path = path
        .canonicalize()
        .map_err(|error| Failure::io(&path, error))?;
    let original = fs::read_to_string(&path).map_err(|error| Failure::io(&path, error))?;
    let manifest = parse(&original, &path)?;
    let package = table(&manifest, "package", &path)?.ok_or_else(|| {
        bad(
            &path,
            "select a package with -p to edit dependencies at a virtual workspace root",
        )
    })?;
    let workspace = Workspace::load(&path, &manifest, package, None)?;
    let mut document: DocumentMut = original
        .parse()
        .map_err(|error: toml_edit::TomlError| bad(&path, error.to_string()))?;
    let path_source = args
        .path
        .as_ref()
        .map(|directory| {
            let (dependency, data) = super::read(&directory.join("Proverb.toml"))?;
            let package = table(&data, "package", &dependency)?
                .ok_or_else(|| bad(&dependency, "--path must select a package"))?;
            let name = string(package, "name", &dependency)?
                .ok_or_else(|| bad(&dependency, "package.name is required"))?;
            let relative = lockfile::relative(dependency.parent().unwrap(), path.parent().unwrap())
                .map_err(|error| Failure::io(&dependency, error))?;
            Ok::<_, Failure>((name.to_owned(), relative))
        })
        .transpose()?;
    let scope = if args.dev {
        "dev-dependencies"
    } else {
        "dependencies"
    };
    let mut keys = Vec::new();
    let names = if args.names.is_empty() {
        vec![path_source.as_ref().expect("path with no name").0.as_str()]
    } else {
        args.names.iter().map(String::as_str).collect()
    };
    for requested in names {
        let (request, version) = if add {
            requested
                .split_once('@')
                .map_or((requested, None), |(name, v)| (name, Some(v)))
        } else {
            (requested, None)
        };
        let key = args
            .rename
            .as_deref()
            .unwrap_or_else(|| request.rsplit('/').next().unwrap());
        named(key, &path)?;
        if keys.iter().any(|prior| prior == key) {
            return Err(bad(
                &path,
                format!("dependency {key:?} was specified more than once"),
            ));
        }
        let dependencies = dependency_table(&mut document, args.platform.as_deref(), scope, &path)?;
        if add {
            let entry = AddEntry {
                args,
                path: &path,
                workspace: workspace.as_ref(),
                path_source: path_source.as_ref(),
                request,
                version,
            };
            entry.apply(dependencies, key)?;
        } else if dependencies.remove(key).is_none() {
            return Err(bad(
                &path,
                format!("no dependency {key:?} in the selected {scope} table"),
            ));
        }
        keys.push(key.to_owned());
    }
    if !add {
        update_feature_references(&mut document, &keys, &path)?;
    } else if args.optional == Some(true) && !args.dev {
        for key in &keys {
            expose_optional_feature(&mut document, key, &path)?;
        }
    } else if args.optional == Some(false) {
        update_feature_references(&mut document, &keys, &path)?;
    }
    let updated = document.to_string();
    let data = parse(&updated, &path)?;
    let edit = ManifestEdit {
        path: path.clone(),
        original,
        updated,
        data,
    };
    options.manifest = Some(path);
    Resolution::load_with_edit(options, Some(&edit), !args.dry_run)?;
    Ok(keys)
}

/// Supply a regular subtable wherever the enclosing document supports it.
/// Existing inline tables and dotted tables retain their representation.
fn subtable<'a>(
    parent: &'a mut dyn TableLike,
    key: &str,
    path: &Path,
) -> Result<&'a mut dyn TableLike> {
    if !parent.contains_key(key) {
        let mut table = toml_edit::Table::new();
        table.set_implicit(true);
        parent.insert(key, Item::Table(table));
    }
    parent
        .get_mut(key)
        .and_then(Item::as_table_like_mut)
        .ok_or_else(|| bad(path, format!("{key:?} must be a table")))
}

fn dependency_table<'a>(
    document: &'a mut DocumentMut,
    platform: Option<&str>,
    scope: &str,
    path: &Path,
) -> Result<&'a mut dyn TableLike> {
    let mut owner: &mut dyn TableLike = document.as_table_mut();
    if let Some(platform) = platform {
        owner = subtable(subtable(owner, "target", path)?, platform, path)?;
    }
    subtable(owner, scope, path)
}

struct AddEntry<'a> {
    args: &'a Arguments,
    path: &'a Path,
    workspace: Option<&'a Workspace>,
    path_source: Option<&'a (String, String)>,
    request: &'a str,
    version: Option<&'a str>,
}

impl AddEntry<'_> {
    fn apply(&self, dependencies: &mut dyn TableLike, key: &str) -> Result<()> {
        let fresh = !dependencies.contains_key(key);
        if fresh {
            dependencies.insert(key, value(InlineTable::new()));
        }
        let entry = dependencies
            .get_mut(key)
            .and_then(Item::as_table_like_mut)
            .ok_or_else(|| {
                bad(
                    self.path,
                    format!("dependency {key:?} needs a source table"),
                )
            })?;
        let explicit_git =
            self.request.contains('/') || self.version.is_some() || !self.args.source.is_empty();
        if let Some((name, relative)) = self.path_source {
            if self.version.is_some() || (!self.args.names.is_empty() && self.request != name) {
                return Err(bad(
                    self.path,
                    format!("--path selects package {name:?}; use --rename to set the alias"),
                ));
            }
            if entry.get("path").and_then(Item::as_str) != Some(relative) {
                entry.remove("trusted");
            }
            clear_git(entry);
            entry.remove("workspace");
            entry.insert("path", value(relative.as_str()));
        } else if explicit_git {
            let identity = if self.request.contains('/') {
                self.request.to_owned()
            } else {
                entry
                    .get("package")
                    .and_then(Item::as_str)
                    .ok_or_else(|| {
                        bad(
                            self.path,
                            "specify a canonical package identity such as github.com/owner/repo",
                        )
                    })?
                    .to_owned()
            };
            if entry.get("package").and_then(Item::as_str) != Some(identity.as_str()) {
                clear_git(entry);
                entry.remove("trusted");
            }
            entry.remove("workspace");
            entry.remove("path");
            entry.insert("package", value(identity));
            if let Some(version) = self.version {
                entry.insert("version", value(version));
            }
            let selectors = self
                .args
                .source
                .iter()
                .filter(|(key, _)| matches!(key.as_str(), "branch" | "tag" | "rev"))
                .count();
            if selectors > 1 {
                return Err(bad(
                    self.path,
                    "choose at most one of --branch, --tag and --rev",
                ));
            }
            if selectors == 1 {
                for key in ["branch", "tag", "rev"] {
                    entry.remove(key);
                }
            }
            for (key, selected) in &self.args.source {
                entry.insert(key, value(selected.as_str()));
            }
        } else if fresh {
            let inherits = self
                .workspace
                .is_some_and(|workspace| workspace.defines_dependency(key));
            if !inherits || self.request != key {
                return Err(bad(
                    self.path,
                    "specify --path, a canonical Git package identity, or a workspace dependency key",
                ));
            }
            entry.insert("workspace", value(true));
        }
        for (key, enabled) in [
            ("default-features", self.args.default_features),
            ("optional", self.args.optional),
            ("public", self.args.public),
        ] {
            if let Some(enabled) = enabled {
                entry.insert(key, value(enabled));
            }
        }
        if let Some(requirement) = &self.args.trusted {
            entry.insert("trusted", value(requirement.as_str()));
        }
        if !self.args.features.is_empty() {
            if !entry.contains_key("features") {
                entry.insert("features", value(Array::new()));
            }
            let features = entry
                .get_mut("features")
                .and_then(Item::as_array_mut)
                .ok_or_else(|| bad(self.path, "dependency features must be an array"))?;
            for name in &self.args.features {
                if !features.iter().any(|prior| prior.as_str() == Some(name)) {
                    features.push(name.as_str());
                }
            }
        }
        Ok(())
    }
}

fn clear_git(entry: &mut dyn TableLike) {
    for key in [
        "package",
        "version",
        "git",
        "subdirectory",
        "tag",
        "branch",
        "rev",
    ] {
        entry.remove(key);
    }
}

fn expose_optional_feature(document: &mut DocumentMut, key: &str, path: &Path) -> Result<()> {
    let features = subtable(document.as_table_mut(), "features", path)?;
    let activation = format!("dep:{key}");
    if features.iter().any(|(_, item)| {
        item.as_array().is_some_and(|array| {
            array
                .iter()
                .any(|entry| entry.as_str() == Some(&activation))
        })
    }) {
        return Ok(());
    }
    if !features.contains_key(key) {
        features.insert(key, value(Array::new()));
    }
    let group = features
        .get_mut(key)
        .and_then(Item::as_array_mut)
        .ok_or_else(|| bad(path, format!("feature {key:?} must be an array")))?;
    group.push(activation);
    Ok(())
}

fn dependency_forms(manifest: &Table, key: &str) -> (bool, bool) {
    let targets = ["lib", "bin", "test"]
        .iter()
        .filter_map(|kind| manifest.get(*kind))
        .flat_map(|target| {
            target
                .as_array()
                .map_or(std::slice::from_ref(target), Vec::as_slice)
        })
        .filter_map(toml::Value::as_table);
    let mut present = false;
    let mut optional = false;
    for owner in std::iter::once(manifest).chain(targets) {
        let platforms = owner
            .get("target")
            .and_then(toml::Value::as_table)
            .into_iter()
            .flat_map(|targets| targets.values().filter_map(toml::Value::as_table));
        for data in std::iter::once(owner).chain(platforms) {
            for scope in ["dependencies", "dev-dependencies"] {
                let entry = data
                    .get(scope)
                    .and_then(toml::Value::as_table)
                    .and_then(|deps| deps.get(key))
                    .and_then(toml::Value::as_table);
                if let Some(entry) = entry {
                    present = true;
                    optional |= entry.get("optional").and_then(toml::Value::as_bool) == Some(true);
                }
            }
        }
    }
    (present, optional)
}

fn update_feature_references(
    document: &mut DocumentMut,
    keys: &[String],
    path: &Path,
) -> Result<()> {
    if !document.contains_key("features") {
        return Ok(());
    }
    let manifest = parse(&document.to_string(), path)?;
    let features = subtable(document.as_table_mut(), "features", path)?;
    for key in keys {
        let (present, optional) = dependency_forms(&manifest, key);
        if optional {
            continue;
        }
        let has_feature = features.contains_key(key);
        for (_, item) in features.iter_mut() {
            if let Some(array) = item.as_array_mut() {
                array.retain(|entry| {
                    let Some(name) = entry.as_str() else {
                        return true;
                    };
                    let activation = name.strip_prefix("dep:") == Some(key);
                    let forwards = name
                        .split_once('/')
                        .is_some_and(|(alias, _)| alias.trim_end_matches('?') == key);
                    !(activation || !present && forwards || name == key && !has_feature)
                });
            }
        }
    }
    Ok(())
}
