//! Single-file packages (`pkg.script`): a `.prvb` file named on the command
//! line is a package of one executable crate, whose manifest is the file's
//! frontmatter.

use super::{bad, table};
use crate::pipeline::{Failure, Result};
use std::path::{Path, PathBuf};
use toml::{Table, Value};

/// Whether a selected manifest path names a single-file package.
pub fn is_script(path: &Path) -> bool {
    path.extension()
        .is_some_and(|extension| extension == "prvb")
}

/// The keys a script's frontmatter may not hold (`pkg.script.manifest`):
/// a script has exactly one crate, rooted at itself, and no workspace.
const TOP_LEVEL: [&str; 4] = ["lib", "bin", "test", "workspace"];
const PACKAGE: [&str; 4] = ["workspace", "autolib", "autobins", "autotests"];

/// The script's absolute path as named. Relative paths in its manifest are
/// relative to this path's directory, before symbolic links are resolved.
pub(super) fn absolute(path: &Path) -> Result<PathBuf> {
    std::path::absolute(path).map_err(|error| Failure::io(path, error))
}

/// Read the frontmatter of the script at `path` as a package manifest: the
/// restricted keys are errors, and the package's single executable crate,
/// its name and its defaults are filled in.
pub(super) fn manifest(text: &str, path: &Path) -> Result<Table> {
    let mut manifest = super::parse(proverb_syntax::embedded_manifest(text).unwrap_or(""), path)?;
    for key in TOP_LEVEL {
        if manifest.contains_key(key) {
            return Err(restricted(path, key));
        }
    }
    let name = match table(&manifest, "package", path)? {
        Some(package) => {
            if let Some(key) = PACKAGE.into_iter().find(|key| package.contains_key(*key)) {
                return Err(restricted(path, &format!("package.{key}")));
            }
            super::string(package, "name", path)?.map(str::to_owned)
        }
        None => None,
    };
    let name = match name {
        Some(name) => name,
        None => stem_name(path)?,
    };
    let file = path
        .file_name()
        .and_then(|name| name.to_str())
        .ok_or_else(|| bad(path, "a script's file name must be Unicode"))?;
    let package = manifest
        .entry("package")
        .or_insert_with(|| Value::Table(Table::new()))
        .as_table_mut()
        .expect("`package` was checked to be a table");
    package.insert("name".into(), Value::String(name.clone()));
    package.entry("publish").or_insert(Value::Boolean(false));
    for key in ["autolib", "autobins", "autotests"] {
        package.insert(key.into(), Value::Boolean(false));
    }
    let mut bin = Table::new();
    bin.insert("name".into(), Value::String(name));
    bin.insert("path".into(), Value::String(file.into()));
    manifest.insert("bin".into(), Value::Array(vec![Value::Table(bin)]));
    Ok(manifest)
}

fn restricted(path: &Path, key: &str) -> Failure {
    bad(
        path,
        format!("a single-file package cannot set `{key}`; make it a package with a Proverb.toml"),
    )
}

/// The package name of a script without `package.name`: its file stem, with
/// each character that cannot continue an identifier replaced by `_`.
fn stem_name(path: &Path) -> Result<String> {
    let stem = path
        .file_stem()
        .and_then(|stem| stem.to_str())
        .ok_or_else(|| bad(path, "a script's file name must be Unicode"))?;
    Ok(stem
        .chars()
        .map(|c| {
            if proverb_syntax::lex::is_ident_part(c) {
                c
            } else {
                '_'
            }
        })
        .collect())
}

/// Where a script keeps its lock and build output (`pkg.script.lock`): a
/// directory of the per-user cache, keyed by the script's canonical path,
/// so that nothing is written beside the script.
pub fn state_root(script: &Path) -> Result<PathBuf> {
    let canonical = script
        .canonicalize()
        .map_err(|error| Failure::io(script, error))?;
    let key = proverb_package::sha256(canonical.as_os_str().as_encoded_bytes());
    let key = key.trim_start_matches("sha256:");
    let stem = canonical
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or("script");
    Ok(cache_home(script)?
        .join("scripts")
        .join(format!("{stem}-{}", &key[..16])))
}

/// The per-user cache directory: `PROVERB_CACHE_DIR` when set, and
/// otherwise the platform's user cache directory.
fn cache_home(script: &Path) -> Result<PathBuf> {
    let variable = |name: &str| {
        std::env::var_os(name)
            .filter(|value| !value.is_empty())
            .map(PathBuf::from)
            .filter(|path| path.is_absolute())
    };
    if let Some(path) = variable("PROVERB_CACHE_DIR") {
        return Ok(path);
    }
    let platform = if cfg!(windows) {
        variable("LOCALAPPDATA").map(|path| path.join("proverb").join("cache"))
    } else if cfg!(target_os = "macos") {
        variable("HOME").map(|path| path.join("Library/Caches/proverb"))
    } else {
        variable("XDG_CACHE_HOME")
            .map(|path| path.join("proverb"))
            .or_else(|| variable("HOME").map(|path| path.join(".cache/proverb")))
    };
    platform.ok_or_else(|| {
        bad(
            script,
            "no per-user cache directory for this script; set PROVERB_CACHE_DIR",
        )
    })
}
