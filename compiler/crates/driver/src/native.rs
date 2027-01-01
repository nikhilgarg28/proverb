//! Native libraries that packages name in their manifests, and the flags
//! they add to a link (RFC 0115, `pkg.native.link`).
//!
//! `headers` is not supported yet. It is refused, because a build that
//! ignored it would read another header than was asked for.

use crate::manifest::{Selected, bad, string, table};
use crate::pipeline::Result;
use std::collections::BTreeMap;
use std::path::{Component, Path, PathBuf};
use toml::Table;

/// One `[native.<identity>]` table.
pub struct Library {
    identity: String,
    /// The name given to the linker, as in `-l<link>`.
    link: String,
    /// `kind = "static"`: the archive is linked into the program.
    archive: bool,
    /// Directories of the package in which the linker looks first.
    search: Vec<PathBuf>,
}

/// The `[native.<identity>]` tables of a manifest.
pub fn read(manifest: &Table, path: &Path) -> Result<Vec<Library>> {
    let Some(libraries) = table(manifest, "native", path)? else {
        return Ok(vec![]);
    };
    libraries
        .iter()
        .map(|(identity, entry)| {
            let entry = entry
                .as_table()
                .ok_or_else(|| bad(path, format!("`native.{identity}` must be a table")))?;
            let link = string(entry, "link", path)?.ok_or_else(|| {
                bad(
                    path,
                    format!(
                        "`native.{identity}` has no `link`, the library's name for the linker, \
                         such as `link = \"{identity}\"`"
                    ),
                )
            })?;
            if !is_name(link) {
                return Err(bad(
                    path,
                    format!(
                        "`native.{identity}.link` must be a library's name, such as \"z\" for \
                         `libz.so`, not {link:?}"
                    ),
                ));
            }
            let archive = match string(entry, "kind", path)? {
                None | Some("dynamic") => false,
                Some("static") => true,
                Some(kind) => {
                    return Err(bad(
                        path,
                        format!(
                            "`native.{identity}.kind` must be \"dynamic\" or \"static\", \
                             not {kind:?}"
                        ),
                    ));
                }
            };
            for key in entry.keys() {
                match key.as_str() {
                    "link" | "kind" | "search" => {}
                    "headers" => {
                        return Err(bad(
                            path,
                            format!(
                                "the package compiler does not support `headers` in \
                                 `native.{identity}` yet"
                            ),
                        ));
                    }
                    _ => return Err(bad(path, format!("unknown key `native.{identity}.{key}`"))),
                }
            }
            Ok(Library {
                identity: identity.clone(),
                link: link.into(),
                archive,
                search: directories(entry, identity, path)?,
            })
        })
        .collect()
}

/// `search`, each directory resolved against the package's own.
fn directories(entry: &Table, identity: &str, manifest: &Path) -> Result<Vec<PathBuf>> {
    let Some(value) = entry.get("search") else {
        return Ok(vec![]);
    };
    let not_strings = || {
        bad(
            manifest,
            format!("`native.{identity}.search` must be a list of directories"),
        )
    };
    let package = manifest.parent().unwrap_or(Path::new("."));
    value
        .as_array()
        .ok_or_else(not_strings)?
        .iter()
        .map(|directory| {
            let directory = directory.as_str().ok_or_else(not_strings)?;
            let outside = || {
                bad(
                    manifest,
                    format!(
                        "`{directory}` is outside the package; `native.{identity}.search` \
                         names directories inside it"
                    ),
                )
            };
            let mut depth = 0usize;
            for part in Path::new(directory).components() {
                match part {
                    Component::Normal(_) => depth += 1,
                    Component::CurDir => {}
                    Component::ParentDir => depth = depth.checked_sub(1).ok_or_else(outside)?,
                    Component::RootDir | Component::Prefix(_) => return Err(outside()),
                }
            }
            let joined = package.join(directory);
            // A symbolic link may lead out of the package too.
            if let (Ok(real), Ok(root)) = (joined.canonicalize(), package.canonicalize())
                && !real.starts_with(root)
            {
                return Err(outside());
            }
            Ok(std::path::absolute(&joined).unwrap_or(joined))
        })
        .collect()
}

/// A name the linker looks up in its directories. A path, or a name that
/// a linker reads as something else, such as `:libz.a`, isn't one.
fn is_name(link: &str) -> bool {
    !link.is_empty()
        && link
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "_-.+".contains(c))
}

/// The linker arguments for the libraries of every package in one linked
/// artifact, each library once. One identity has one provider
/// (`pkg.native.providers`).
pub fn link_arguments(units: &[&Selected]) -> Result<Vec<String>> {
    let mut providers: BTreeMap<&str, (&Library, &Path)> = BTreeMap::new();
    let mut arguments = vec![];
    let mut archives = false;
    for unit in units {
        for library in &unit.native {
            let manifest = unit.manifest.as_path();
            if let Some(&(first, declared)) = providers.get(library.identity.as_str()) {
                let same = declared == manifest
                    || first.link == library.link
                        && first.archive == library.archive
                        && first.search.is_empty()
                        && library.search.is_empty();
                if !same {
                    return Err(bad(
                        manifest,
                        format!(
                            "two providers of the native library `{}`: this package's and the \
                             one in {}. Two tables are the same provider when `link` and `kind` \
                             are equal and neither has `search`",
                            library.identity,
                            declared.display(),
                        ),
                    ));
                }
                continue;
            }
            providers.insert(&library.identity, (library, manifest));
            archives |= library.archive;
            arguments.extend(library.arguments(manifest)?);
        }
    }
    // Archives are read in order, and packages do not say which needs which.
    // The macOS linker does not mind the order.
    if archives && !cfg!(target_os = "macos") {
        arguments.insert(0, "-Wl,--start-group".into());
        arguments.push("-Wl,--end-group".into());
    }
    Ok(arguments)
}

impl Library {
    /// What names this library to the linker. A file found in `search` is
    /// passed by its path, so that one package's directories say nothing
    /// about another's libraries.
    fn arguments(&self, manifest: &Path) -> Result<Vec<String>> {
        let kinds: &[&str] = if self.archive {
            &["a"]
        } else if cfg!(target_os = "macos") {
            &["dylib", "tbd"]
        } else {
            &["so"]
        };
        for directory in &self.search {
            for kind in kinds {
                let file = directory.join(format!("lib{}.{kind}", self.link));
                if file.is_file() {
                    return Ok(vec![file.display().to_string()]);
                }
            }
        }
        let named = format!("-l{}", self.link);
        if !self.archive {
            Ok(vec![named])
        } else if cfg!(target_os = "macos") {
            // The macOS linker takes the dynamic library over the archive.
            Err(bad(
                manifest,
                format!(
                    "`native.{}` is static, and no `search` directory holds `lib{}.a`. On macOS \
                     a static library must be in one",
                    self.identity, self.link,
                ),
            ))
        } else {
            Ok(vec!["-Wl,-Bstatic".into(), named, "-Wl,-Bdynamic".into()])
        }
    }
}
