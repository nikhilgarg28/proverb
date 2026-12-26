//! Native libraries that packages name in their manifests, and the flags
//! they add to a link (RFC 0115, `pkg.native.link`).
//!
//! Only a dynamic library in the linker's own search directories is
//! supported so far. The other keys of the rule are refused, because a
//! build that ignored one would link something else than was asked for.

use crate::manifest::{Selected, bad, string, table};
use crate::pipeline::Result;
use std::collections::BTreeMap;
use std::path::Path;
use toml::Table;

/// One `[native.<identity>]` table.
pub struct Library {
    identity: String,
    /// The name given to the linker, as in `-l<link>`.
    link: String,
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
                        "`native.{identity}` needs `link`, the library's name for the linker, \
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
            match string(entry, "kind", path)? {
                None | Some("dynamic") => {}
                Some("static") => return Err(unsupported(path, identity, "kind = \"static\"")),
                Some(kind) => {
                    return Err(bad(
                        path,
                        format!(
                            "`native.{identity}.kind` must be \"dynamic\" or \"static\", \
                             not {kind:?}"
                        ),
                    ));
                }
            }
            for key in entry.keys() {
                match key.as_str() {
                    "link" | "kind" => {}
                    "search" | "headers" => return Err(unsupported(path, identity, key)),
                    _ => return Err(bad(path, format!("unknown key `native.{identity}.{key}`"))),
                }
            }
            Ok(Library {
                identity: identity.clone(),
                link: link.into(),
            })
        })
        .collect()
}

fn unsupported(path: &Path, identity: &str, key: &str) -> crate::pipeline::Failure {
    bad(
        path,
        format!("the package compiler does not support `{key}` in `native.{identity}` yet"),
    )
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
    let mut providers: BTreeMap<&str, (&str, &Path)> = BTreeMap::new();
    let mut arguments = vec![];
    for unit in units {
        for library in &unit.native {
            let provider = (library.link.as_str(), unit.manifest.as_path());
            let first = *providers.entry(&library.identity).or_insert(provider);
            if first.0 != library.link {
                return Err(bad(
                    &unit.manifest,
                    format!(
                        "two packages of this build name different libraries for \
                         `native.{}`: \"{}\" here, and \"{}\" in {}",
                        library.identity,
                        library.link,
                        first.0,
                        first.1.display(),
                    ),
                ));
            }
            let argument = format!("-l{}", library.link);
            if !arguments.contains(&argument) {
                arguments.push(argument);
            }
        }
    }
    Ok(arguments)
}
