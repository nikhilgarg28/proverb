//! `cargo xtask std`: the files of the standard library made from a
//! template, one for each integer type.
//!
//! `std/prim/int.template` is Proverb with placeholders. Each placeholder
//! is a name in braces:
//!
//! | | |
//! |---|---|
//! | `{T}` | the type |
//! | `{W}`, `{W1}` | its width in bits, and one less |
//! | `{BYTES}` | its width in bytes |
//! | `{U}`, `{S}` | the unsigned and the signed type of its width |
//! | `{MIN}`, `{MAX}` | its least and greatest values |
//! | `{M}` | its model: `Nat` if unsigned, `Int` if signed |
//!
//! A line `#signed` or `#unsigned` starts lines for one kind of type only,
//! and `#end` ends them. A line that starts with `//#` is a note in the
//! template and is not copied.

use std::fs;
use std::path::{Path, PathBuf};

/// The integer types, with their widths and whether they are signed.
/// On-disk size declarations use the 64-bit instance; package loading
/// specializes them from the same template for the selected target.
const INTS: &[(&str, u32, bool)] = &[
    ("u8", 8, false),
    ("u16", 16, false),
    ("u32", 32, false),
    ("u64", 64, false),
    ("u128", 128, false),
    ("usize", 64, false),
    ("i8", 8, true),
    ("i16", 16, true),
    ("i32", 32, true),
    ("i64", 64, true),
    ("i128", 128, true),
    ("isize", 64, true),
];

fn dir(root: &Path) -> PathBuf {
    root.join("std/prim")
}

/// Every generated file, by its path, with what it should hold.
pub fn render(root: &Path) -> Result<Vec<(PathBuf, String)>, String> {
    let path = dir(root).join("int.template");
    let template = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut generated: Vec<_> = INTS
        .iter()
        .map(|&(name, width, signed)| {
            (
                dir(root).join(format!("{name}.prvb")),
                proverb_std::integer_instance(&template, name, width, signed),
            )
        })
        .collect();
    let names: Vec<_> = INTS
        .iter()
        .map(|(name, _, _)| format!("prim/{name}.prvb"))
        .collect();
    let combined = proverb_std::combined_primitives(
        names
            .iter()
            .zip(&generated)
            .map(|(path, (_, text))| (path.as_str(), text.as_str())),
    );
    generated.push((root.join("std/prim.prvb"), combined));
    Ok(generated)
}

/// Write the generated files.
pub fn write(root: &Path) -> bool {
    match render(root) {
        Ok(files) => {
            for (path, text) in &files {
                if let Err(e) = fs::write(path, text) {
                    eprintln!("error: cannot write {}: {e}", path.display());
                    return false;
                }
            }
            println!("std/prim: {} files from int.template", files.len());
            true
        }
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}

/// The generated files that are missing or differ from what the template
/// makes, for `cargo xtask check`.
pub fn stale(root: &Path) -> Vec<String> {
    match render(root) {
        Ok(files) => files
            .into_iter()
            .filter(|(path, text)| fs::read_to_string(path).ok().as_deref() != Some(text))
            .map(|(path, _)| {
                path.strip_prefix(root)
                    .unwrap_or(&path)
                    .display()
                    .to_string()
            })
            .collect(),
        Err(e) => vec![e],
    }
}

/// Where the compiler's table of the prelude and the specification's
/// (`mod.prelude`) differ: a name each has that the other has not, or has
/// in another module.
pub fn prelude_differs(root: &Path) -> Vec<String> {
    let spec = fs::read_to_string(root.join("spec/16-modules.md")).unwrap_or_default();
    let mut lines = spec.lines().skip_while(|l| l.trim() != "r[mod.prelude]");
    let mut written = std::collections::BTreeSet::new();
    let mut in_table = false;
    for line in lines.by_ref().skip(1) {
        let line = line.trim();
        if !line.starts_with('|') {
            if in_table {
                break;
            }
            continue;
        }
        in_table = true;
        let cells: Vec<&str> = line.trim_matches('|').split('|').map(str::trim).collect();
        let [names, module] = cells.as_slice() else {
            continue;
        };
        let Some(module) = module
            .strip_prefix("`std::")
            .and_then(|m| m.strip_suffix('`'))
        else {
            continue;
        };
        for name in names.split(',').map(|n| n.trim().trim_matches('`')) {
            written.insert((name.to_string(), module.to_string()));
        }
    }
    let compiler: std::collections::BTreeSet<(String, String)> = proverb_resolve::names::PRELUDE
        .iter()
        .map(|(n, m)| (n.to_string(), m.to_string()))
        .collect();
    let mut out = Vec::new();
    if written.is_empty() {
        out.push("the table of `mod.prelude` was not found".to_string());
    }
    for (n, m) in written.difference(&compiler) {
        out.push(format!(
            "`mod.prelude` has `{n}` in `std::{m}`, and the compiler's prelude (compiler/crates/resolve/src/names.rs) does not"
        ));
    }
    for (n, m) in compiler.difference(&written) {
        out.push(format!(
            "the compiler's prelude has `{n}` in `std::{m}`, and `mod.prelude` does not"
        ));
    }
    out
}
