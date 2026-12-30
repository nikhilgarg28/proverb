//! `cargo xtask targets`: `crates/target_config/src/targets.txt`, one line
//! for each target that rustc knows, with the facts `rustc --print cfg`
//! gives it, and `processors.txt` beside it, the features of the processors
//! `--target-cpu` names. Run it again to take the targets of a newer rustc.

use proverb_target::{COLUMNS, EVERY, PointerWidth, X86_FEATURES, values_in};
use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

const TARGETS: &str = "compiler/crates/target_config/src/targets.txt";
const PROCESSORS: &str = "compiler/crates/target_config/src/processors.txt";

pub fn write(root: &Path) -> bool {
    let write = |path: &str, text: &str| {
        std::fs::write(root.join(path), text).map_err(|e| format!("{path}: {e}"))
    };
    match processors().and_then(|(processors, features)| {
        let targets = targets(features)?;
        write(PROCESSORS, &processors)?;
        write(TARGETS, &targets)?;
        Ok(targets.lines().filter(|l| !l.starts_with('#')).count())
    }) {
        Ok(targets) => {
            println!("wrote {TARGETS} ({targets} targets) and {PROCESSORS}");
            true
        }
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}

/// The table of processors, and every feature `cfg` may name for one.
fn processors() -> Result<(String, BTreeSet<String>), String> {
    let mut out = String::new();
    let mut every: BTreeSet<String> = X86_FEATURES.iter().map(ToString::to_string).collect();
    let (x86, arm) = ("x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu");
    for (name, arch, triple) in [
        ("x86-64", "x86_64", x86),
        ("x86-64-v2", "x86_64", x86),
        ("x86-64-v3", "x86_64", x86),
        ("x86-64-v4", "x86_64", x86),
        ("generic", "aarch64", arm),
        ("apple-m1", "aarch64", "aarch64-apple-darwin"),
    ] {
        let cpu = format!("target-cpu={name}");
        let facts = rustc(&["--print", "cfg", "--target", triple, "-C", &cpu])?;
        let features = values(&facts, "target_feature");
        every.extend(features.iter().map(ToString::to_string));
        out.push_str(&format!("{name}\t{arch}\t{}\n", features.join(",")));
    }
    Ok((out, every))
}

/// The values of a key in what `rustc --print cfg` prints.
fn values<'a>(facts: &'a str, key: &str) -> Vec<&'a str> {
    facts
        .lines()
        .filter_map(|fact| fact.strip_prefix(key)?.strip_prefix("=\""))
        .filter_map(|value| value.strip_suffix('"'))
        // repeats one of the widths, and follows the pointer width
        .filter(|&value| (key, value) != ("target_has_atomic", "ptr"))
        .collect()
}

fn targets(features: BTreeSet<String>) -> Result<String, String> {
    let version = rustc(&["--version"])?;
    let list = rustc(&["--print", "target-list"])?;
    let triples: Vec<&str> = list.lines().collect();
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    let rows: Vec<Result<Option<Vec<String>>, String>> = std::thread::scope(|scope| {
        let workers: Vec<_> = triples
            .chunks(triples.len().div_ceil(threads).max(1))
            .map(|chunk| scope.spawn(|| chunk.iter().map(|t| row(t)).collect::<Vec<_>>()))
            .collect();
        workers
            .into_iter()
            .flat_map(|w| w.join().expect("a worker does not panic"))
            .collect()
    });
    let rows: Vec<Vec<String>> = rows
        .into_iter()
        .filter_map(Result::transpose)
        .collect::<Result<_, _>>()?;
    let mut every: Vec<String> = (0..COLUMNS.len())
        .map(|at| {
            let cells = rows.iter().flat_map(|row| values_in(COLUMNS[at], &row[at]));
            let mut values: BTreeSet<&str> = cells.collect();
            if COLUMNS[at] == "target_feature" {
                values.extend(features.iter().map(String::as_str));
            }
            values.into_iter().collect::<Vec<_>>().join(",")
        })
        .collect();
    every[0] = EVERY.into();
    let mut out = format!(
        "# Made by `cargo xtask targets` from {}. Do not edit.\n# {}\n",
        version.trim(),
        COLUMNS.join("\t")
    );
    for row in [every].iter().chain(&rows) {
        out.push_str(&row.join("\t"));
        out.push('\n');
    }
    Ok(out)
}

/// The line of one target, or nothing if Proverb has no such pointers.
fn row(triple: &str) -> Result<Option<Vec<String>>, String> {
    let facts = rustc(&["--print", "cfg", "--target", triple])?;
    let columns: Vec<String> = COLUMNS
        .iter()
        .map(|&column| {
            if column == "triple" {
                return triple.to_string();
            }
            values(&facts, column).join(",")
        })
        .collect();
    let width = COLUMNS.iter().position(|&c| c == "target_pointer_width");
    let bits = width.and_then(|at| columns[at].parse().ok());
    let bits: u32 = bits.ok_or_else(|| format!("rustc gives `{triple}` no pointer width"))?;
    Ok(PointerWidth::from_bits(bits).map(|_| columns))
}

fn rustc(args: &[&str]) -> Result<String, String> {
    let output = Command::new("rustc")
        .args(args)
        .output()
        .map_err(|e| format!("rustc: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "rustc {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    String::from_utf8(output.stdout).map_err(|e| format!("rustc {}: {e}", args.join(" ")))
}
