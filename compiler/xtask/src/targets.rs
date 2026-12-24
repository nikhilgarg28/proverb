//! `cargo xtask targets`: `crates/target_config/src/targets.txt`, one line
//! for each target that rustc knows, with the facts `rustc --print cfg`
//! gives it. Run it again to take the targets of a newer rustc.

use proverb_target::{COLUMNS, EVERY, PointerWidth, values_in};
use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

const PATH: &str = "compiler/crates/target_config/src/targets.txt";

pub fn write(root: &Path) -> bool {
    let made = table();
    match made.and_then(|text| {
        std::fs::write(root.join(PATH), &text).map_err(|e| format!("{PATH}: {e}"))?;
        Ok(text.lines().filter(|l| !l.starts_with('#')).count())
    }) {
        Ok(targets) => {
            println!("wrote {PATH}: {targets} targets");
            true
        }
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}

fn table() -> Result<String, String> {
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
            let values: BTreeSet<&str> = cells.collect();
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
            // `ptr` repeats one of the widths and follows the pointer width.
            facts
                .lines()
                .filter_map(|fact| fact.strip_prefix(column)?.strip_prefix("=\""))
                .filter_map(|value| value.strip_suffix('"'))
                .filter(|&value| (column, value) != ("target_has_atomic", "ptr"))
                .collect::<Vec<_>>()
                .join(",")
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
