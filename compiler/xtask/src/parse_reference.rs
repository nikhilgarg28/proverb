//! `cargo xtask lean-compare parse`: the compiler's lexer and parser against
//! the Lean reference written from the grammar (`lean/Reference/Parse`).
//!
//! The texts compared are every Proverb source in the repository (the
//! litmus programs, the package examples, the standard library, the
//! parser's own test cases) and generated text that mixes tokens, broken
//! literals and characters that are not Proverb. For each, the two must
//! give the same tokens, each a kind and the bytes it covers, and the same
//! errors, each a code and the byte its first label starts at. A text the
//! reference says it does not cover (a name with a byte above 127) is
//! counted and left out.

use proverb_syntax::lex::lex;
use serde_json::{Value, json};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn sources(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            sources(&path, ext, out);
        } else if path.extension().is_some_and(|e| e == ext) {
            out.push(path);
        }
    }
}

/// Every Proverb text in the repository, with a name for messages.
fn corpus(root: &Path) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut paths = Vec::new();
    for dir in [
        "litmus",
        "std",
        "compiler/crates/syntax/tests/ui",
        "examples",
    ] {
        sources(&root.join(dir), "prvb", &mut paths);
    }
    paths.sort();
    for p in paths {
        if let Ok(text) = fs::read_to_string(&p) {
            let name = p.strip_prefix(root).unwrap_or(&p).display().to_string();
            out.push((name, text));
        }
    }
    let mut cases = Vec::new();
    sources(&root.join("litmus-packages"), "json", &mut cases);
    cases.sort();
    for p in cases {
        let Some(files) = fs::read_to_string(&p)
            .ok()
            .and_then(|t| serde_json::from_str::<Value>(&t).ok())
            .and_then(|v| v.get("files").cloned())
        else {
            continue;
        };
        for (file, text) in files.as_object().into_iter().flatten() {
            if file.ends_with(".prvb")
                && let Some(text) = text.as_str()
            {
                let name = format!("{}:{file}", p.strip_prefix(root).unwrap_or(&p).display());
                out.push((name, text.to_string()));
            }
        }
    }
    out
}

fn next(seed: &mut u64) -> usize {
    *seed = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    (*seed >> 33) as usize
}

/// Text from pieces chosen to sit on the lexer's boundaries: numbers with
/// and without suffixes and bases, every kind of literal closed and not,
/// escapes good and bad, formatting holes, marks that share a prefix, and
/// text that is not Proverb.
fn generated(count: usize) -> Vec<(String, String)> {
    const PIECES: &[&str] = &[
        "a",
        "_",
        "_x1",
        "fn",
        "Self",
        "self",
        "r",
        "b",
        "f",
        " ",
        "\n",
        "\t",
        "// c\n",
        "0",
        "7u32",
        "1_000",
        "0x1F",
        "0x",
        "0o17",
        "0b102",
        "1.5",
        "1.",
        "1..2",
        "1.max",
        "2e10",
        "2e+3f32",
        "2E-",
        "3f64",
        "0x1f32",
        "4u7",
        "5.0u8",
        "\"s\"",
        "\"a\\n\\\"b\"",
        "\"\\q\"",
        "\"\\x7f\"",
        "\"\\x80\"",
        "\"\\xZ",
        "\"\\u{e9}\"",
        "\"\\u{d800}\"",
        "\"\\u{}\"",
        "\"\\u{_1}\"",
        "\"open",
        "r\"raw\\d\"",
        "r#\"x\"y\"#",
        "r#\"open",
        "b\"\\xff\"",
        "b\"\\u{1}\"",
        "'x'",
        "'\\n'",
        "'\\''",
        "''",
        "'ab'",
        "'a",
        "'\\x41'",
        "b'x'",
        "b'\\xff'",
        "f\"\"",
        "f\"{x}\"",
        "f\"{a.b[i]:>8}\"",
        "f\"{{}}\"",
        "f\"}\"",
        "f\"{x\"",
        "f\"{x",
        "f\"{m::x:?}\"",
        "f\"{(a}\"",
        "f\"{x:\"",
        "=",
        "==",
        "===",
        "==>",
        "!",
        "!=",
        "!==",
        ".",
        "..",
        "..=",
        "...",
        ":",
        "::",
        ":::",
        "-",
        "->",
        "<",
        "<==>",
        ">>=",
        "&&",
        "||",
        "#",
        "@",
        "?",
        "$",
        "~",
        "`",
        "\\",
        "{",
        "}",
        "(",
        ")",
        "[",
        "]",
        ",",
        ";",
        "^=",
        "---proverb\n",
        "---\n",
        "----\n",
        "---toml\n",
        "--- proverb \r\n",
        "\n---",
        "#!run\n",
        "#![x]\n",
        "\u{feff}",
        "[package]\n",
    ];
    let mut seed = 20261209u64;
    (0..count)
        .map(|i| {
            let n = 1 + next(&mut seed) % 12;
            let text: String = (0..n)
                .map(|_| PIECES[next(&mut seed) % PIECES.len()])
                .collect();
            (format!("generated #{i}"), text)
        })
        .collect()
}

fn rust_answer(text: &str) -> Value {
    let lexed = lex(text);
    json!({
        "tokens": lexed.toks.iter().map(|t| json!([t.kind.name(), t.start, t.end])).collect::<Vec<_>>(),
        "errors": lexed.diags.iter().map(|d| json!([d.code.0, d.primary.span.start])).collect::<Vec<_>>(),
    })
}

pub fn compare(root: &Path, filter: Option<&str>, verbose: bool) -> bool {
    let exe = root.join("lean/.lake/build/bin/reference");
    if !exe.is_file() {
        eprintln!("error: build the Lean reference with `cd lean && lake build reference`");
        return false;
    }
    let dir = root.join("compiler/target/reference");
    let mut texts = corpus(root);
    let from_repository = texts.len();
    texts.extend(generated(4000));
    if let Some(only) = filter {
        texts.retain(|(name, _)| name.contains(only));
    }
    let result = (|| -> Result<bool, Box<dyn std::error::Error>> {
        fs::create_dir_all(&dir)?;
        let input = dir.join("lex.in.json");
        let output = dir.join("lex.out.json");
        let inputs: Vec<_> = texts.iter().map(|(_, t)| json!(t)).collect();
        fs::write(&input, serde_json::to_vec(&inputs)?)?;
        if !Command::new(&exe)
            .arg("lex")
            .arg(&input)
            .arg(&output)
            .status()?
            .success()
        {
            return Err("the Lean reference failed".into());
        }
        let answers: Vec<Value> = serde_json::from_slice(&fs::read(&output)?)?;
        let (mut agree, mut uncovered, mut differ) = (0, 0, 0);
        for ((name, text), lean) in texts.iter().zip(&answers) {
            if lean["covered"] != json!(true) {
                uncovered += 1;
                continue;
            }
            let rust = rust_answer(text);
            if rust["tokens"] == lean["tokens"] && rust["errors"] == lean["errors"] {
                agree += 1;
                continue;
            }
            differ += 1;
            if verbose || differ <= 5 {
                eprintln!("differs: {name}\n  text: {text:?}");
                for part in ["tokens", "errors"] {
                    if rust[part] != lean[part] {
                        eprintln!(
                            "  {part}: compiler {}\n  {part}: reference {}",
                            rust[part], lean[part]
                        );
                    }
                }
            }
        }
        println!(
            "lex: {agree} texts agree, {differ} differ, {uncovered} not covered by the reference \
             ({from_repository} from the repository, {} generated)",
            texts.len().saturating_sub(from_repository).min(4000)
        );
        Ok(differ == 0)
    })();
    match result {
        Ok(ok) => ok,
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}
