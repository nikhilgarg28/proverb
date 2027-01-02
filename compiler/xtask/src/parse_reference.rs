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
//!
//! Then trees, read as a source file of a package: on the same texts, on
//! each one changed by one token, and on programs built from the grammar
//! at random (each also changed by one token). A text the compiler parses
//! with no error must get the same tree from the reference, every node and
//! token; a text it reports errors in must get an error from the reference
//! too, with the code and place of one of the compiler's. Texts with
//! errors in their tokens are the lexer's, and left out.

use proverb_syntax::lex::lex;
use proverb_syntax::parse_module;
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
        let trees_agree = compare_trees(&exe, &dir, &texts, verbose)?;
        println!(
            "lex: {agree} texts agree, {differ} differ, {uncovered} not covered by the reference \
             ({from_repository} from the repository, {} generated)",
            texts.len().saturating_sub(from_repository).min(4000)
        );
        Ok(differ == 0 && trees_agree)
    })();
    match result {
        Ok(ok) => ok,
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}

/// Texts one step from a repository text: a token taken out, a token
/// written twice, or a mark put in. Most are not Proverb, and their first
/// error is where the step was.
fn mutants(texts: &[(String, String)], per_text: usize) -> Vec<(String, String)> {
    const INSERTS: &[&str] = &[
        ",", ";", "(", ")", "{", "}", "[", "]", "<", ">", ":", "::", "=", "=>", "->", "@", "#",
        "..", "|", "&", "let", "fn", "if", "else", "match", "pub", "mut", "x", "1", "\"s\"",
    ];
    let mut seed = 20261209u64;
    let mut out = Vec::new();
    for (name, text) in texts {
        let lexed = lex(text);
        if !lexed.diags.is_empty() || lexed.toks.len() < 2 {
            continue;
        }
        let toks = &lexed.toks[..lexed.toks.len() - 1];
        for k in 0..per_text {
            let t = toks[next(&mut seed) % toks.len()];
            let (start, end) = (t.start as usize, t.end as usize);
            let mutated = match next(&mut seed) % 3 {
                0 => format!("{}{}", &text[..start], &text[end..]),
                1 => format!("{}{} {}", &text[..end], " ", &text[start..]),
                _ => format!(
                    "{} {} {}",
                    &text[..start],
                    INSERTS[next(&mut seed) % INSERTS.len()],
                    &text[start..]
                ),
            };
            out.push((format!("{name} (mutant {k})"), mutated));
        }
    }
    out
}

/// The compiler's tree of a text, as the reference prints one, or the
/// code and place of each error it reports.
fn rust_tree(text: &str) -> Value {
    let parsed = parse_module(text);
    if !parsed.diags.is_empty() {
        return json!({
            "errors": parsed.diags.iter().map(|d| json!([d.code.0, d.primary.span.start])).collect::<Vec<_>>(),
        });
    }
    json!({
        "tree": parsed.tree.all().map(|n| {
            let span = n.span();
            json!([n.kind().name(), span.start, span.end, n.end_index()])
        }).collect::<Vec<_>>(),
    })
}

/// Trees: a text the compiler parses gets the same tree from the
/// reference; a text it reports errors in gets an error there too, one of
/// the compiler's. Texts with errors in their tokens are the lexer's, and
/// left out.
fn compare_trees(
    exe: &Path,
    dir: &Path,
    texts: &[(String, String)],
    verbose: bool,
) -> Result<bool, Box<dyn std::error::Error>> {
    let mut all: Vec<(String, String)> = texts.to_vec();
    all.extend(mutants(texts, 2));
    let repository_mutants = all.len() - texts.len();
    let generated = programs(6000);
    // Empty generated programs have no tokens to mutate.
    let grammar_mutants = mutants(&generated, 1);
    let grammar_counts = (generated.len(), grammar_mutants.len());
    all.extend(grammar_mutants);
    all.extend(generated);
    let input = dir.join("parse.in.json");
    let output = dir.join("parse.out.json");
    let inputs: Vec<_> = all.iter().map(|(_, t)| json!(t)).collect();
    fs::write(&input, serde_json::to_vec(&inputs)?)?;
    if !Command::new(exe)
        .arg("parse")
        .arg(&input)
        .arg(&output)
        .status()?
        .success()
    {
        return Err("the Lean reference failed".into());
    }
    let answers: Vec<Value> = serde_json::from_slice(&fs::read(&output)?)?;
    let (mut trees, mut errors, mut uncovered, mut differ) = (0, 0, 0, 0);
    for ((name, text), lean) in all.iter().zip(&answers) {
        if lean["covered"] != json!(true) {
            uncovered += 1;
            continue;
        }
        let rust = rust_tree(text);
        let agree = match (rust.get("tree"), rust.get("errors")) {
            (Some(tree), _) => lean.get("tree") == Some(tree),
            (_, Some(errs)) => lean
                .get("error")
                .is_some_and(|e| errs.as_array().is_some_and(|errs| errs.contains(e))),
            _ => false,
        };
        if agree {
            if rust.get("tree").is_some() {
                trees += 1;
            } else {
                errors += 1;
            }
            continue;
        }
        differ += 1;
        if verbose || differ <= 5 {
            eprintln!("tree differs: {name}\n  text: {text:?}");
            match (rust.get("tree"), lean.get("tree")) {
                (Some(r), Some(l)) => {
                    let (r, l) = (r.as_array().unwrap(), l.as_array().unwrap());
                    let at = r
                        .iter()
                        .zip(l)
                        .position(|(a, b)| a != b)
                        .unwrap_or(r.len().min(l.len()));
                    eprintln!(
                        "  first difference at element {at}: compiler {}, reference {}",
                        r.get(at).map_or("none".into(), |v| v.to_string()),
                        l.get(at).map_or("none".into(), |v| v.to_string())
                    );
                }
                _ => eprintln!(
                    "  compiler {}\n  reference {}",
                    rust.get("errors")
                        .or(rust.get("tree").map(|_| &Value::Null))
                        .cloned()
                        .unwrap_or_default(),
                    lean.get("error").cloned().unwrap_or(json!("a tree")),
                ),
            }
        }
    }
    println!(
        "parse: {trees} trees agree, {errors} rejections agree, {differ} differ, \
         {uncovered} left to the lexer ({} texts: {} the lexer's, {} one step from a repository \
         text, {} programs built from the grammar and {} mutants)",
        all.len(),
        texts.len(),
        repository_mutants,
        grammar_counts.0,
        grammar_counts.1
    );
    Ok(differ == 0)
}

/// Programs built from the grammar's forms at random: declarations of every
/// kind, then types, patterns, statements and expressions nested a few
/// levels deep. Most are Proverb; the compiler's parser says which, and
/// the trees of those are compared.
struct Gen {
    seed: u64,
    depth: usize,
}

impl Gen {
    fn pick(&mut self, n: usize) -> usize {
        next(&mut self.seed) % n
    }

    fn chance(&mut self, percent: usize) -> bool {
        self.pick(100) < percent
    }

    fn one<'a>(&mut self, options: &[&'a str]) -> &'a str {
        options[self.pick(options.len())]
    }

    fn name(&mut self) -> String {
        self.one(&["a", "b", "x", "value", "n", "it", "spec"])
            .to_string()
    }

    fn upper(&mut self) -> String {
        self.one(&["T", "U", "Foo", "Bar", "Vec", "Option"])
            .to_string()
    }

    fn deeper<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.depth += 1;
        let out = f(self);
        self.depth -= 1;
        out
    }

    fn shallow(&self) -> bool {
        self.depth >= 4
    }

    fn list<T>(&mut self, max: usize, mut f: impl FnMut(&mut Self) -> T) -> Vec<T> {
        let n = self.pick(max + 1);
        (0..n).map(|_| f(self)).collect()
    }

    fn comma(&mut self, max: usize, f: impl FnMut(&mut Self) -> String) -> String {
        self.list(max, f).join(", ")
    }

    fn attribute(&mut self) -> String {
        let a = self.one(&[
            "#[test]",
            "#[cfg(x)]",
            "#[cfg(any(a, not(b)))]",
            "#[decreases(n)]",
            "#[decreases(w - 1)]",
            "#[decreases(f(a).len())]",
            "#[decreases(a, b)]",
            "#[decreases()]",
        ]);
        format!("{a} ")
    }

    fn path(&mut self) -> String {
        let mut p = match self.pick(6) {
            0 => format!("::{}", self.name()),
            1 => format!("self::{}", self.name()),
            2 => "Self".to_string(),
            _ => self.upper(),
        };
        if self.chance(30) {
            p = format!("{p}::{}", self.upper());
        }
        p
    }

    /// The trait of a bound, which may fix associated types (`N = U`).
    fn bound(&mut self) -> String {
        if !self.chance(50) {
            return self.upper();
        }
        let args = self.deeper(|g| {
            let mut v = g.list(1, |g| g.ty());
            v.extend(g.list(2, |g| format!("{} = {}", g.upper(), g.ty())));
            v
        });
        format!("{}<{}>", self.path(), args.join(", "))
    }

    fn generic_args(&mut self) -> String {
        let args = self.deeper(|g| {
            let mut v = g.list(2, |g| g.ty());
            if g.chance(20) {
                v.push(g.one(&["4", "-1", "\"s\"", "true", "{ 3 }"]).to_string());
            }
            if g.chance(10) {
                // misplaced: outside a bound
                v.push(format!("{} = {}", g.upper(), g.ty()));
            }
            v
        });
        if args.is_empty() {
            "<T>".into()
        } else {
            format!("<{}>", args.join(", "))
        }
    }

    fn ty(&mut self) -> String {
        if self.shallow() {
            return self.upper();
        }
        self.deeper(|g| match g.pick(18) {
            0 => format!("&{}", g.ty()),
            1 => format!("&mut {}", g.ty()),
            2 => "!".into(),
            3 => format!("@({} == {})", g.name(), g.name()),
            4 => format!("@{}", g.one(&["true", "false", "Ready"])),
            5 => format!("[{}]", g.ty()),
            6 => format!("[{}; 4]", g.ty()),
            7 => format!("({})", g.comma(3, |g| g.ty())),
            8 => format!("fn({}) -> {}", g.comma(2, |g| g.ty()), g.ty()),
            9 => format!("|{}: {}| -> {}", g.name(), g.ty(), g.ty()),
            10 => format!("<{} as {}>::{}", g.ty(), g.upper(), g.upper()),
            11 => format!("{} -> {}", g.upper(), g.ty()),
            12 => format!("{}{}", g.path(), g.generic_args()),
            13 => format!("{}({})", g.upper(), g.comma(2, |g| g.name())),
            // RFC 0057: bounds between a closure type's bars
            14 => format!(
                "|{}| -> {}",
                g.comma(2, |g| match g.pick(4) {
                    0 => format!("{}: {} + ?{}", g.upper(), g.bound(), g.upper()),
                    1 => format!("{}: !{} + {}", g.name(), g.upper(), g.bound()),
                    2 => "!".into(),
                    _ => format!("{}: {}", g.upper(), g.bound()),
                }),
                g.ty()
            ),
            15 => format!("Any<|{}: {}| -> {}>", g.upper(), g.bound(), g.ty()),
            _ => g.path(),
        })
    }

    fn pat(&mut self) -> String {
        if self.shallow() {
            return self.name();
        }
        self.deeper(|g| match g.pick(22) {
            0 => "_".into(),
            1 => g.one(&["1", "-2", "\"s\"", "'c'", "true", "1.5"]).into(),
            2 => format!("mut {}", g.name()),
            3 => format!("&{}", g.pat()),
            4 => format!("({})", g.comma(3, |g| g.pat())),
            5 => format!("{}::{}", g.upper(), g.upper()),
            6 => format!("{}({})", g.upper(), g.comma(3, |g| g.pat())),
            7 => format!("{}({}, ..)", g.upper(), g.pat()),
            8 => format!("{} {{ {}, .. }}", g.upper(), g.name()),
            9 => format!("{} {{ {}: {} }}", g.upper(), g.name(), g.pat()),
            10 => format!(
                "{}({}) @ {}",
                g.upper(),
                g.pat(),
                // RFC 0070: a name for each part's proof
                g.one(&["h", "_", "(h)", "(h, _)", "(a, b,)", "()", "(h, 1)"])
            ),
            11 => format!("::{}::{}", g.name(), g.upper()),
            // RFC 0029: alternatives, ranges, slices, bindings
            12 => format!("{} | {}", g.pat(), g.pat()),
            13 => format!(
                "{}{}{}",
                g.one(&["", "1", "-3", "'a'", "LIMIT", "u8::MAX"]),
                g.one(&["..", "..=", "..."]),
                g.one(&["", "9", "-1", "'z'", "N", "=>"])
            ),
            14 => format!(
                "[{}]",
                g.comma(4, |g| match g.pick(5) {
                    0 => "..".into(),
                    1 => format!("{} @ ..", g.name()),
                    _ => g.pat(),
                })
            ),
            15 => format!("{} @ {}", g.name(), g.pat()),
            16 => format!("({})", g.pat()),
            17 => format!("({}, .., {})", g.pat(), g.pat()),
            // RFC 0057: type arguments in a pattern's path, and names for
            // the hidden types of a trait value
            18 => format!("{}{}({})", g.upper(), g.generic_args(), g.pat()),
            19 => format!(
                "{}::<{}>({})",
                g.upper(),
                g.comma(2, |g| if g.chance(30) { "_".into() } else { g.name() }),
                g.pat()
            ),
            20 => format!(
                "{}{}::<{}>({})",
                g.upper(),
                g.generic_args(),
                g.name(),
                g.pat()
            ),
            21 => format!("{}<{}>::{}({})", g.upper(), g.ty(), g.upper(), g.pat()),
            _ => g.name(),
        })
    }

    fn block(&mut self) -> String {
        if self.shallow() {
            return format!("{{ {} }}", self.name());
        }
        self.deeper(|g| {
            let stmts = g.list(3, |g| g.stmt());
            let tail = if g.chance(60) {
                g.expr()
            } else {
                String::new()
            };
            format!("{{ {} {tail} }}", stmts.join(" "))
        })
    }

    fn stmt(&mut self) -> String {
        match self.pick(11) {
            0 => format!(
                "let {}{}{} = {};",
                self.pat(),
                if self.chance(20) { " # h" } else { "" },
                if self.chance(40) {
                    format!(": {}", self.ty())
                } else {
                    String::new()
                },
                self.expr()
            ),
            1 => format!("let {} # {{ p: q }} = {};", self.name(), self.expr()),
            2 => format!("using {} as {} {}", self.cond(), self.pat(), self.block()),
            3 => format!(
                "{}{} by {}{};",
                self.one(&["let s = ", "x = ", "x += ", "return ", ""]),
                self.expr(),
                self.one(&["h", "_", "linear", "lem(a, b)", "h.0", "(h)", "-h"]),
                self.one(&["", "", " > c", " by g"])
            ),
            4 => ";".into(),
            5 if !self.shallow() => self.deeper(|g| g.item()),
            6 => format!(
                "if {} {} else {}",
                self.condition(),
                self.block(),
                self.block()
            ),
            7 => format!("while {} {}", self.condition(), self.block()),
            10 => format!(
                "let {} = {} else {};",
                self.pat(),
                self.one(&[
                    "m",
                    "f(x)",
                    "(if c { a } else { b })",
                    "if c { a } else { b }"
                ]),
                self.block()
            ),
            8 => format!("{} = {};", self.place(), self.expr()),
            9 => format!(
                "{} {} {};",
                self.place(),
                self.one(&["+=", "-=", "*=", "<<=", ">>=", "|=", "&=", "^=", "%="]),
                self.expr()
            ),
            _ => format!("{};", self.expr()),
        }
    }

    fn place(&mut self) -> String {
        match self.pick(4) {
            0 => format!("{}.{}", self.name(), self.name()),
            1 => format!("{}[{}]", self.name(), self.name()),
            2 => format!("*{}", self.name()),
            _ => self.name(),
        }
    }

    /// The condition of an `if` or a `while`: perhaps `let` links joined by
    /// `&&`, perhaps named (RFC 0029), perhaps misplaced.
    fn condition(&mut self) -> String {
        let link = |g: &mut Gen| {
            if g.chance(40) {
                format!("let {} = {}", g.pat(), g.cond())
            } else {
                g.cond()
            }
        };
        let mut c = link(self);
        while self.chance(40) {
            let op = self.one(&["&&", "&&", "||", "=="]);
            c = format!("{c} {op} {}", link(self));
        }
        match self.pick(8) {
            0 => format!("h: {c}"),
            1 => format!("!({c})"),
            _ => c,
        }
    }

    /// The head of an `if`, `while`, `match`: no struct literal at the top.
    fn cond(&mut self) -> String {
        match self.pick(4) {
            0 => format!("{} < {}", self.name(), self.name()),
            1 => format!("!{}", self.name()),
            2 => format!("{}.{}()", self.name(), self.name()),
            _ => self.name(),
        }
    }

    fn expr(&mut self) -> String {
        if self.shallow() {
            return self.one(&["x", "1", "a.b", "f(x)", "true"]).into();
        }
        self.deeper(|g| match g.pick(40) {
            0 => g
                .one(&["1", "2u8", "1.5", "\"s\"", "'c'", "true", "_", "()"])
                .into(),
            1 => format!("{}::{}", g.upper(), g.name()),
            2 => format!("::{}::{}", g.name(), g.name()),
            3 => format!("{}<{}>({})", g.name(), g.ty(), g.comma(2, |g| g.expr())),
            4 => format!(
                "{} {{ {}: {}, {} }}",
                g.upper(),
                g.name(),
                g.expr(),
                g.name()
            ),
            // RFC 0042: a named condition, where it belongs and elsewhere
            5 if g.chance(30) => format!(
                "({}: {}){}",
                g.one(&["h", "_", "x"]),
                g.expr(),
                g.one(&["", " && b", " || b", " ==> b", " == b"])
            ),
            5 => format!("({}, {})", g.expr(), g.expr()),
            6 => format!("[{}]", g.comma(3, |g| g.expr())),
            7 => format!("[{}; {}]", g.expr(), g.expr()),
            8 => g.block(),
            9 => {
                let mut s = format!("if {} {}", g.condition(), g.block());
                if g.chance(50) {
                    s = format!("{s} else if {} {}", g.condition(), g.block());
                }
                if g.chance(60) {
                    s = format!("{s} else {}", g.block());
                }
                s
            }
            10 => {
                let arms = g.list(3, |g| {
                    let name = if g.chance(20) { "h: " } else { "" };
                    let guard = if g.chance(20) {
                        format!(" if {}", g.cond())
                    } else {
                        String::new()
                    };
                    format!("{name}{}{guard} => {},", g.pat(), g.expr())
                });
                format!("match {} {{ {} }}", g.cond(), arms.join(" "))
            }
            11 => match g.pick(3) {
                0 => {
                    let inputs = match g.pick(3) {
                        0 => String::new(),
                        _ => format!(
                            " [{}]",
                            g.list(3, |g| format!("rax = {}", g.expr())).join(", ")
                        ),
                    };
                    format!("asm x86_64{inputs} {}", g.block())
                }
                _ => format!("{} {}", g.one(&["loop", "try"]), g.block()),
            },
            12 => format!("for {} in {} {}", g.pat(), g.cond(), g.block()),
            13 => format!(
                "using{} {}{} {}",
                g.one(&["", "<k>", "<(j, k)>"]),
                g.one(&[
                    "s",
                    "x.lend()",
                    "(a, b)",
                    "(x as T).lend()",
                    "<T as S>::g()",
                    "{ s }"
                ]),
                g.one(&["", " as r", " as (p, _)", " as mut r", " as Unit::Thing"]),
                g.block()
            ),
            14 => g
                .one(&["return", "return x", "break", "continue", "break 1"])
                .into(),
            15 => format!(
                "{}|{}| {}",
                g.one(&["", "move "]),
                g.comma(2, |g| format!("{}: {}", g.pat(), g.ty())),
                g.expr()
            ),
            16 => format!("|{}| -> {} {}", g.name(), g.ty(), g.block()),
            17 => format!(
                "{} |{}: Nat| {}",
                g.one(&["forall", "exists"]),
                g.name(),
                g.expr()
            ),
            18 => format!(
                "prove!({}) by {}",
                g.expr(),
                g.one(&["compute", "linear", "h", "lemma(x)", "linear(x)"])
            ),
            19 => format!("unfold!({}({}))", g.name(), g.name()),
            20 => format!(
                "{}!({})",
                g.one(&["snap", "model", "final", "held", "assume", "assert", "foo"]),
                g.expr()
            ),
            21 => format!("assert!({}, \"m\")", g.expr()),
            22 => format!("assert_eq!({}, {})", g.expr(), g.expr()),
            23 => g
                .one(&[
                    "cfg!(x)",
                    "cfg!(all(a, b = \"c\"))",
                    "abort!()",
                    "debug!(f\"{x:>8} {{}}\")",
                ])
                .into(),
            24 => format!("f\"a{{{}}}b\"", g.name()),
            25 => format!("{}{}", g.one(&["-", "!", "*", "&", "&mut "]), g.expr()),
            26 => format!("{}..{}", g.expr(), g.expr()),
            27 => g.one(&["..", "..x", "x..", "a..=b"]).into(),
            28 => format!("take {}({})", g.upper(), g.name()),
            // RFC 0036: a proof slot, in parentheses or bare
            34 if g.chance(50) => format!(
                "({} by {}){}",
                g.expr(),
                g.one(&["h", "_", "compute", "linear", "linear.x", "f(h)", "{ h }"]),
                g.one(&["", " + 1", " by g"])
            ),
            31 => {
                // operators side by side, to fix how each groups with the next
                let mut s = g.name();
                for _ in 0..1 + g.pick(3) {
                    let op = g.one(&[
                        "+", "-", "*", "/", "&&", "||", "&", "|", "^", "<<", ">>", "==", "<", "<=",
                        "==>", "<==>", "=", "+=", "..", "as u8 +", ">", ">=", "!=", "===", "!==",
                        "..=",
                    ]);
                    s = format!("{s} {op} {}", g.name());
                }
                s
            }
            29 | 30 => format!(
                "{} {} {}",
                g.expr(),
                g.one(&[
                    "+", "-", "*", "/", "%", "&&", "||", "&", "|", "^", "<<", ">>", "==", "!=",
                    "<", ">", "<=", ">=", "==>", "<==>", "===", "!==",
                ]),
                g.expr()
            ),
            32 => format!("{} as {}", g.expr(), g.one(&["u8", "u32", "T"])),
            33 => format!("{}({})", g.expr(), g.comma(3, |g| g.expr())),
            34 => format!(
                "{}.{}{}({})",
                g.expr(),
                g.name(),
                g.one(&["", "<T>"]),
                g.comma(2, |g| g.expr())
            ),
            35 => format!("{}.{}", g.expr(), g.one(&["x", "0", "len"])),
            36 => format!("{}[{}]?", g.expr(), g.expr()),
            37 => format!("{}#({}){}", g.name(), g.name(), g.one(&["", "#{ p: q }"])),
            38 => format!(
                "{}({}) @ {}",
                g.upper(),
                g.name(),
                g.one(&["h", "_", "(p, q)"])
            ),
            _ => format!("<{} as {}>::{}", g.ty(), g.upper(), g.name()),
        })
    }

    fn generics(&mut self) -> String {
        if !self.chance(40) {
            return String::new();
        }
        let ps = self.deeper(|g| {
            g.list(3, |g| match g.pick(4) {
                0 => format!("const N: {}", g.ty()),
                1 => format!("{}: {} + ?{}", g.upper(), g.bound(), g.upper()),
                2 => format!("{} = {}", g.name(), g.one(&["1", "u8", "{ 2 }"])),
                _ => g.upper(),
            })
        });
        format!("<{}>", ps.join(", "))
    }

    fn vis(&mut self) -> &'static str {
        self.one(&[
            "",
            "",
            "pub ",
            "pub(crate) ",
            "pub(super) ",
            "pub(in self::a) ",
        ])
    }

    fn function(&mut self) -> String {
        let prefix = self.one(&["", "", "logic ", "trusted \"why\" ", "extern "]);
        let mut params: Vec<String> = Vec::new();
        if self.chance(30) {
            params.push(self.one(&["&self", "&mut self", "self", "self: T"]).into());
        }
        params.extend(self.list(3, |g| {
            format!("{}{}: {}", g.one(&["", "mut "]), g.name(), g.ty())
        }));
        let ret = match self.pick(4) {
            0 => format!(" -> {}", self.ty()),
            1 => format!(" -> (r: {})", self.ty()),
            _ => String::new(),
        };
        let wher = if self.chance(15) {
            format!(" where {}: {}", self.upper(), self.bound())
        } else {
            String::new()
        };
        let contract = match self.pick(5) {
            0 => format!(" needs({})", self.comma(2, |g| g.ty())),
            1 => format!(
                " gives(h: @({} < {}) if {}, ..)",
                self.name(),
                self.name(),
                self.name()
            ),
            _ => String::new(),
        };
        let body = if self.chance(15) {
            ";".into()
        } else {
            self.block()
        };
        format!(
            "{prefix}fn {}{}({}){ret}{wher}{contract} {body}",
            self.name(),
            self.generics(),
            params.join(", ")
        )
    }

    /// The written result sets the template category. Each template
    /// holds code with splices. Some forms are wrong on purpose.
    fn macro_item(&mut self) -> String {
        let result = self.one(&["Expr<T>", "Expr<u8>", "Stmts", "u8", "Result<Expr<T>, E>"]);
        let splice = |g: &mut Gen| match g.pick(6) {
            0 | 1 => "$a".to_string(),
            2 => format!("$({})", g.expr()),
            3 => format!("$(m!(`{} + $a`))", g.expr()),
            4 => "$ a".to_string(),
            _ => "$ (a)".to_string(),
        };
        let template = match self.pick(7) {
            0 => format!("`{}`", splice(self)),
            1 => format!("`{} + {}`", splice(self), self.expr()),
            2 => format!("`{}({}, {})`", self.name(), splice(self), splice(self)),
            3 => format!("`{}.{}()`", splice(self), self.name()),
            4 => format!("`{{ let x = {}; x }}`", splice(self)),
            5 => format!("`{} {}`", splice(self), splice(self)),
            _ => format!("`{}", splice(self)),
        };
        let body = match self.pick(4) {
            0 | 1 => template,
            2 => format!("let t = {template}; t"),
            _ => format!("if {} {{ {template} }} else {{ {template} }}", self.expr()),
        };
        format!(
            "{} fn {}{}(a: Expr<T>) -> {result} {{ {body} }}",
            self.one(&["macro", "macro", "macro", "pub macro", "macro unsafe"]),
            self.name(),
            self.generics(),
        )
    }

    fn item(&mut self) -> String {
        let attrs = if self.chance(20) {
            self.attribute()
        } else {
            String::new()
        };
        let vis = self.vis();
        let body = match self.pick(18) {
            0..=2 => self.function(),
            3 => format!(
                "struct {}{} {{ {} }}",
                self.upper(),
                self.generics(),
                self.comma(3, |g| format!("{}{}: {}", g.vis(), g.name(), g.ty()))
            ),
            4 => format!("struct {}({}, {});", self.upper(), self.ty(), self.ty()),
            5 => format!("struct {};", self.upper()),
            6 => format!(
                "perm {}(a: {}) {{ {}: {} }}",
                self.upper(),
                self.ty(),
                self.name(),
                self.ty()
            ),
            7 => format!(
                "#[derive({})] enum {}{} {{ {} }}",
                self.one(&[
                    "Clone, !Copy",
                    "Model(derive(PartialEquiv, Equiv)), Clone",
                    "M(derive(), k)",
                    "Clone(derive(Copy",
                    "M(x(A))",
                ]),
                self.upper(),
                self.generics(),
                self.comma(3, |g| {
                    if g.chance(50) {
                        format!("{}({})", g.upper(), g.comma(2, |g| g.ty()))
                    } else {
                        g.upper()
                    }
                })
            ),
            8 => format!(
                "trait {}: {} {{ {} }}",
                self.upper(),
                self.upper(),
                self.deeper(|g| {
                    let fns = g.list(2, |g| g.function());
                    format!("type A: {}; {}", g.upper(), fns.join(" "))
                })
            ),
            9 => format!(
                "{}impl{} {} for {} {{ {} }}",
                self.one(&["", "derive "]),
                self.generics(),
                self.ty(),
                self.ty(),
                self.deeper(|g| g.list(2, |g| g.function()).join(" "))
            ),
            10 => format!("type {}{} = {};", self.upper(), self.generics(), self.ty()),
            11 => format!(
                "{} {}: {} = {};",
                self.one(&["const", "static", "static mut"]),
                self.name(),
                self.ty(),
                self.expr()
            ),
            12 => format!(
                "prop {}(n: Nat) {{ {} }}",
                self.upper(),
                self.list(2, |g| format!(
                    "{}(m: Nat) => {{ {} }},",
                    g.upper(),
                    g.expr()
                ))
                .join(" ")
            ),
            13 => format!(
                "use {};",
                self.one(&[
                    "a::b",
                    "::dep::x as y",
                    "self::a::{b, c::*}",
                    "super::m::{self, d as _}",
                    "a::*"
                ])
            ),
            14 => format!(
                "mod {} {{ {} }}",
                self.name(),
                self.deeper(|g| g.list(2, |g| g.item()).join(" "))
            ),
            15 | 16 => {
                let head = if self.chance(2) {
                    "spec mod"
                } else {
                    "impl mod"
                };
                if self.chance(2) {
                    format!(
                        "{head} {} {{ {} }}",
                        self.name(),
                        self.deeper(|g| g.list(2, |g| g.item()).join(" "))
                    )
                } else {
                    format!("{head} {};", self.name())
                }
            }
            _ => format!("mod {};", self.name()),
        };
        format!("{attrs}{vis}{body}")
    }
}

// Preserve the original grammar sequence. Add template cases from a
// separate seed so a macro change never replaces an existing input.
fn programs(ordinary: usize) -> Vec<(String, String)> {
    let mut g = Gen { seed: 7, depth: 0 };
    (0..ordinary)
        .map(|i| {
            g.depth = 0;
            let items = g.list(4, |g| g.item());
            (format!("program #{i}"), items.join("\n"))
        })
        .chain(macro_programs(400))
        .collect()
}

fn macro_programs(count: usize) -> Vec<(String, String)> {
    let mut g = Gen { seed: 16, depth: 0 };
    (0..count)
        .map(|i| (format!("macro #{i}"), g.macro_item()))
        .collect()
}
