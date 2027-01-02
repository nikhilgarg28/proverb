//! Repository checks for Proverb. See `AGENTS.md` for when to run each.

mod archgen;
mod backend_bench;
mod bench;
mod chapter13_corpus;
mod configuration_reference;
mod core_input;
mod decisions;
#[path = "../../crates/resolve/tests/common/fixture.rs"]
mod fixture;
mod frames;
mod instances;
mod instructions;
mod lean_erase;
mod messages;
mod move_references;
mod package_matrix;
mod parse_reference;
mod pipeline;
mod proof_kernel;
mod proof_library;
mod questions;
mod reference;
pub(crate) mod repo;
mod rfc;
mod runtime;
mod rust_bridge;
mod stdgen;
mod syntax_fmt;
mod targets;
mod term_store;
mod tuned;
mod unfolding;

use repo::{Example, Outcome};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::{Command, ExitCode};

/// The allocator `proverb` uses, so that a benchmark measures what it runs.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let root = repo::root();
    let ok = match args.first().map(String::as_str) {
        Some("check") => check(&root),
        Some("context") => match args.get(1) {
            Some(id) => context(&root, id),
            None => usage(),
        },
        Some("coverage") => coverage(&root, args.iter().any(|a| a == "--all")),
        Some("decisions") => decisions::write(&root),
        Some("questions") => questions::write(&root),
        Some("messages") => messages::check(&root, args.iter().any(|a| a == "--record")),
        Some("rfcs") => rfc::list(&root),
        Some("std") => stdgen::write(&root),
        Some("targets") => targets::write(&root),
        Some("pr-check") => {
            let base = flag(&args, "--base").unwrap_or_else(|| "origin/main".to_string());
            pr_check(
                &root,
                &base,
                args.iter().any(|a| a == "--allow-expectation-changes"),
                args.iter().any(|a| a == "--allow-design-and-build"),
            )
        }
        Some("move-references") => move_references::run(&root, &args[1..]),
        Some("shared-input") => match args.get(1) {
            Some(out) => reference::shared_input(
                &root,
                std::path::Path::new(out),
                flag(&args, "--only").as_deref(),
                args.iter().any(|arg| arg == "--fixtures"),
                flag(&args, "--directory")
                    .as_deref()
                    .map(std::path::Path::new),
            ),
            None => usage(),
        },
        Some("shared-lower") => match (args.get(1), args.get(2)) {
            (Some(list), Some(out)) => reference::shared_lower(
                &root,
                std::path::Path::new(list),
                std::path::Path::new(out),
            ),
            _ => usage(),
        },
        Some("shared-library") => match args.get(1) {
            Some(out) => reference::shared_library(std::path::Path::new(out)),
            None => usage(),
        },
        Some("shared-check") => match (args.get(1), args.get(2)) {
            (Some(list), Some(out)) => reference::shared_check(
                std::path::Path::new(list),
                std::path::Path::new(out),
                flag(&args, "--jobs")
                    .and_then(|x| x.parse().ok())
                    .unwrap_or(0),
            ),
            _ => usage(),
        },
        Some("lean-compare") => match args.get(1) {
            Some(stage) if stage == "erase" => lean_erase::compare(
                &root,
                flag(&args, "--only").as_deref(),
                args.iter().any(|a| a == "--units"),
                args.iter().any(|a| a == "--verbose"),
            ),
            Some(stage) if stage == "instances" => instances::compare(
                &root,
                flag(&args, "--only").as_deref(),
                args.iter().any(|a| a == "--verbose"),
            ),
            Some(stage) => {
                let bits = flag(&args, "--pointer-bits");
                if (args.iter().any(|a| a == "--pointer-bits") && bits.is_none())
                    || bits
                        .as_ref()
                        .is_some_and(|b| stage != "types" || !["32", "64"].contains(&b.as_str()))
                {
                    eprintln!("error: `--pointer-bits` is 32 or 64, for the stage `types`");
                    std::process::exit(2);
                }
                // a file that lists changed files, one to a line
                let changed =
                    flag(&args, "--changed").map(|list| match std::fs::read_to_string(&list) {
                        Ok(text) => text.lines().map(str::to_string).collect::<Vec<_>>(),
                        Err(e) => {
                            eprintln!("error: cannot read {list}: {e}");
                            std::process::exit(2);
                        }
                    });
                if args.iter().any(|a| a == "--changed")
                    && (changed.is_none() || !["types", "resolve"].contains(&stage.as_str()))
                {
                    eprintln!(
                        "error: `--changed` takes a file, for the stages `types` and `resolve`"
                    );
                    std::process::exit(2);
                }
                reference::compare(
                    &root,
                    stage,
                    flag(&args, "--only").as_deref(),
                    args.iter().any(|a| a == "--verbose"),
                    bits.map(|b| b.parse().expect("it is 32 or 64")),
                    changed.as_deref(),
                )
            }
            None => usage(),
        },
        Some("diff-unfolding") => unfolding::compare(&root),
        Some("diff-store") => term_store::compare(
            &root,
            flag(&args, "--fuzz")
                .and_then(|n| n.parse().ok())
                .unwrap_or(2000),
            flag(&args, "--damage")
                .and_then(|n| n.parse().ok())
                .unwrap_or(4000),
        ),
        Some("diff-frames") => frames::compare(
            &root,
            flag(&args, "--fuzz")
                .and_then(|n| n.parse().ok())
                .unwrap_or(4000),
            flag(&args, "--seed")
                .and_then(|n| n.parse().ok())
                .unwrap_or(0),
        ),
        Some("diff-proof") => proof_kernel::compare(
            &root,
            flag(&args, "--fuzz")
                .and_then(|n| n.parse().ok())
                .unwrap_or(2000),
        ),
        Some("diff-instructions") => {
            let seed = flag(&args, "--seed").and_then(|n| n.parse().ok());
            instructions::compare(&root, seed.unwrap_or(0))
        }
        Some("diff-library") => proof_library::compare(&root),
        Some("diff-programs") => {
            proof_library::compare_programs(&root, flag(&args, "--only").as_deref())
        }
        Some("diff-run") if args.iter().any(|a| a == "--fuzz") => {
            let number = |name: &str, default: u64| match flag(&args, name) {
                None => Some(default),
                Some(n) => n.parse().ok(),
            };
            match (number("--fuzz", 0), number("--seed", 0)) {
                (Some(count), Some(seed)) if count > 0 => runtime::fuzz(&root, seed, count),
                _ => usage(),
            }
        }
        Some("diff-run") => {
            let corpus = args
                .iter()
                .position(|a| a == "--corpus")
                .and_then(|i| args.get(i + 1))
                .map(|d| root.join(d));
            runtime::compare_core(&root, corpus.as_deref())
        }
        Some("package-matrix") if args.len() >= 2 => {
            package_matrix::run(&root, &args[1], &args[2..]).unwrap_or_else(|e| {
                eprintln!("package-matrix: {e}");
                false
            })
        }
        Some("pipeline") => pipeline::pipeline(&root),
        Some("bench-backends") => backend_bench::launch(&root, &args[1..]),
        Some("bench-backends-run") => backend_bench::run(&root, &args[1..]),
        Some("bench") => bench::launch(&root, &args[1..]),
        Some("bench-run") => bench::run(
            &root,
            args.iter().any(|a| a == "--record"),
            &flag(&args, "--note").unwrap_or_default(),
            flag(&args, "--only").as_deref(),
        ),
        Some("tuned-build") => tuned::build(&root),
        Some("rust-bridge") => rust_bridge::build(&root),
        Some("bench-one") => bench::one(&args[1..]),
        Some("bench-gate") => bench::launch_gate(&root, &args[1..]),
        Some("bench-gate-run") => bench::gate(
            &root,
            &flag(&args, "--base").unwrap_or_else(|| "origin/main".to_string()),
            flag(&args, "--limit")
                .and_then(|l| l.parse().ok())
                .unwrap_or(5.0),
        ),
        _ => usage(),
    };
    if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn flag(args: &[String], name: &str) -> Option<String> {
    args.iter()
        .position(|a| a == name)
        .and_then(|i| args.get(i + 1))
        .cloned()
}

fn usage() -> bool {
    eprintln!(
        "usage: cargo xtask <command>\n\n\
         \x20 check                     every repository check\n\
         \x20 context <rule-id>         a rule with its examples and issues; a prefix lists all under it\n\
         \x20 coverage [--all]          rules without examples; what happens to error marks\n\
         \x20 decisions                 write design/decisions/README.md, the index of owner decisions
         \x20 messages [--record]       diagnostics use no word of diagnostics/banned-words.txt\n\
         \x20 questions                 write QUESTIONS.md: every open question for the owner\n\
         \x20 rfcs                      list numbered RFCs and their decision status\n\
         \x20 std                       write std/prim's integer files from int.template\n\
         \x20 targets                   write the table of targets from what rustc says of them\n\
         \x20 package-matrix <compiler> [--script|--test] [prefix]   compare checks and errors\n\
         \x20 pr-check [--base <ref>]   the guards on a pull request\n\
         \x20 diff-proof [--fuzz <n>] explicit proofs against Lean kernel\n\
         \x20 diff-library           every logical declaration of std, proofs included, checked by Lean's kernel\n\
         \x20 diff-programs [--only <text>]  the same for each example program that checks, after std\n\
         \x20 diff-store [--fuzz <n>] [--damage <n>] stored kernel terms against Lean\n\
         \x20 diff-instructions [--seed <s>]  contracts of foundation::arch against this CPU\n\
         \x20 diff-frames [--fuzz <n>] [--seed <s>] frames of functions that may wait, for n random ones, against Lean's check\n\
         \x20 diff-unfolding         logical body access against Lean\n\
         \x20 diff-run [--core] [--corpus <dir>]  litmus-chapter13 mains: erasure and C, Cranelift, LLVM against Lean's run\n\
         \x20 diff-run --fuzz <n> [--seed <s>]   the same for n random programs, from seed s (default 0)\n\
         \x20 shared-input <output.json> [--only <text>] [--fixtures] [--directory <path>]\n\
         \x20 shared-lower <case-list.json> <output.json>\n\
         \x20 shared-library <output.json>\n\
         \x20 shared-check <case-list.json> <output.json> [--jobs <n>]\n\
         \x20 move-references [--write] [--say] [<path>... | --std]\n\
         \x20     find what will change its meaning once a borrowed name is the borrow;\n\
         \x20     --write rewrites each program that stays the same, or with --std the library\n\
         \x20 lean-compare <stage> [--only <text>] [--verbose]\n\
         \x20                           a stage against its Lean reference (resolve, types, instances, ..);\n\
         \x20                           types: for both pointer widths, or --pointer-bits 32 or 64\n\
         \x20 bench [--record] [--note <text>] [--only <program>]\n\
         \x20                           time the core checker; --record adds to perf/log.jsonl\n\
         \x20 bench-backends [--functions N] [--units N] [--threads N] [--runs N] [--record] [--note TEXT]\n\
         \x20                           erasure, preparation, C/Cranelift codegen, C compilation and linking\n\
         \x20 bench-gate [--base <ref>] [--limit <percent>]\n\
         \x20                           instructions executed by the core checker, against a base\n\
         \x20 rust-bridge               the program that `proverb` needs for Rust crates, put beside each `proverb` built here\n\
         \x20 tuned-build               a release `proverb` built twice, the second time for what the first one spent its time on"
    );
    false
}

#[derive(Default)]
struct Report {
    errors: Vec<String>,
    warnings: Vec<String>,
}

impl Report {
    fn error(&mut self, at: &str, what: impl AsRef<str>) {
        self.errors.push(format!("{at}: {}", what.as_ref()));
    }
    fn warn(&mut self, what: impl AsRef<str>) {
        self.warnings.push(what.as_ref().to_string());
    }
}

fn valid_name(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with('-')
        && !name.ends_with('-')
        && name
            .chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-')
}

/// The examples of a diagnostics page: what follows `proverb ` on the line
/// that opens the fence (`reject Pnnnn` or `check`), and the program.
fn page_examples(text: &str) -> Vec<(&str, &str)> {
    fenced_examples(text, "```proverb ")
}

fn fenced_examples<'a>(text: &'a str, prefix: &str) -> Vec<(&'a str, &'a str)> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(at) = rest.find(prefix) {
        let after = &rest[at + prefix.len()..];
        let Some((kind, body)) = after.split_once('\n') else {
            break;
        };
        let Some(end) = body.find("```") else { break };
        out.push((kind.trim(), &body[..end]));
        rest = &body[end + 3..];
    }
    out
}

fn valid_code(code: &str) -> bool {
    code.len() == 5
        && (code.starts_with('P') || code.starts_with('W'))
        && code[1..].chars().all(|c| c.is_ascii_digit())
}

fn check(root: &Path) -> bool {
    let mut r = Report {
        errors: Vec::new(),
        warnings: Vec::new(),
    };
    let rules = repo::rules(root);
    let examples = repo::examples(root);
    let issues = repo::issues(root);
    rfc::check(root, &rules, &examples, &mut r);

    // Rules.
    let mut seen = BTreeMap::new();
    for rule in &rules {
        let at = format!("{}:{}", rule.file, rule.line);
        if !repo::valid_rule_id(&rule.id) {
            r.error(&at, format!("`{}` is not a valid rule identifier", rule.id));
        }
        if rule.text.trim().is_empty() {
            r.error(&at, format!("rule `{}` has no text", rule.id));
        }
        if let Some(first) = seen.insert(rule.id.clone(), at.clone()) {
            r.error(
                &at,
                format!("rule `{}` is already defined at {first}", rule.id),
            );
        }
    }
    let rule_ids: BTreeSet<&str> = rules.iter().map(|x| x.id.as_str()).collect();
    let issue_names: BTreeSet<&str> = issues.iter().map(|x| x.name.as_str()).collect();
    let pages: BTreeSet<String> = repo::files(&root.join("diagnostics"), "md")
        .iter()
        .filter_map(|p| p.file_stem().map(|s| s.to_string_lossy().to_string()))
        .collect();

    // Litmus examples.
    let mut questions: BTreeMap<(String, String), String> = BTreeMap::new();
    for ex in &examples {
        let at = ex.path.as_str();
        // An example parses, unless it is rejected for its syntax: then it
        // marks the parser's error, P00xx, on the line it is reported.
        let text = fs::read_to_string(root.join(at)).unwrap_or_default();
        let source = proverb_syntax::Source::new(at, &text);
        let parsed: Vec<(String, usize, String)> = proverb_syntax::parse(&text)
            .diags
            .iter()
            .map(|d| {
                let line = source.line_col(d.primary.span.start).0;
                (d.code.to_string(), line, d.message.clone())
            })
            .collect();
        let syntax_marks: Vec<(String, usize)> = ex
            .errors
            .iter()
            .filter_map(|e| Some((e.code.clone()?, e.line)))
            .filter(|(code, _)| code.starts_with("P00"))
            .collect();
        if syntax_marks.is_empty() {
            if let Some((code, line, message)) = parsed.first() {
                r.error(
                    at,
                    format!("line {line}: does not parse: {message} ({code})"),
                );
            }
        } else if ex.outcome != Some(repo::Outcome::Reject) {
            r.error(at, "only a rejected example marks a syntax error");
        } else {
            for (code, line) in &syntax_marks {
                if !parsed.iter().any(|(c, l, _)| c == code && l == line) {
                    r.error(
                        at,
                        format!("line {line}: the parser does not report {code} here"),
                    );
                }
            }
        }
        for p in &ex.problems {
            r.error(at, p);
        }
        if ex.path.matches('/').count() != 2 {
            r.error(at, "an example lives in `litmus/<topic>/`");
        }
        if !valid_name(&ex.topic) || !valid_name(&ex.name) {
            r.error(at, "topic and name are lowercase words joined by hyphens");
        }
        let Some(outcome) = &ex.outcome else {
            r.error(
                at,
                "the file name must be `<name>.<accept|reject|open>.prvb`",
            );
            continue;
        };
        match &ex.question {
            None => r.error(at, "missing `//~ question:`"),
            Some(q) => {
                if let Some(other) =
                    questions.insert((ex.topic.clone(), q.to_lowercase()), ex.path.clone())
                {
                    r.error(at, format!("asks the same question as {other}"));
                }
            }
        }
        for id in &ex.spec {
            if !rule_ids.contains(id.as_str()) {
                r.error(at, format!("cites `{id}`, which is not a rule"));
            }
        }
        match outcome {
            Outcome::Open => match &ex.issue {
                None => r.error(
                    at,
                    "an open example names the issue that will decide it with `//~ issue:`",
                ),
                Some(i) if !issue_names.contains(i.as_str()) => {
                    r.error(at, format!("names issue `{i}`, which does not exist"))
                }
                _ => {}
            },
            Outcome::Accept => {
                if ex.spec.is_empty() {
                    r.error(at, "a decided example cites a rule with `//~ spec:`");
                }
                if !ex.errors.is_empty() {
                    r.error(at, "an accepted example expects no error");
                }
                if !ex.if_run.is_empty() {
                    r.error(at, "`//~ if-run:` belongs on a rejected example");
                }
            }
            Outcome::Reject => {
                if ex.spec.is_empty() {
                    r.error(at, "a decided example cites a rule with `//~ spec:`");
                }
                if !ex.runs.is_empty() {
                    r.error(at, "a rejected example never runs; use `//~ if-run:`");
                }
            }
        }
        if ex.outcome == Some(Outcome::Reject) && ex.errors.is_empty() {
            r.error(
                at,
                "a rejected example marks the error with `//~ error[Pnnnn]:`",
            );
        }
        for e in &ex.errors {
            let Some(code) = &e.code else {
                r.error(
                    at,
                    format!(
                        "line {}: an error mark names its code, `//~ error[Pnnnn]:`; \
                         a code no stage reports yet is planned (diagnostics/README.md)",
                        e.line
                    ),
                );
                continue;
            };
            if !valid_code(code) {
                r.error(
                    at,
                    format!("line {}: `{code}` is not an error code", e.line),
                );
            } else if !pages.contains(code) {
                r.error(
                    at,
                    format!(
                        "line {}: error code {code} has no page in diagnostics/",
                        e.line
                    ),
                );
            }
            if e.text.is_empty() {
                r.error(
                    at,
                    format!(
                        "line {}: an error annotation says what the error is",
                        e.line
                    ),
                );
            }
        }
    }

    // Issues.
    for issue in &issues {
        let at = format!("issues/{}.md", issue.name);
        if !valid_name(&issue.name) {
            r.error(&at, "an issue's name is lowercase words joined by hyphens");
        }
        if issue.title.is_empty() {
            r.error(&at, "missing title");
        }
        match issue.fields.get("Kind").map(String::as_str) {
            Some("decision" | "design" | "task" | "soundness") => {}
            other => r.error(
                &at,
                format!("Kind is {other:?}; expected decision, design, task or soundness"),
            ),
        }
        match issue.fields.get("Status").map(String::as_str) {
            Some("open" | "later") => {}
            Some("closed") => {
                if !issue.fields.contains_key("Closed by") {
                    r.error(&at, "a closed issue has a `Closed by` line");
                }
            }
            other => r.error(
                &at,
                format!("Status is {other:?}; expected open, later or closed"),
            ),
        }
        if let Some(named) = issue.fields.get("Rules") {
            for id in repo::rules_named(named) {
                if !rule_ids.contains(id.as_str()) {
                    r.error(&at, format!("names `{id}`, which is not a rule"));
                }
            }
        }
        if !issue.has_log {
            r.error(&at, "the last section is `## Log`");
        }
    }

    // Diagnostics pages.
    for page in &pages {
        if page == "README" {
            continue;
        }
        let at = format!("diagnostics/{page}.md");
        if !valid_code(page) {
            r.error(&at, "a page is named for its code, `Pnnnn.md`");
            continue;
        }
        let text = fs::read_to_string(root.join(&at)).unwrap_or_default();
        if !text.starts_with(&format!("# {page}: ")) {
            r.error(&at, format!("the title is `# {page}: <meaning>`"));
        }
        // A planned code is one no stage reports yet: its page shows the
        // error, and its examples wait for the stage that will report it.
        if text.contains("- **Status:** planned") {
            if !text.contains(&format!("proverb reject {page}")) {
                r.error(
                    &at,
                    "a page shows the error with a `proverb reject` example",
                );
            }
            continue;
        }
        // An internal code reports a compiler bug (P0906, RFC 0056): no
        // program can show it.
        if !text.contains(&format!("proverb reject {page}"))
            && !text.contains(&format!("core reject {page}"))
            && !text.contains(&format!("cli reject {page}"))
            && !text.contains("- **Status:** retired")
            && !text.contains("- **Status:** internal")
        {
            r.error(
                &at,
                "a page shows the error with a `proverb reject` example",
            );
        }
        // Run the examples through the stages that exist: the parser,
        // whose codes are those below P0100, name resolution, whose codes
        // are P0100 to P0199, type checking, whose codes are P0200 to
        // P0299, and elaboration, whose codes are P0300 to P0399.
        let number = page[1..].parse::<u16>().unwrap_or(u16::MAX);
        let target = text
            .lines()
            .find_map(|line| line.strip_prefix("- **Target:** "))
            .map_or_else(
                || Ok(proverb_target::Target::host()),
                |triple| proverb_target::Target::from_triple(triple.trim()),
            );
        let target = match target {
            Ok(target) => target,
            Err(error) => {
                r.error(&at, error);
                continue;
            }
        };
        for (kind, code) in fenced_examples(&text, "```core ") {
            let result = (|| -> Result<(), &'static str> {
                let p = core_input::PreludeProgram::parse(code).map_err(|_| "P0900")?;
                let mut st = p.store();
                let checked = proverb_erase::chapter13::Checked13::new(&mut st, &p.program)
                    .map_err(|_| "P0900")?;
                let ir =
                    proverb_erase::chapter13::erase(&checked, proverb_target::Target::LITTLE_64, 1)
                        .map_err(|_| "P0901")?;
                proverb_backend_c::emit(&ir, &proverb_backend_c::Options::model_memory())
                    .map_err(|_| "P0901")?;
                Ok(())
            })();
            let expected = kind.strip_prefix("reject ");
            if expected.is_some_and(|want| want != page) || result.err() != expected {
                r.error(&at, format!("core example expected {kind}, got {result:?}"));
            }
        }
        for (kind, code) in page_examples(&text) {
            let codes_of = |diags: &[proverb_syntax::Diagnostic]| {
                let mut found: Vec<String> = diags.iter().map(|d| d.code.to_string()).collect();
                found.sort();
                found.dedup();
                found
            };
            // configuration selection is part of reading a file: it reports
            // the attributes that are not Proverb's (`syntax.attr`)
            let syntax = {
                use proverb_syntax::configuration::{Atom, Configuration, select};
                let configuration = Configuration {
                    declared: [Atom::Flag("test".into())].into(),
                    enabled: Default::default(),
                };
                codes_of(&select(proverb_syntax::parse(code), code, &configuration).diags)
            };
            let all = {
                use proverb_testkit::litmus;
                let mut errors: Vec<_> = if number >= 300
                    || matches!(
                        number,
                        207 | 224 | 227 | 230 | 231 | 237 | 239 | 256 | 262 | 267 | 291
                    ) {
                    litmus::report_for_target(code, target)
                        .all()
                        .map(|e| e.code.clone())
                        .collect()
                } else {
                    litmus::front_end_for_target(code, target)
                        .into_iter()
                        .map(|e| e.code)
                        .collect()
                };
                errors.sort();
                errors.dedup();
                errors
            };
            match kind.strip_prefix("reject ") {
                Some(want) if want != page => r.error(
                    &at,
                    format!("a `reject {want}` example is on the page of another code"),
                ),
                // an example of a syntax error is not held to resolve
                Some(_) if number < 100 && syntax != [page.as_str()] => r.error(
                    &at,
                    format!("its `reject` example is reported as {syntax:?}, not as {page} alone"),
                ),
                Some(_) if number >= 100 && all != [page.as_str()] => r.error(
                    &at,
                    format!("its `reject` example is reported as {all:?}, not as {page} alone"),
                ),
                Some(_) => {}
                None if !all.is_empty() => {
                    r.error(&at, format!("a `check` example is rejected with {all:?}"))
                }
                None => {}
            }
        }
    }
    let reported: Vec<proverb_syntax::Code> = proverb_syntax::codes::ALL
        .iter()
        .chain(proverb_resolve::codes::ALL)
        .chain(proverb_types::codes::ALL)
        .chain(proverb_elab::codes::ALL)
        .chain(proverb_types::codes::CHAPTER13_ONLY)
        .chain([proverb_elab::from_typed::UNUSED_NEED].iter())
        .chain(
            [
                proverb_syntax::Code(900),
                proverb_syntax::Code(901),
                proverb_syntax::Code(902),
                proverb_syntax::Code(903),
                proverb_c_headers::HEADER_UNAVAILABLE,
                proverb_c_headers::HEADER_MISMATCH,
            ]
            .iter(),
        )
        .copied()
        .collect();
    for code in &reported {
        if !pages.contains(&code.to_string()) {
            r.error(
                "diagnostics/",
                format!("the compiler reports {code}, which has no page"),
            );
        }
    }
    for page in pages.iter().filter(|p| valid_code(p)) {
        let n: u16 = page[1..].parse().unwrap_or(u16::MAX);
        let known = reported.iter().any(|c| c.to_string() == *page);
        let text =
            fs::read_to_string(root.join(format!("diagnostics/{page}.md"))).unwrap_or_default();
        let planned = text.contains("- **Status:** planned");
        if n < 400 && !known && !planned && !text.contains("- **Status:** retired") {
            r.error(
                &format!("diagnostics/{page}.md"),
                "no stage reports this code, and the page is not marked planned or retired",
            );
        }
        if known && planned {
            r.error(
                &format!("diagnostics/{page}.md"),
                "a stage reports this code: it is no longer planned",
            );
        }
    }

    // The integer files of the standard library are what the template makes.
    for path in stdgen::stale(root) {
        r.error(
            &path,
            "out of date with its template: run `cargo xtask std`",
        );
    }

    // The compiler's prelude is the specification's.
    for e in stdgen::prelude_differs(root) {
        r.error("spec/16-modules.md", e);
    }

    // The declarations the specification quotes are the library's.
    for (chapter, e) in stdgen::quotes_differ(root) {
        r.error(chapter, e);
    }

    // The decision register.
    decisions::check(root, &mut r);

    // Design records.
    for path in repo::files(&root.join("design"), "md") {
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        if name == "README.md"
            || name == "TRUST.md"
            || path.starts_with(root.join("design/rfcs"))
            || path.starts_with(root.join(decisions::DIR))
        {
            continue;
        }
        let text = fs::read_to_string(&path).unwrap_or_default();
        let status = text.lines().find_map(|l| l.strip_prefix("- **Status:** "));
        match status {
            Some("proposed" | "accepted" | "parked" | "superseded" | "study") => {}
            other => r.error(
                &repo::rel(root, &path),
                format!("Status is {other:?}; see design/README.md"),
            ),
        }
    }

    // The model's table of rules.
    for id in repo::model_status(root).keys() {
        if !rule_ids.contains(id.as_str()) {
            r.error(
                "lean/RULES.tsv",
                format!("names `{id}`, which is not a rule"),
            );
        }
    }

    // Backlog, as warnings.
    let coverage_examples = rfc::all_examples(root);
    let cited: BTreeSet<&str> = coverage_examples
        .iter()
        .filter(|e| e.outcome != Some(Outcome::Open))
        .flat_map(|e| e.spec.iter().map(String::as_str))
        .collect();
    let uncited = rule_ids.iter().filter(|id| !cited.contains(*id)).count();
    if uncited > 0 {
        r.warn(format!(
            "{uncited} of {} rules have no decided example (cargo xtask coverage)",
            rule_ids.len()
        ));
    }
    for w in &r.warnings {
        eprintln!("warning: {w}");
    }
    for e in &r.errors {
        eprintln!("error: {e}");
    }
    println!(
        "checked {} rules, {} examples, {} issues: {} errors, {} warnings",
        rules.len(),
        examples.len(),
        issues.len(),
        r.errors.len(),
        r.warnings.len()
    );
    let messages = messages::check(root, false);
    r.errors.is_empty() && messages
}

fn context(root: &Path, id: &str) -> bool {
    let rules = repo::rules(root);
    let prefix = format!("{id}.");
    let found: Vec<_> = rules
        .iter()
        .filter(|r| r.id == id || r.id.starts_with(&prefix))
        .collect();
    if found.is_empty() {
        eprintln!("no rule is `{id}` or begins with `{id}.`");
        return false;
    }
    let examples = rfc::all_examples(root);
    let issues = repo::issues(root);
    let model = repo::model_status(root);
    let rfcs = rfc::read(root, &mut Report::default());
    for rule in found {
        println!("r[{}]  ({}:{})", rule.id, rule.file, rule.line);
        println!("  authority: {}", rfc::authority(&rfcs, &rule.id));
        for line in rule.text.lines() {
            println!("    {line}");
        }
        let model_line = match model.get(&rule.id) {
            Some((status, at)) => format!("{status} ({at})"),
            None => "not recorded in the model coverage index".to_string(),
        };
        println!("  model:    {model_line}");
        let compiler_line = if rule.id == "logic.prop.forall" {
            "logical source elaboration handles represented carriers, contextual proof closures and explicit applications; dependent proof binders are supported, constant proof domains still need source provenance (compiler/crates/core/PROOF_KERNEL.md)"
        } else if model.contains_key(&rule.id) && rule.id.starts_with("core.") {
            "the core checker implements it and is compared with the model (cargo xtask diff-core); source-stage coverage is recorded separately"
        } else {
            "source-stage coverage is not recorded in this index; consult compiler documentation and tests"
        };
        println!("  compiler: {compiler_line}");
        for (label, outcome) in [
            ("accept", Outcome::Accept),
            ("reject", Outcome::Reject),
            ("open", Outcome::Open),
        ] {
            for ex in examples
                .iter()
                .filter(|e| e.outcome.as_ref() == Some(&outcome) && e.spec.contains(&rule.id))
            {
                println!(
                    "  {label}:   {}  {}",
                    ex.path,
                    ex.question.as_deref().unwrap_or("")
                );
                if ex.path.starts_with("litmus-packages/") {
                    println!("            {}", rfc::package_note(root, &ex.path));
                }
            }
        }
        for issue in &issues {
            let named = issue
                .fields
                .get("Rules")
                .map(|f| repo::rules_named(f))
                .unwrap_or_default();
            if named.contains(&rule.id)
                && issue.fields.get("Status").map(String::as_str) != Some("closed")
            {
                println!(
                    "  issue:    issues/{}.md  [{}] {}",
                    issue.name,
                    issue.fields.get("Kind").map(String::as_str).unwrap_or("?"),
                    issue.title
                );
            }
        }
        println!();
    }
    true
}

fn coverage(root: &Path, all: bool) -> bool {
    let rules = repo::rules(root);
    let examples = rfc::all_examples(root);
    let model = repo::model_status(root);
    // Count decided examples by rule once. Multiple citations of a
    // rule in one example still contribute a single outcome.
    let mut sides = BTreeMap::new();
    for example in &examples {
        for id in &example.spec {
            let (accepted, rejected) = sides.entry(id.as_str()).or_insert((false, false));
            match example.outcome {
                Some(Outcome::Accept) => *accepted = true,
                Some(Outcome::Reject) => *rejected = true,
                _ => {}
            }
        }
    }
    let (mut both, mut accept_only, mut reject_only, mut none) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for rule in &rules {
        match sides.get(rule.id.as_str()).copied().unwrap_or_default() {
            (true, true) => both.push(&rule.id),
            (true, false) => accept_only.push(&rule.id),
            (false, true) => reject_only.push(&rule.id),
            (false, false) => none.push(&rule.id),
        }
    }
    println!("rules: {}", rules.len());
    println!("  an accepted and a rejected example: {}", both.len());
    println!(
        "  an accepted example only:           {}",
        accept_only.len()
    );
    println!(
        "  a rejected example only:            {}",
        reject_only.len()
    );
    println!("  no example:                         {}", none.len());
    let modelled = model.values().filter(|(s, _)| s == "modelled").count();
    let proved = model.values().filter(|(s, _)| s == "proved").count();
    println!(
        "  in the Lean model: {} modelled, {} proved",
        modelled, proved
    );
    let decided: Vec<&Example> = examples
        .iter()
        .filter(|e| e.outcome != Some(Outcome::Open))
        .collect();
    let rejects: Vec<&&Example> = decided
        .iter()
        .filter(|e| e.outcome == Some(Outcome::Reject))
        .collect();
    let accepts: Vec<&&Example> = decided
        .iter()
        .filter(|e| e.outcome == Some(Outcome::Accept))
        .collect();
    println!(
        "examples: {} ({} accept, {} reject, {} open)",
        examples.len(),
        accepts.len(),
        rejects.len(),
        examples.len() - decided.len()
    );
    // What the compiler does with each error mark, as the testkit records it.
    let ledger = fs::read_to_string(root.join("compiler/crates/testkit/tests/litmus_marks.txt"))
        .unwrap_or_default();
    let statuses: Vec<&str> = ledger
        .lines()
        .filter_map(|l| l.split_once(": ").map(|(_, s)| s))
        .collect();
    let kind = |s: &str| s.split(':').next().unwrap_or(s).to_string();
    let count = |k: &str| statuses.iter().filter(|s| kind(s) == k).count();
    println!(
        "  error marks: {} ({} reported; blocked: {} not yet translated, {} rejected by the core, {} stopped by another error; {} wrong)",
        statuses.len(),
        count("reported"),
        count("not yet"),
        count("core rejects"),
        count("stopped"),
        count("wrong"),
    );
    println!(
        "  rejected examples with no `//~ if-run` line: {}",
        rejects.iter().filter(|e| e.if_run.is_empty()).count()
    );
    println!(
        "  accepted examples with no `//~ run` line:    {}",
        accepts.iter().filter(|e| e.runs.is_empty()).count()
    );
    println!("  execution results are measured separately by `diff-run` on the pipeline corpus");
    if all {
        for (title, list) in [
            ("accepted example only", &accept_only),
            ("rejected example only", &reject_only),
            ("no example", &none),
        ] {
            println!("\n{title}:");
            for id in list {
                println!("  {id}");
            }
        }
        let mut blocking: BTreeMap<&str, usize> = BTreeMap::new();
        for s in &statuses {
            if let Some(what) = s.strip_prefix("not yet: ") {
                *blocking.entry(what).or_default() += 1;
            }
        }
        let mut blocking: Vec<(&str, usize)> = blocking.into_iter().collect();
        blocking.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
        println!("\nwhat elaboration does not translate yet, by the marks it blocks:");
        for (what, n) in blocking {
            println!("  {n:3}  {what}");
        }
        println!("\nerror marks the compiler gets wrong:");
        for l in ledger.lines().filter(|l| l.contains(": wrong")) {
            println!("  {l}");
        }
    }
    true
}

fn git(root: &Path, args: &[&str]) -> Option<String> {
    let out = Command::new("git")
        .current_dir(root)
        .args(args)
        .output()
        .ok()?;
    out.status
        .success()
        .then(|| String::from_utf8_lossy(&out.stdout).to_string())
}

fn pr_check(
    root: &Path,
    base: &str,
    allow_expectation_changes: bool,
    allow_design_and_build: bool,
) -> bool {
    let Some(merge_base) = git(root, &["merge-base", base, "HEAD"]) else {
        eprintln!("error: cannot find where this branch left `{base}`");
        return false;
    };
    let merge_base = merge_base.trim().to_string();
    let Some(diff) = git(
        root,
        &["diff", "--name-status", "--no-renames", &merge_base, "HEAD"],
    ) else {
        eprintln!("error: git diff failed");
        return false;
    };
    let changed: Vec<(char, String)> = diff
        .lines()
        .filter_map(|l| {
            l.split_once('\t')
                .map(|(s, p)| (s.chars().next().unwrap_or('M'), p.to_string()))
        })
        .collect();
    let mut errors = Vec::new();
    let mut expectation = Vec::new();

    // A branch changes the design or builds, not both. A landing step, which
    // replays already reviewed history onto main, may carry both.
    let design: Vec<&String> = changed
        .iter()
        .map(|(_, p)| p)
        .filter(|p| p.starts_with("spec/") || p.starts_with("design/"))
        .collect();
    let build: Vec<&String> = changed
        .iter()
        .map(|(_, p)| p)
        .filter(|p| p.starts_with("compiler/crates/") || p.starts_with("lean/Proverb"))
        .collect();
    if !design.is_empty() && !build.is_empty() && !allow_design_and_build {
        errors.push(format!(
            "this branch changes the design ({}, ...) and builds ({}, ...); split it",
            design[0], build[0]
        ));
    }

    let at_base = |path: &str| git(root, &["show", &format!("{merge_base}:{path}")]);
    rfc::pr_check(root, &changed, &at_base, &mut errors, &mut expectation);
    decisions::pr_check(&changed, &mut errors);
    syntax_fmt::pr_check(root, &merge_base, &changed, &mut errors);

    // Decided examples.
    for (status, path) in &changed {
        if !path.starts_with("litmus/") || !path.ends_with(".prvb") {
            continue;
        }
        let Some(old_text) = at_base(path) else {
            continue;
        };
        let old = repo::parse_example(path, &old_text);
        if old.outcome.is_none() || old.outcome == Some(Outcome::Open) {
            continue;
        }
        if *status == 'D' {
            // A renamed example is a deletion here; deciding an open question is the only rename allowed.
            expectation.push(format!("{path}: a decided example was deleted or renamed"));
            continue;
        }
        let new = repo::parse_example(
            path,
            &fs::read_to_string(root.join(path)).unwrap_or_default(),
        );
        if old.code != new.code {
            expectation.push(format!("{path}: the program of a decided example changed"));
        }
        for e in &old.errors {
            let kept = new.errors.iter().any(|n| {
                n.line == e.line
                    && (e.code.is_none() || n.code == e.code)
                    && (e.code.is_some() || n.code.is_some() || n.text == e.text)
            });
            if !kept {
                expectation.push(format!(
                    "{path}: the expected error on line {} was removed or changed",
                    e.line
                ));
            }
        }
        for run in &old.runs {
            if !new.runs.contains(run) {
                expectation.push(format!("{path}: `//~ run: {run}` was removed or changed"));
            }
        }
    }

    // Rules.
    let mut old_rules = BTreeSet::new();
    for (_, path) in changed
        .iter()
        .filter(|(_, p)| p.starts_with("spec/") && p.ends_with(".md"))
    {
        if let Some(text) = at_base(path) {
            for line in text.lines() {
                if let Some(id) = line.strip_prefix("r[").and_then(|s| s.strip_suffix(']')) {
                    old_rules.insert(id.to_string());
                }
            }
        }
    }
    let now: BTreeSet<String> = repo::rules(root).into_iter().map(|r| r.id).collect();
    for id in old_rules.difference(&now) {
        expectation.push(format!("rule `{id}` was removed"));
    }

    // Issues.
    for (status, path) in &changed {
        if !path.starts_with("issues/") || path.ends_with("README.md") {
            continue;
        }
        if *status == 'D' {
            expectation.push(format!("{path}: an issue was deleted or renamed"));
            continue;
        }
        if let Some(old_text) = at_base(path) {
            let new_text = fs::read_to_string(root.join(path)).unwrap_or_default();
            let log = |t: &str| {
                t.split_once("## Log")
                    .map(|(_, l)| l.trim().to_string())
                    .unwrap_or_default()
            };
            if !log(&new_text).starts_with(&log(&old_text)) {
                expectation.push(format!(
                    "{path}: the log was rewritten; entries are only added"
                ));
            }
        }
    }

    for e in &errors {
        eprintln!("error: {e}");
    }
    if !expectation.is_empty() {
        eprintln!(
            "expectation changes ({}). Each needs the owner's agreement and a reason in the description:",
            expectation.len()
        );
        for e in &expectation {
            eprintln!("  {e}");
        }
    }
    println!(
        "pr-check against {base}: {} files changed, {} errors, {} expectation changes",
        changed.len(),
        errors.len(),
        expectation.len()
    );
    errors.is_empty() && (expectation.is_empty() || allow_expectation_changes)
}
