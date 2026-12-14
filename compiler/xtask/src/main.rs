//! Repository checks for Proverb. See `AGENTS.md` for when to run each.

mod backend_bench;
mod bench;
mod chapter13_corpus;
mod configuration_reference;
mod lean_erase;
mod messages;
mod package_matrix;
mod parse_reference;
mod pipeline;
mod proof_control;
mod proof_kernel;
mod proof_loop;
mod proof_plan;
mod questions;
mod reference;
pub(crate) mod repo;
mod rfc;
mod runtime;
mod source_fact_scope;
mod stdgen;
mod term_store;
mod unfolding;

use repo::{Example, Outcome};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::{Command, ExitCode};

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
        Some("questions") => questions::write(&root),
        Some("messages") => messages::check(&root, args.iter().any(|a| a == "--record")),
        Some("rfcs") => rfc::list(&root),
        Some("std") => stdgen::write(&root),
        Some("pr-check") => {
            let base = flag(&args, "--base").unwrap_or_else(|| "origin/main".to_string());
            pr_check(
                &root,
                &base,
                args.iter().any(|a| a == "--allow-expectation-changes"),
                args.iter().any(|a| a == "--allow-design-and-build"),
            )
        }
        Some("lean-compare") => match args.get(1) {
            Some(stage) if stage == "erase" => lean_erase::compare(
                &root,
                flag(&args, "--only").as_deref(),
                args.iter().any(|a| a == "--units"),
                args.iter().any(|a| a == "--verbose"),
            ),
            Some(stage) => reference::compare(
                &root,
                stage,
                flag(&args, "--only").as_deref(),
                args.iter().any(|a| a == "--verbose"),
            ),
            None => usage(),
        },
        Some("diff-unfolding") => unfolding::compare(&root),
        Some("diff-source-fact-scope") => source_fact_scope::compare(
            &root,
            flag(&args, "--fuzz")
                .and_then(|n| n.parse().ok())
                .unwrap_or(2000),
        ),
        Some("diff-proof-loop") => proof_loop::compare(
            &root,
            flag(&args, "--fuzz")
                .and_then(|n| n.parse().ok())
                .unwrap_or(1200),
        ),
        Some("diff-proof-control") => proof_control::compare(
            &root,
            flag(&args, "--fuzz")
                .and_then(|n| n.parse().ok())
                .unwrap_or(2000),
        ),
        Some("diff-proof-plan") => proof_plan::compare(
            &root,
            flag(&args, "--fuzz")
                .and_then(|n| n.parse().ok())
                .unwrap_or(2000),
        ),
        Some("diff-store") => term_store::compare(
            &root,
            flag(&args, "--fuzz")
                .and_then(|n| n.parse().ok())
                .unwrap_or(2000),
            flag(&args, "--damage")
                .and_then(|n| n.parse().ok())
                .unwrap_or(4000),
        ),
        Some("diff-proof") => proof_kernel::compare(
            &root,
            flag(&args, "--fuzz")
                .and_then(|n| n.parse().ok())
                .unwrap_or(2000),
        ),
        Some("diff-core") => {
            let fuzz = flag(&args, "--fuzz")
                .and_then(|n| n.parse().ok())
                .unwrap_or(20000);
            diff_core(&root, fuzz)
        }
        Some("diff-run") if args.iter().any(|a| a == "--core") => {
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
        Some("diff-run") => runtime::compare(
            &root,
            flag(&args, "--fuzz")
                .and_then(|n| n.parse().ok())
                .unwrap_or(200),
            &flag(&args, "--backend").unwrap_or_else(|| "all".into()),
        ),
        Some("check-core") => match args.get(1) {
            Some(file) => check_core(file),
            None => usage(),
        },
        Some("bench-backends") => backend_bench::launch(&root, &args[1..]),
        Some("bench-backends-run") => backend_bench::run(&root, &args[1..]),
        Some("bench") => bench::launch(&root, &args[1..]),
        Some("bench-run") => bench::run(
            &root,
            args.iter().any(|a| a == "--record"),
            &flag(&args, "--note").unwrap_or_default(),
            flag(&args, "--only").as_deref(),
        ),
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
         \x20 messages [--record]       diagnostics use no word of diagnostics/banned-words.txt\n\
         \x20 questions                 write QUESTIONS.md: every open question for the owner\n\
         \x20 rfcs                      list numbered RFCs and their decision status\n\
         \x20 std                       write std/prim's integer files from int.template\n\
         \x20 package-matrix <compiler> [--loose|--test] [prefix]   compare checks and errors\n\
         \x20 pr-check [--base <ref>]   the guards on a pull request\n\
         \x20 diff-core [--fuzz <n>]    the compiler's core checker against the Lean checker\n\
         \x20 diff-proof [--fuzz <n>] explicit proofs against Lean kernel\n\
         \x20 diff-store [--fuzz <n>] [--damage <n>] stored kernel terms against Lean\n\
         \x20 diff-proof-plan [--fuzz <n>] runtime proof contexts against Lean\n\
         \x20 diff-proof-loop [--fuzz <n>] typed loop obligations against Lean\n\
         \x20 diff-proof-control [--fuzz <n>] scoped branch proof contexts against Lean\n\
         \x20 diff-source-fact-scope [--fuzz <n>] arithmetic proof scopes against Lean\n\
         \x20 diff-unfolding         logical body access against Lean\n\
         \x20 diff-run [--fuzz <n>] [--backend all|c|cranelift|llvm]  execution against Lean\n\
         \x20 check-core <file>         the core checker on one serialized program\n\
         \x20 lean-compare <stage> [--only <text>] [--verbose]\n\
         \x20                           a stage against its Lean reference (resolve, types)\n\
         \x20 bench [--record] [--note <text>] [--only <program>]\n\
         \x20                           time the core checker; --record adds to perf/log.jsonl\n\
         \x20 bench-backends [--functions N] [--units N] [--threads N] [--runs N] [--record] [--note TEXT]\n\
         \x20                           erasure, preparation, C/Cranelift codegen, C compilation and linking\n\
         \x20 bench-gate [--base <ref>] [--limit <percent>]\n\
         \x20                           instructions executed by the core checker, against a base"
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

/// Diagnostics documented for the chapter 13 path are exercised with
/// its declaration checks and elaborator. An unrelated stop must fail
/// even a positive example, so include the reason in that case.
fn chapter13_diagnostics(
    resolved: &proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
) -> Vec<String> {
    use proverb_core::chapter13 as c;
    use proverb_elab::{from_source::chapter13_program, from_typed::FactSearch};
    let errors = proverb_types::typed_out::declaration_errors(resolved, checked);
    if !errors.is_empty() {
        return errors
            .into_iter()
            .map(|(_, d)| d.code.to_string())
            .collect();
    }
    let mut st = c::new_store();
    let (p, _) = match chapter13_program(&mut st, resolved, checked, 64) {
        Ok(output) => output,
        Err(stop) => {
            return vec![match stop.diagnostic {
                Some((error, _)) => proverb_syntax::Code(error.code).to_string(),
                None => stop.why,
            }];
        }
    };
    let p = p.after(c::prelude());
    if proverb_core::generics::chapter13::growing_call(&p).is_some() {
        return vec![proverb_elab::codes::GROWING_RECURSION.to_string()];
    }
    c::check::check_program_with(&mut st, &p, Some(&FactSearch))
        .err()
        .map(|e| e.to_string())
        .into_iter()
        .collect()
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
        for (kind, code) in fenced_examples(&text, "```core ") {
            let result = (|| -> Result<(), &'static str> {
                let p: proverb_core::Program = serde_json::from_str(code).map_err(|_| "P0900")?;
                let checked = proverb_erase::Checked::new(&p).map_err(|e| {
                    if e.kind == proverb_erase::ErrorKind::Rejected {
                        "P0900"
                    } else {
                        "P0901"
                    }
                })?;
                let ir = proverb_erase::erase(&checked, 1).map_err(|_| "P0901")?;
                proverb_backend_c::emit(&ir, &proverb_backend_c::Options::model_memory())
                    .map_err(|_| "P0901")?;
                Ok(())
            })();
            let expected = kind.strip_prefix("reject ");
            if expected.is_some_and(|want| want != page) || result.err() != expected {
                r.error(&at, format!("core example expected {kind}, got {result:?}"));
            }
        }
        let chapter13 = text
            .lines()
            .any(|line| line == "- **Pipeline:** Chapter 13");
        if !chapter13
            && proverb_types::codes::CHAPTER13_ONLY
                .iter()
                .chain(proverb_elab::codes::CHAPTER13_ONLY)
                .any(|code| code.to_string() == *page)
        {
            r.error(&at, "this diagnostic requires Chapter 13 examples");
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
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(code));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let mut all: Vec<proverb_syntax::Diagnostic> = resolved
                .files
                .iter()
                .flat_map(|f| f.diags.iter().cloned())
                .chain(checked.files.iter().flat_map(|f| f.diags.iter().cloned()))
                // a warning changes nothing an example shows: the warning
                // pages give theirs as `cli` examples
                .filter(|d| !d.code.is_warning())
                .collect();
            // These examples go through checking and elaboration when all
            // earlier stages accepted the source.
            if !chapter13
                && ((300..400).contains(&number)
                    || proverb_elab::codes::ALL
                        .iter()
                        .any(|code| code.to_string() == *page))
                && all.is_empty()
            {
                let elaborated = proverb_elab::elaborate(&resolved, &checked, 0);
                all.extend(elaborated.diags.iter().map(|(_, d)| d.clone()));
                if all.is_empty()
                    && let Some((_, d)) = proverb_elab::check_core(&resolved, &elaborated)
                {
                    all.push(d);
                }
            }
            let all = if chapter13 && all.is_empty() {
                chapter13_diagnostics(&resolved, &checked)
            } else {
                codes_of(&all)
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
                Some(_) if (100..400).contains(&number) && all != [page.as_str()] => r.error(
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
        .chain(proverb_elab::codes::CHAPTER13_ONLY)
        .chain([proverb_elab::from_typed::UNUSED_NEED].iter())
        .chain(
            [
                proverb_syntax::Code(900),
                proverb_syntax::Code(901),
                proverb_syntax::Code(902),
                proverb_syntax::Code(903),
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

    // Design records.
    for path in repo::files(&root.join("design"), "md") {
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        if name == "README.md" || name == "TRUST.md" || path.starts_with(root.join("design/rfcs")) {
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
            "logical source elaboration handles represented carriers, contextual proof closures and explicit applications; proof-domain quantifiers remain unsupported (compiler/crates/core/PROOF_KERNEL.md)"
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

/// Run the core checker on one serialized program and print what it says.
/// Succeeds if it accepts the program.
fn check_core(file: &str) -> bool {
    let text = match fs::read_to_string(file) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("error: {file}: {e}");
            return false;
        }
    };
    let prog: proverb_core::Program = match serde_json::from_str(&text) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {file}: {e}");
            return false;
        }
    };
    let ours = proverb_core::check_program(&prog);
    println!("compiler: {}", verdict(&ours));
    ours.is_ok()
}

fn verdict(r: &Result<(), String>) -> String {
    match r {
        Ok(()) => "accept".to_string(),
        Err(e) => format!("reject ({e})"),
    }
}

/// Compare the compiler's core checker with the Lean checker: on the
/// exported litmus programs, and on random programs if the Lean exporter
/// has been built.
fn diff_evidence(root: &Path, exporter: &Path, count: usize, kind: &str) -> bool {
    let out = root.join(format!("compiler/target/fuzz-{kind}.jsonl"));
    if !Command::new(exporter)
        .current_dir(root.join("lean"))
        .arg(kind)
        .arg(count.to_string())
        .arg(&out)
        .status()
        .is_ok_and(|s| s.success())
    {
        eprintln!("error: {kind} export failed");
        return false;
    }
    let text = match fs::read_to_string(&out) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("error: {e}");
            return false;
        }
    };
    let (mut total, mut accepted, mut bad) = (0, 0, 0);
    for line in text.lines() {
        let case = match proverb_core::FuzzCase::from_json(line) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("error: {kind}: {e}");
                bad += 1;
                continue;
            }
        };
        total += 1;
        let result = proverb_core::check_program(&case.program);
        accepted += usize::from(result.is_ok());
        if result.is_ok() != (case.verdict == "accept") {
            bad += 1;
            if bad <= 5 {
                eprintln!(
                    "{kind} disagreement at seed {}: Lean {}, Rust {}",
                    case.seed,
                    case.verdict,
                    verdict(&result)
                );
            }
        }
    }
    println!("{kind}: {total} compared, {accepted} accepted by the compiler, {bad} disagreements");
    total == count && bad == 0
}

fn diff_core(root: &Path, fuzz: usize) -> bool {
    let mut disagreements = 0usize;
    let mut total = 0usize;
    for path in repo::files(&root.join("litmus-core"), "json") {
        let text = fs::read_to_string(&path).unwrap_or_default();
        let fixture = match proverb_core::Fixture::from_json(&text) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("error: {}: {e}", repo::rel(root, &path));
                disagreements += 1;
                continue;
            }
        };
        total += 1;
        let ours = proverb_core::check_program(&fixture.program);
        let lean = fixture.lean.verdict == "accept";
        if ours.is_ok() != lean || lean != (fixture.expect == "accept") {
            disagreements += 1;
            eprintln!(
                "disagreement: {}\n  expected: {}\n  lean:     {} {}\n  compiler: {}",
                repo::rel(root, &path),
                fixture.expect,
                fixture.lean.verdict,
                fixture.lean.error.as_deref().unwrap_or(""),
                verdict(&ours),
            );
        }
    }
    println!("litmus-core: {total} programs, {disagreements} disagreements");

    let exporter = root.join("lean/.lake/build/bin/export");
    if !exporter.is_file() {
        println!(
            "random programs: skipped; build the exporter with `cd lean && lake build export`"
        );
        return disagreements == 0;
    }
    let out = root.join("compiler/target/fuzz-core.jsonl");
    let _ = fs::create_dir_all(out.parent().unwrap());
    let status = Command::new(&exporter)
        .current_dir(root.join("lean"))
        .arg("fuzz")
        .arg(fuzz.to_string())
        .arg(&out)
        .status();
    if !status.is_ok_and(|s| s.success()) {
        eprintln!("error: the exporter failed");
        return false;
    }
    let text = fs::read_to_string(&out).unwrap_or_default();
    let (mut n, mut accepted_n, mut bad) = (0usize, 0usize, 0usize);
    for line in text.lines() {
        let case = match proverb_core::FuzzCase::from_json(line) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("error: random program {n}: {e}");
                bad += 1;
                continue;
            }
        };
        n += 1;
        let ours = proverb_core::check_program(&case.program);
        let lean = case.verdict == "accept";
        if ours.is_ok() {
            accepted_n += 1;
        }
        if ours.is_ok() != lean {
            bad += 1;
            if bad <= 5 {
                eprintln!(
                    "disagreement: random program with seed {}: lean {} {}, compiler {}",
                    case.seed,
                    case.verdict,
                    case.error.as_deref().unwrap_or(""),
                    verdict(&ours),
                );
            }
        }
    }
    println!(
        "random programs: {n} compared, {accepted_n} accepted by the compiler, {bad} disagreements"
    );

    let witnesses = diff_evidence(root, &exporter, fuzz.min(1000), "witness");
    let generic_witnesses = diff_evidence(root, &exporter, fuzz.min(1000), "generic-witness");
    let certificates = diff_evidence(root, &exporter, fuzz.min(1000), "certificate");
    let evidence = diff_evidence(root, &exporter, fuzz.min(1000), "evidence");
    let members = diff_evidence(root, &exporter, fuzz.min(1000), "member-certificate");
    let comparisons = diff_evidence(root, &exporter, fuzz.min(1000), "comparison-certificate");

    let aggregate_models = diff_evidence(root, &exporter, fuzz.min(1000), "aggregate-model");
    let enum_models = diff_evidence(root, &exporter, fuzz.min(1000), "enum-model");
    let enum_matches = diff_evidence(root, &exporter, fuzz.min(1000), "enum-match");
    let enum_loops = diff_evidence(root, &exporter, fuzz.min(1000), "enum-loop");
    let signed_models = diff_evidence(root, &exporter, fuzz.min(1000), "signed-model");

    // the proof search alone, where random programs ask it little
    let out = root.join("compiler/target/fuzz-search.jsonl");
    let status = Command::new(&exporter)
        .current_dir(root.join("lean"))
        .arg("search")
        .arg(fuzz.to_string())
        .arg(&out)
        .status();
    if !status.is_ok_and(|s| s.success()) {
        eprintln!("error: the exporter failed");
        return false;
    }
    let text = fs::read_to_string(&out).unwrap_or_default();
    let (mut asked, mut proved, mut by_linear, mut differ) = (0usize, 0usize, 0usize, 0usize);
    for line in text.lines() {
        let case = match proverb_core::SearchCase::from_json(line) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("error: random question {asked}: {e}");
                differ += 1;
                continue;
            }
        };
        asked += 1;
        let ours = proverb_core::search::answer(&case.facts, &case.goal);
        proved += usize::from(ours.0);
        by_linear += usize::from(ours.1);
        if ours != (case.proved, case.linear) {
            differ += 1;
            if differ <= 5 {
                eprintln!(
                    "disagreement: random question with seed {}: lean proved {} (linear {}), compiler proved {} (linear {})",
                    case.seed, case.proved, case.linear, ours.0, ours.1,
                );
            }
        }
    }
    println!(
        "random questions: {asked} compared, {proved} proved by the compiler, {by_linear} by linear, {differ} disagreements"
    );
    disagreements == 0
        && bad == 0
        && differ == 0
        && witnesses
        && generic_witnesses
        && certificates
        && comparisons
        && signed_models
        && aggregate_models
        && enum_models
        && enum_matches
        && enum_loops
        && evidence
        && members
}

#[cfg(all(test, unix))]
mod exporter_tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn proof_exports_run_beside_the_pinned_lean_toolchain() {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root =
            std::env::temp_dir().join(format!("proverb-export-{}-{nonce}", std::process::id()));
        fs::create_dir_all(root.join("lean")).unwrap();
        fs::create_dir_all(root.join("compiler/target")).unwrap();
        fs::write(root.join("lean/lean-toolchain"), "pinned-test-toolchain").unwrap();
        let exporter = root.join("lean/export");
        fs::write(
            &exporter,
            "#!/bin/sh\ntest -f lean-toolchain || exit 23\n: > \"$3\"\n",
        )
        .unwrap();
        fs::set_permissions(&exporter, fs::Permissions::from_mode(0o755)).unwrap();
        let ok = diff_evidence(&root, &exporter, 0, "certificate");
        fs::remove_dir_all(root).unwrap();
        assert!(
            ok,
            "exporter could not find the project's pinned Lean toolchain"
        );
    }
}
