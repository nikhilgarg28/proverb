//! `cargo xtask bench`: how long the core checker takes on programs of known
//! size, and the log of those times in `perf/log.jsonl`.
//!
//! The programs are generated, so that their size can be chosen and so that
//! a time can be divided by a count of statements. Each function is a run of
//! units, and each unit is a few statements of one kind the checker treats
//! differently: array cells, arithmetic under a test, a loop, a struct that
//! owns a linear value, a borrow, a call that changes its argument, and a
//! `case`. Every measurement is taken in a process of its own, so that the
//! peak memory reported belongs to that measurement alone.

use crate::core_input::PreludeProgram;
use proverb_core::chapter13::{self as c, Program};
use proverb_erase::chapter13::{Checked13, erase};
use proverb_store::terms::Store;
use serde_json::{Value, json};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

/// A generated program: `fns` functions of `units` units each. With
/// `scoped`, a unit ends its locals; without, they stay live to the return.
struct Spec {
    name: &'static str,
    fns: usize,
    units: usize,
    scoped: bool,
}

const SPECS: &[Spec] = &[
    Spec {
        name: "small",
        fns: 100,
        units: 7,
        scoped: true,
    },
    Spec {
        name: "medium",
        fns: 1000,
        units: 7,
        scoped: true,
    },
    Spec {
        name: "large",
        fns: 10000,
        units: 7,
        scoped: true,
    },
    Spec {
        name: "long",
        fns: 20,
        units: 140,
        scoped: true,
    },
    Spec {
        name: "wide",
        fns: 20,
        units: 140,
        scoped: false,
    },
];

// Generate valid source templates outside the timed section. Each workload
// is checked before replication, and the measured checker independently
// verifies every copy. No trusted benchmark primitives or backend stubs.
const BASE: &str = r#"
#[derive(!Discard)]
struct Ticket { value: u32 }
#[derive(!Discard)]
enum Response { Accepted, Returned(Ticket) }
fn redeem(t: Ticket) -> u32 { let Ticket { value } = t; value }
fn fail(t: Ticket) -> Response { Response::Returned(t) }
fn opaque(x: u32) -> u32 { x }
fn reset(x: &mut u32) gives(@(final!(x) === 7)) { x = 7; }
"#;

const UNITS: &[&str] = &[
    "let mut cell_@ = [x]; cell_@[0] = 3; x = cell_@[0]; prove!(x === 3);",
    "let d_@ = opaque(x); if 0u32 < d_@ { x = 100u32 / d_@; }",
    "let mut i_@ = 0u32; while i_@ < 3 { i_@ += 1; } x = i_@;",
    "let t_@ = Ticket { value: x }; x = redeem(t_@);",
    "let seen_@ = { let reference = &x; opaque(reference) }; x = seen_@;",
    "reset(&mut x); prove!(x === 7);",
    "let reply_@ = fail(Ticket { value: x }); match reply_@ { Response::Accepted => {}, Response::Returned(t) => { x = redeem(t); } }",
];

fn source_program(functions: usize, spec: &Spec) -> String {
    use std::fmt::Write;
    let mut src = BASE.to_owned();
    for f in 0..functions {
        writeln!(
            src,
            "pub extern fn bench_function_{f}(mut x: u32) -> u32 {{"
        )
        .unwrap();
        for u in 0..spec.units {
            let unit = UNITS[(f + u) % UNITS.len()].replace('@', &u.to_string());
            if spec.scoped {
                writeln!(src, "{{ {unit} }}").unwrap();
            } else {
                writeln!(src, "{unit}").unwrap();
            }
        }
        src.push_str("x\n}\n");
    }
    src
}

fn generate(spec: &Spec) -> PreludeProgram {
    let templates = spec.fns.min(UNITS.len());
    let text = source_program(templates, spec);
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    // The workload uses no std functions. Include only its own declarations
    // over the prelude so every sample measures the requested workload.
    let (st, env) = elab_inputs(&resolved, &checked);
    let (mut st, mut p) = measured_elab(&resolved, checked, 1, st, &env)
        .unwrap_or_else(|why| panic!("benchmark elaboration: {why}"));
    proverb_elab::from_typed::fill_holes(&mut st, &mut p).expect("benchmark proofs");
    let name = |i| format!("example::bench_function_{i}");
    // No template calls a generated root, so changing the binder suffices.
    let originals: Vec<_> = (0..templates)
        .map(|i| {
            let n = name(i);
            let sig = p.fns.iter().find(|(x, _)| x == &n).unwrap().1.clone();
            let body = p.bodies.names().position(|x| x == n).unwrap();
            let body = p.bodies.read(body).clone();
            (sig, body)
        })
        .collect();
    for i in templates..spec.fns {
        let (sig, body) = &originals[i % templates];
        p.fns.push((name(i), sig.clone()));
        p.bodies.push((name(i), body.clone()));
    }
    PreludeProgram::new(st, p)
}

pub(super) fn backend_program(functions: usize, units: usize) -> PreludeProgram {
    generate(&Spec {
        name: "backend",
        fns: functions,
        units,
        scoped: true,
    })
}

fn statements(p: &PreludeProgram) -> usize {
    p.program
        .bodies
        .iter()
        .skip(c::prelude().bodies.len())
        .map(|row| proverb_erase::chapter13::statement_count(&row.read()))
        .sum()
}

/// The configurations measured for each program: checker, threads (0 = all).
const CONFIGS: &[(&str, usize)] = &[
    ("chapter13", 1),
    ("chapter13", 0),
    ("erase", 1),
    ("erase", 0),
    ("backend-prepare", 1),
    ("backend-prepare", 0),
    ("backend-c", 1),
    ("backend-c", 0),
];

#[cfg(target_os = "macos")]
fn peak_rss_kb() -> u64 {
    let mut used = std::mem::MaybeUninit::<libc::rusage>::uninit();
    // SAFETY: The system writes a value of this type if it returns 0.
    let used = unsafe {
        let done = libc::getrusage(libc::RUSAGE_SELF, used.as_mut_ptr());
        (done == 0).then(|| used.assume_init())
    };
    // Bytes here, unlike on Linux.
    used.map_or(0, |used| used.ru_maxrss.cast_unsigned() / 1024)
}

#[cfg(not(target_os = "macos"))]
fn peak_rss_kb() -> u64 {
    fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("VmHWM:"))
                .and_then(|l| l.split_whitespace().nth(1).map(str::to_string))
        })
        .and_then(|v| v.parse().ok())
        .unwrap_or(0)
}

/// The call that is measured. It has a name of its own so that an
/// instruction count can be taken of it alone.
#[inline(never)]
fn measured(prog: &PreludeProgram, threads: usize) -> Result<(), String> {
    Checked13::verifying_parallel(&mut prog.store(), &prog.program, None, threads)
        .map(|_| ())
        .map_err(|e| e.to_string())
}

/// One measurement, in this process: read and parse the file once, check it
/// until a second has passed or five times, and print the best time. With
/// `once`, check it once, for a count of instructions.
pub fn one(args: &[String]) -> bool {
    let (Some(file), Some(which), Some(threads)) = (args.first(), args.get(1), args.get(2)) else {
        eprintln!("usage: bench-one <file> <checker> <threads> [once]");
        return false;
    };
    let threads: usize = threads.parse().unwrap_or(1);
    let runs = if args.get(3).is_some_and(|a| a == "once") {
        1
    } else {
        5
    };
    if which == "resolve" {
        return one_resolve(Path::new(file), threads, runs);
    }
    if which == "types" {
        return one_types(Path::new(file), threads, runs);
    }
    if which == "std" {
        return one_std(threads);
    }
    if which == "imports" {
        return one_imports(Path::new(file), threads, runs);
    }
    if matches!(which.as_str(), "elab" | "fill") {
        return one_elab(Path::new(file), threads, runs, which == "fill");
    }
    let text = fs::read_to_string(file).unwrap_or_default();
    if which == "parse" {
        return one_parse(&text, runs);
    }
    if matches!(which.as_str(), "erase" | "backend-c" | "backend-prepare") {
        return one_runtime(&text, which, threads, runs);
    }
    if which != "chapter13" {
        eprintln!("error: no checker named {which}");
        return false;
    };
    let t0 = Instant::now();
    let prog = match PreludeProgram::parse(&text) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {file}: {e}");
            return false;
        }
    };
    let parse = t0.elapsed().as_secs_f64();
    let started = Instant::now();
    let mut best = f64::MAX;
    let mut verdict = Ok(());
    for _ in 0..runs {
        let t = Instant::now();
        verdict = measured(&prog, threads);
        best = best.min(t.elapsed().as_secs_f64());
        if started.elapsed().as_secs_f64() > 1.0 {
            break;
        }
    }
    let out = json!({
        "parse_ms": parse * 1e3,
        "check_ms": best * 1e3,
        "rss_kb": peak_rss_kb(),
        "accepted": verdict.is_ok(),
        "error": verdict.err(),
    });
    println!("{out}");
    true
}

/// Core checking and declaration preparation happen once and are reported
/// separately. Timings below cover only the named stage, including output
/// allocation, but excluding JSON serialization and a C compiler invocation.
fn one_runtime(text: &str, which: &str, threads: usize, runs: usize) -> bool {
    let start = Instant::now();
    let p = PreludeProgram::parse(text).expect("generated core is JSON");
    let mut st = p.store();
    let parse_ms = start.elapsed().as_secs_f64() * 1000.0;
    let start = Instant::now();
    let checked = match Checked13::new(&mut st, &p.program) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {e}");
            return false;
        }
    };
    let prepare_ms = start.elapsed().as_secs_f64() * 1000.0;
    let ir = if which != "erase" {
        match erase(&checked, proverb_target::Target::LITTLE_64, 1) {
            Ok(p) => Some(p),
            Err(e) => {
                eprintln!("error: {e}");
                return false;
            }
        }
    } else {
        None
    };
    let mut options = proverb_testkit::test_options();
    options.threads = threads;
    let prepared = if which == "backend-c" {
        match proverb_codegen::Prepared::new(ir.as_ref().unwrap(), &options) {
            Ok(p) => Some(p),
            Err(e) => {
                eprintln!("error: {e}");
                return false;
            }
        }
    } else {
        None
    };
    let mut best = f64::MAX;
    let mut bytes = 0;
    for _ in 0..runs {
        let start = Instant::now();
        if let Some(prepared) = &prepared {
            let out = match proverb_backend_c::emit_prepared(prepared) {
                Ok(out) => out,
                Err(e) => {
                    eprintln!("error: {e}");
                    return false;
                }
            };
            best = best.min(start.elapsed().as_secs_f64());
            bytes = out.len();
            std::hint::black_box(out);
        } else if let Some(ir) = &ir {
            let out = match proverb_codegen::Prepared::new(ir, &options) {
                Ok(out) => out,
                Err(e) => {
                    eprintln!("error: {e}");
                    return false;
                }
            };
            best = best.min(start.elapsed().as_secs_f64());
            std::hint::black_box(out);
        } else {
            let out = match erase(&checked, proverb_target::Target::LITTLE_64, threads) {
                Ok(out) => out,
                Err(e) => {
                    eprintln!("error: {e}");
                    return false;
                }
            };
            best = best.min(start.elapsed().as_secs_f64());
            std::hint::black_box(out);
        }
    }
    println!(
        "{}",
        json!({"parse_ms":parse_ms,"prepare_ms":prepare_ms,"check_ms":best*1000.0,
        "output_bytes":bytes,"rss_kb":peak_rss_kb(),"accepted":true,"error":null})
    );
    true
}

/// The parser's measured call; see `measured`.
#[inline(never)]
fn measured_parse(text: &str) -> proverb_syntax::Parsed {
    proverb_syntax::parse(text)
}

/// One measurement of the parser on source text.
fn one_parse(text: &str, runs: usize) -> bool {
    let started = Instant::now();
    let mut best = f64::MAX;
    let (mut errors, mut elements) = (0, 0);
    for _ in 0..runs {
        let t = Instant::now();
        let parsed = measured_parse(text);
        best = best.min(t.elapsed().as_secs_f64());
        errors = parsed.diags.len();
        elements = parsed.tree.len();
        if started.elapsed().as_secs_f64() > 1.0 {
            break;
        }
    }
    let out = json!({
        "parse_ms": 0.0,
        "check_ms": best * 1e3,
        "rss_kb": peak_rss_kb(),
        "accepted": errors == 0,
        "error": (errors > 0).then(|| format!("{errors} syntax errors")),
        "elements": elements,
    });
    println!("{out}");
    true
}

/// Name resolution's measured call; see `measured`.
#[inline(never)]
fn measured_resolve(
    sources: Vec<proverb_resolve::PackageSource>,
    parsed: Vec<proverb_syntax::Parsed>,
    threads: usize,
) -> proverb_resolve::Resolved {
    proverb_resolve::resolve_parsed(sources, parsed, threads)
}

fn benchmark_source(path: &Path) -> std::io::Result<proverb_resolve::PackageSource> {
    if !path.is_dir() {
        return proverb_resolve::PackageSource::read_file(path);
    }
    if path.join("sources.txt").try_exists()? {
        crate::fixture::read(path)
    } else {
        proverb_resolve::PackageSource::read_file(&path.join("main.prvb"))
    }
}

/// One measurement of name resolution on the package in `dir`. Parsing is
/// done before each run and is not measured.
fn one_resolve(dir: &Path, threads: usize, runs: usize) -> bool {
    let sources = match benchmark_source(dir) {
        // every package is resolved against the standard library
        Ok(s) => proverb_resolve::with_std(vec![s]),
        Err(e) => {
            eprintln!("error: {}: {e}", dir.display());
            return false;
        }
    };
    let started = Instant::now();
    let mut best = f64::MAX;
    let mut errors = 0;
    for _ in 0..runs {
        let parsed = proverb_resolve::parse_all(&sources, threads);
        let t = Instant::now();
        let resolved = measured_resolve(sources.clone(), parsed, threads);
        best = best.min(t.elapsed().as_secs_f64());
        errors = resolved.errors();
        if started.elapsed().as_secs_f64() > 1.0 {
            break;
        }
    }
    let out = json!({
        "parse_ms": 0.0,
        "check_ms": best * 1e3,
        "rss_kb": peak_rss_kb(),
        // the litmus programs use names no file declares: errors are expected
        "accepted": true,
        "errors": errors,
    });
    println!("{out}");
    true
}

/// A package of modules for name resolution of imports (RFC 0050): 50
/// library modules of 40 public functions, and 50 user modules of 40
/// functions making 5 calls each into them, 10,000 calls in all. `named`
/// imports what each user module calls, `use crate::lib3::{l3f0, l3f7};`;
/// otherwise each call is qualified, `crate::lib3::l3f7()`.
fn imports_package(dir: &Path, named: bool) -> PathBuf {
    const LIBS: usize = 50;
    const FNS: usize = 40;
    const USERS: usize = 50;
    const CALLS: usize = 5;
    let out = dir.join(if named {
        "imports-named"
    } else {
        "imports-qualified"
    });
    let _ = fs::remove_dir_all(&out);
    let src = out.join("src");
    fs::create_dir_all(&src).expect("target/bench is writable");
    fs::write(
        out.join("Proverb.toml"),
        "[package]\nname = \"imports\"\nversion = \"0.1.0\"\n",
    )
    .expect("target/bench is writable");
    let mut root = String::new();
    for l in 0..LIBS {
        root.push_str(&format!("mod lib{l};\n"));
        let mut text = String::new();
        for f in 0..FNS {
            text.push_str(&format!("pub fn l{l}f{f}(x: u32) -> u32 {{ x }}\n"));
        }
        fs::write(src.join(format!("lib{l}.prvb")), text).expect("target/bench is writable");
    }
    for u in 0..USERS {
        root.push_str(&format!("mod user{u};\n"));
        let mut calls = Vec::new();
        for g in 0..FNS {
            let mut one = Vec::new();
            for c in 0..CALLS {
                let k = u * FNS * CALLS + g * CALLS + c;
                one.push((k * 7 % LIBS, k * 13 % FNS));
            }
            calls.push(one);
        }
        let mut text = String::new();
        if named {
            let mut used: std::collections::BTreeMap<usize, std::collections::BTreeSet<usize>> =
                std::collections::BTreeMap::new();
            for &(l, f) in calls.iter().flatten() {
                used.entry(l).or_default().insert(f);
            }
            for (l, fs) in &used {
                let names: Vec<String> = fs.iter().map(|f| format!("l{l}f{f}")).collect();
                text.push_str(&format!("use crate::lib{l}::{{{}}};\n", names.join(", ")));
            }
        }
        for (g, one) in calls.iter().enumerate() {
            let mut body = String::from("x");
            for &(l, f) in one {
                body = if named {
                    format!("l{l}f{f}({body})")
                } else {
                    format!("crate::lib{l}::l{l}f{f}({body})")
                };
            }
            text.push_str(&format!("pub fn g{g}(x: u32) -> u32 {{ {body} }}\n"));
        }
        fs::write(src.join(format!("user{u}.prvb")), text).expect("target/bench is writable");
    }
    fs::write(src.join("lib.prvb"), root).expect("target/bench is writable");
    out
}

/// Name resolution's measured call on organized modules; see `measured`.
#[inline(never)]
fn measured_imports(
    sources: Vec<proverb_resolve::PackageSource>,
    parsed: Vec<proverb_syntax::Parsed>,
    organization: Vec<Option<proverb_resolve::organization::ModuleInput>>,
    threads: usize,
) -> proverb_resolve::Resolved {
    let edges = sources
        .iter()
        .filter(|s| !s.standard)
        .map(|_| proverb_resolve::CrateEdges::default())
        .collect();
    proverb_resolve::resolve_organized(sources, parsed, organization, edges, threads)
}

/// Resolve the organized package in `dir` with the built-in crates, and say
/// how many seconds that took. Reading and parsing are not measured.
fn resolve_imports(
    dir: &Path,
    threads: usize,
) -> std::io::Result<(f64, proverb_resolve::Resolved)> {
    let own = proverb_resolve::organization::read_crate(
        dir,
        &dir.join("src/lib.prvb"),
        "imports",
        &proverb_syntax::configuration::Configuration::default(),
    )?;
    let (mut sources, mut parsed, mut organization) = (vec![], vec![], vec![]);
    for part in [
        own,
        proverb_resolve::organized_foundation(),
        proverb_resolve::organized_standard(proverb_target::Target::host()),
    ] {
        sources.push(part.source);
        parsed.extend(part.parsed);
        organization.extend(part.modules.into_iter().map(Some));
    }
    let t = Instant::now();
    let resolved = measured_imports(sources, parsed, organization, threads);
    Ok((t.elapsed().as_secs_f64(), resolved))
}

/// One measurement of name resolution on the organized package in `dir`.
fn one_imports(dir: &Path, threads: usize, runs: usize) -> bool {
    let started = Instant::now();
    let mut best = f64::MAX;
    let mut errors = 0;
    for _ in 0..runs {
        let (seconds, resolved) = match resolve_imports(dir, threads) {
            Ok(done) => done,
            Err(e) => {
                eprintln!("error: {}: {e}", dir.display());
                return false;
            }
        };
        best = best.min(seconds);
        errors = resolved.errors();
        if started.elapsed().as_secs_f64() > 1.0 {
            break;
        }
    }
    let out = json!({
        "parse_ms": 0.0,
        "check_ms": best * 1e3,
        "rss_kb": peak_rss_kb(),
        "accepted": errors == 0,
        "errors": errors,
    });
    println!("{out}");
    true
}

/// Name resolution of named imports against qualified paths on the same
/// calls (RFC 0050: within 1.5 times), printed and logged.
fn bench_imports(dir: &Path, exe: &Path) -> Option<Vec<Value>> {
    let mut entries = Vec::new();
    let mut times = Vec::new();
    for named in [false, true] {
        let package = imports_package(dir, named);
        let program = if named {
            "imports-named"
        } else {
            "imports-qualified"
        };
        let out = Command::new(exe)
            .arg("bench-one")
            .arg(&package)
            .args(["imports", "1"])
            .output()
            .ok()?;
        let m: Value = serde_json::from_slice(&out.stdout).ok()?;
        let ms = m["check_ms"].as_f64()?;
        if m["errors"] != json!(0) {
            eprintln!("error: {program} has {} errors", m["errors"]);
            return None;
        }
        println!(
            "{:<8} {:>7} {:>9} {:<10} {:>7} {:>10} {:>10.2} {:>12} {:>9.1}   ({program})",
            "imports",
            100,
            10_000,
            "resolve",
            1,
            "",
            ms,
            "",
            m["rss_kb"].as_f64().unwrap_or(0.0) / 1024.0,
        );
        times.push(ms);
        entries.push(json!({
            "stage": "resolve",
            "program": program,
            "files": 101,
            "calls": 10_000,
            "threads": 1,
            "check_ms": round(ms),
            "rss_kb": m["rss_kb"],
            "instructions": instructions(exe, &package, "imports"),
        }));
    }
    println!(
        "named imports take {:.2} times as long as qualified paths",
        times[1] / times[0]
    );
    Some(entries)
}

/// Type checking's measured call; see `measured`.
#[inline(never)]
fn measured_types(resolved: &proverb_resolve::Resolved, threads: usize) -> proverb_types::Checked {
    proverb_types::check(resolved, threads)
}

/// One measurement of type checking on the package in `dir`. Parsing and
/// name resolution are done once, before, and are not measured.
fn one_types(dir: &Path, threads: usize, runs: usize) -> bool {
    let sources = match benchmark_source(dir) {
        // every package is resolved against the standard library
        Ok(s) => proverb_resolve::with_std(vec![s]),
        Err(e) => {
            eprintln!("error: {}: {e}", dir.display());
            return false;
        }
    };
    let parsed = proverb_resolve::parse_all(&sources, threads);
    let resolved = proverb_resolve::resolve_parsed(sources, parsed, threads);
    let started = Instant::now();
    let mut best = f64::MAX;
    let mut errors = 0;
    for _ in 0..runs {
        let t = Instant::now();
        let checked = measured_types(&resolved, threads);
        best = best.min(t.elapsed().as_secs_f64());
        errors = checked.errors();
        if started.elapsed().as_secs_f64() > 1.0 {
            break;
        }
    }
    let out = json!({
        "parse_ms": 0.0,
        "check_ms": best * 1e3,
        "rss_kb": peak_rss_kb(),
        // some litmus programs are rejected: errors are expected
        "accepted": true,
        "errors": errors,
    });
    println!("{out}");
    true
}

/// The standard library's measured call; see `measured`.
#[inline(never)]
fn measured_std(threads: usize) -> Result<proverb_sysroot::Library, String> {
    proverb_sysroot::make(proverb_target::Target::host(), threads)
}

/// One measurement of making the standard library this program carries:
/// resolving, type checking, elaborating and checking all of it. `per` is
/// its lines of code, so that the gate can compare the cost of a line.
fn one_std(threads: usize) -> bool {
    let lines = proverb_resolve::with_std(vec![])
        .iter()
        .flat_map(|package| &package.files)
        .flat_map(|(_, text)| text.lines())
        .map(str::trim_start)
        .filter(|line| !line.is_empty() && !line.starts_with("//"))
        .count();
    let t = Instant::now();
    if let Err(e) = measured_std(threads) {
        eprintln!("error: the standard library does not check: {e}");
        return false;
    }
    let out = json!({
        "check_ms": t.elapsed().as_secs_f64() * 1e3,
        "rss_kb": peak_rss_kb(),
        "accepted": true,
        "per": lines,
    });
    println!("{out}");
    true
}

/// Use valid source for elaboration. The mixed litmus package includes
/// deliberate errors and would only measure time to first rejection.
fn elab_package(dir: &Path, functions: usize) -> (PathBuf, usize, usize) {
    let text = source_program(functions, &SPECS[1]);
    let path = dir.join(format!("elaboration-{functions}"));
    fs::create_dir_all(&path).expect("target/bench is writable");
    fs::write(path.join("main.prvb"), &text).expect("benchmark source");
    (path, text.lines().count(), 1)
}

// Brackets select std accessors even though their specialized bodies
// need no runtime library. Inspect the same typed declarations as the
// driver, outside the measured interval, keeping the workload unchanged.
// `measured_elab` borrows them: the driver keeps std's for the life of the
// process, so freeing them is no part of a build's cost.
fn elab_inputs(
    resolved: &proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
) -> (Store, proverb_elab::from_typed::Env) {
    let mut st = c::new_store();
    let decls: Vec<_> = proverb_types::typed_out::emit_std(resolved, checked)
        .into_iter()
        .map(|(_, tree)| tree.expect("benchmark std declaration"))
        .collect();
    let env = proverb_elab::from_typed::Env::of(&mut st, 64, &decls);
    (st, env)
}

#[inline(never)]
fn measured_elab(
    resolved: &proverb_resolve::Resolved,
    checked: proverb_types::Checked,
    threads: usize,
    mut st: Store,
    env: &proverb_elab::from_typed::Env,
) -> Result<(Store, Program), String> {
    proverb_elab::from_source::chapter13_program_parallel(
        &mut st,
        resolved,
        checked,
        env,
        c::prelude(),
        threads,
        None,
    )
    .map(|(p, _)| (st, p))
    .map_err(|e| e.why)
}

// Gate the work between elaboration and checking an already filled program.
// The driver uses the same filling path for fresh bodies.
#[inline(never)]
fn measured_fill(st: &mut Store, p: &mut Program, threads: usize) -> Result<(), String> {
    c::check::check_and_fill(st, p, &proverb_elab::from_typed::FactSearch, None, threads)
        .map_err(|e| e.to_string())
}

fn one_elab(dir: &Path, threads: usize, runs: usize, fill: bool) -> bool {
    let source = match benchmark_source(dir) {
        Ok(source) => source,
        Err(e) => {
            eprintln!("error: {e}");
            return false;
        }
    };
    // Resolve language names such as Discard just as generate() does.
    // Only the package's own typed declarations enter measured_elab.
    let sources = proverb_resolve::with_std(vec![source]);
    let parsed = proverb_resolve::parse_all(&sources, threads);
    let resolved = proverb_resolve::resolve_parsed(sources, parsed, threads);
    let mut best = f64::MAX;
    for _ in 0..runs {
        // The pipeline consumes its typed input. Recreate it outside
        // both the timer and the callgrind collection interval.
        let checked = proverb_types::check_with_locals(&resolved, threads);
        if resolved.errors() != 0 || checked.errors() != 0 {
            eprintln!("{}{}", resolved.render(), checked.render(&resolved));
            return false;
        }
        let (st, env) = elab_inputs(&resolved, &checked);
        let mut start = Instant::now();
        let (mut st, mut program) = match measured_elab(&resolved, checked, threads, st, &env) {
            Ok(input) => input,
            Err(e) => {
                eprintln!("error: {e}");
                return false;
            }
        };
        if fill {
            start = Instant::now();
            if let Err(e) = measured_fill(&mut st, &mut program, threads) {
                eprintln!("error: {e}");
                return false;
            }
        }
        best = best.min(start.elapsed().as_secs_f64());
        if best >= 1.0 {
            break;
        }
    }
    println!(
        "{}",
        json!({"parse_ms":0.0, "check_ms":best*1e3, "rss_kb":peak_rss_kb(), "accepted":true, "errors":0})
    );
    true
}

/// A package for name resolution: every litmus program in a module of its
/// own, the whole repeated in `copies` directories.
fn package(root: &Path, dir: &Path, copies: usize) -> (PathBuf, usize, usize) {
    let out = dir.join("package");
    let _ = fs::remove_dir_all(&out);
    let litmus = root.join("litmus");
    let mut lines = 0;
    let mut files = Vec::new();
    for copy in 0..copies {
        for path in crate::repo::files(&litmus, "prvb") {
            let rel = path.strip_prefix(&litmus).unwrap_or(&path);
            // Use valid module names even when the test filename contains punctuation.
            let module: Vec<String> = rel
                .with_extension("")
                .iter()
                .map(|p| p.to_string_lossy().replace(['-', '.'], "_"))
                .collect();
            let relative = format!("c{copy}/{}", module.join("/"));
            let at = out.join(&relative);
            let _ = fs::create_dir_all(&at);
            let text = fs::read_to_string(&path).unwrap_or_default();
            lines += text.lines().count();
            files.push(format!(
                "{} {relative}/main.prvb",
                relative.replace('/', "::")
            ));
            fs::write(at.join("main.prvb"), text).expect("target/bench is writable");
        }
    }
    files.sort();
    fs::write(out.join("sources.txt"), files.join("\n")).expect("benchmark file list");
    (out, lines, files.len())
}

/// Measure name resolution and type checking on one package, print their
/// lines of the table, and give the entries for the log.
fn bench_package(root: &Path, dir: &Path, exe: &Path) -> Option<Vec<Value>> {
    let mixed = package(root, dir, 200);
    let valid = elab_package(dir, SPECS[1].fns);
    let mut entries = Vec::new();
    for (stage, threads) in [
        ("resolve", 1),
        ("resolve", 0),
        ("types", 1),
        ("types", 0),
        ("elab", 1),
        ("elab", 0),
        ("fill", 1),
        ("fill", 0),
    ] {
        let &(ref package, lines, files) = if matches!(stage, "elab" | "fill") {
            &valid
        } else {
            &mixed
        };
        let out = Command::new(exe)
            .arg("bench-one")
            .arg(package)
            .args([stage, &threads.to_string()])
            .output()
            .ok()?;
        let m: Value = serde_json::from_slice(&out.stdout).ok()?;
        let ms = m["check_ms"].as_f64()?;
        let rate = lines as f64 / (ms / 1e3);
        println!(
            "{:<8} {:>7} {:>9} {:<10} {:>7} {:>10} {:>10.2} {:>12.0} {:>9.1}   (files, lines, lines/s)",
            "package",
            files,
            lines,
            stage,
            threads,
            "",
            ms,
            rate,
            m["rss_kb"].as_f64().unwrap_or(0.0) / 1024.0,
        );
        entries.push(json!({
            "stage": stage,
            "program": "package",
            "files": files,
            "lines": lines,
            "errors": m["errors"],
            "threads": threads,
            "check_ms": round(ms),
            "lines_per_s": rate.round(),
            "rss_kb": m["rss_kb"],
            "instructions": (threads == 1)
                .then(|| instructions(exe, package, stage))
                .flatten(),
        }));
    }
    Some(entries)
}

/// Source text for the parser: every litmus program the parser accepts,
/// one after another, repeated until there are at least `bytes` of it. A
/// file is a list of declarations, so the whole is one long file. A program
/// that expects a syntax error (`//~ error[P00..]`, the parser's codes) is
/// left out: the measure is of the parser on programs it accepts.
fn source(root: &Path, bytes: usize) -> String {
    let mut once = String::new();
    for path in crate::repo::files(&root.join("litmus"), "prvb") {
        let text = fs::read_to_string(&path).unwrap_or_default();
        if text.contains("//~ error[P00") {
            continue;
        }
        once.push_str(&text);
        once.push('\n');
    }
    let mut text = String::with_capacity(bytes + once.len());
    while text.len() < bytes && !once.is_empty() {
        text.push_str(&once);
    }
    text
}

/// Measure the parser on `source`, print the line of the table, and give
/// the entry for the log.
fn bench_parse(root: &Path, dir: &Path, exe: &Path) -> Option<Value> {
    let text = source(root, 4 << 20);
    let file = dir.join("source.prvb");
    fs::write(&file, &text).expect("target/bench is writable");
    let out = Command::new(exe)
        .arg("bench-one")
        .arg(&file)
        .args(["parse", "1"])
        .output()
        .ok()?;
    let m: Value = serde_json::from_slice(&out.stdout).ok()?;
    if m["accepted"] != json!(true) {
        eprintln!(
            "error: the parser rejects the litmus programs: {}",
            m["error"]
        );
        return None;
    }
    let ms = m["check_ms"].as_f64()?;
    let lines = text.lines().count();
    let rate = lines as f64 / (ms / 1e3);
    println!(
        "{:<8} {:>7} {:>9} {:<10} {:>7} {:>10} {:>10.2} {:>12.0} {:>9.1}   (lines, lines/s; {:.0} MB/s)",
        "source",
        "",
        lines,
        "parse",
        1,
        "",
        ms,
        rate,
        m["rss_kb"].as_f64().unwrap_or(0.0) / 1024.0,
        text.len() as f64 / 1e6 / (ms / 1e3),
    );
    Some(json!({
        "stage": "parse",
        "program": "source",
        "lines": lines,
        "bytes": text.len(),
        "elements": m["elements"],
        "threads": 1,
        "parse_ms": round(ms),
        "lines_per_s": rate.round(),
        "mb_per_s": round(text.len() as f64 / 1e6 / (ms / 1e3)),
        "rss_kb": m["rss_kb"],
        "instructions": instructions(exe, &file, "parse"),
    }))
}

/// Instructions executed by one check, counted by valgrind; `None` if
/// valgrind is not installed or the program could not make the measurement,
/// with the reason printed. Unlike a time, the count is the same from one
/// run to the next on one machine and one build.
fn instructions(exe: &Path, file: &Path, which: &str) -> Option<u64> {
    let counted = Command::new("valgrind")
        .arg("--tool=callgrind")
        // only the total is read, and two counts can run at once
        .arg("--callgrind-out-file=/dev/null")
        // Filling prepares its input with measured_elab outside the timer.
        .arg(if which == "fill" {
            "--toggle-collect=*bench*measured_fill*"
        } else {
            "--toggle-collect=*bench*measured*"
        })
        .arg(exe)
        .arg("bench-one")
        .arg(file)
        .args([which, "1", "once"])
        .output()
        .map_err(|e| format!("valgrind did not start: {e}"))
        .and_then(|out| {
            // a program that does not know `bench-one`, or cannot read the
            // file, fails or counts nothing: that is no measurement
            if !out.status.success() {
                return Err(format!("it ended with {}{}", out.status, tail(&out.stderr)));
            }
            measured_instructions(which, &out.stdout, &out.stderr)
        });
    counted
        .map_err(|why| {
            eprintln!(
                "counting `{which}` of `{}` with {} failed: {why}",
                file.display(),
                exe.display()
            );
        })
        .ok()
}

/// The last lines a program wrote, each on a line of its own.
fn tail(written: &[u8]) -> String {
    let said = String::from_utf8_lossy(written);
    let last: Vec<_> = said.lines().rev().take(8).collect();
    last.iter().rev().map(|l| format!("\n  {l}")).collect()
}

fn measured_instructions(which: &str, stdout: &[u8], stderr: &[u8]) -> Result<u64, String> {
    let measurement = serde_json::from_slice::<Value>(stdout)
        .map_err(|e| format!("its output is no measurement ({e}){}", tail(stdout)))?;
    if which == "chapter13" && measurement["accepted"] != true {
        return Err(format!(
            "the program was rejected: {}",
            measurement["error"]
        ));
    }
    let per = measurement["per"].as_u64().unwrap_or(1);
    let said = String::from_utf8_lossy(stderr);
    let total = said
        .lines()
        .find_map(|l| l.split("Collected :").nth(1))
        .ok_or_else(|| format!("valgrind reported no total{}", tail(stderr)))?;
    match total.trim().parse::<u64>() {
        Ok(n) if n / per > 0 => Ok(n / per),
        _ => Err(format!(
            "valgrind counted `{}` instructions over {per}{}",
            total.trim(),
            tail(stderr)
        )),
    }
}

fn sh(root: &Path, cmd: &str, args: &[&str]) -> String {
    Command::new(cmd)
        .args(args)
        .current_dir(root)
        .output()
        .ok()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default()
}

/// Where a record was measured.
pub fn machine(root: &Path) -> Value {
    let cpu = if cfg!(target_os = "macos") {
        Some(sh(root, "sysctl", &["-n", "machdep.cpu.brand_string"])).filter(|s| !s.is_empty())
    } else {
        fs::read_to_string("/proc/cpuinfo").ok().and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("model name"))
                .and_then(|l| l.split(':').nth(1).map(|v| v.trim().to_string()))
        })
    };
    let cpu = cpu.unwrap_or_else(|| "unknown".to_string());
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    json!({ "cpu": cpu, "cores": cores })
}

/// Generate every program, measure every configuration, print a table, and
/// with `record`, add a line to `perf/log.jsonl`.
pub fn run(root: &Path, record: bool, note: &str, only: Option<&str>) -> bool {
    if cfg!(debug_assertions) {
        eprintln!("error: bench-run was built without optimization; use `cargo xtask bench`");
        return false;
    }
    let dir = root.join("compiler/target/bench");
    let _ = fs::create_dir_all(&dir);
    let exe = std::env::current_exe().expect("this program has a path");
    let mut results = Vec::new();
    let mut ok = true;
    println!(
        "{:<8} {:>7} {:>9} {:<10} {:>7} {:>10} {:>10} {:>12} {:>9}",
        "program",
        "fns",
        "stmts",
        "checker",
        "threads",
        "parse ms",
        "check ms",
        "stmts/s",
        "rss MB"
    );
    if only.is_none_or(|o| o == "source") {
        match bench_parse(root, &dir, &exe) {
            Some(entry) => results.push(entry),
            None => ok = false,
        }
    }
    if only.is_none_or(|o| o == "package") {
        match bench_package(root, &dir, &exe) {
            Some(entries) => results.extend(entries),
            None => ok = false,
        }
    }
    if only.is_none_or(|o| o == "imports") {
        match bench_imports(&dir, &exe) {
            Some(entries) => results.extend(entries),
            None => ok = false,
        }
    }
    for spec in SPECS {
        if only.is_some_and(|o| o != spec.name) {
            continue;
        }
        let prog = generate(spec);
        let stmts = statements(&prog);
        let text = prog.json();
        let file: PathBuf = dir.join(format!("{}.json", spec.name));
        fs::write(&file, &text).expect("target/bench is writable");
        for (which, threads) in CONFIGS {
            let out = Command::new(&exe)
                .arg("bench-one")
                .arg(&file)
                .arg(which)
                .arg(threads.to_string())
                .output();
            let parsed: Option<Value> = out
                .ok()
                .filter(|o| o.status.success())
                .and_then(|o| serde_json::from_slice(&o.stdout).ok());
            let Some(m) = parsed else {
                eprintln!("error: measuring {} with {which} failed", spec.name);
                ok = false;
                continue;
            };
            if m["accepted"] != json!(true) {
                eprintln!(
                    "error: {which} rejects the generated program {}: {}",
                    spec.name, m["error"]
                );
                ok = false;
            }
            let check_ms = m["check_ms"].as_f64().unwrap_or(0.0);
            let rate = if check_ms > 0.0 {
                stmts as f64 / (check_ms / 1e3)
            } else {
                0.0
            };
            println!(
                "{:<8} {:>7} {:>9} {:<10} {:>7} {:>10.1} {:>10.2} {:>12.0} {:>9.1}",
                spec.name,
                spec.fns,
                stmts,
                which,
                threads,
                m["parse_ms"].as_f64().unwrap_or(0.0),
                check_ms,
                rate,
                m["rss_kb"].as_f64().unwrap_or(0.0) / 1024.0
            );
            // counted for the compiler's checker on one thread
            let instrs = (*which == "chapter13" && *threads == 1)
                .then(|| instructions(&exe, &file, which))
                .flatten();
            results.push(json!({
                "stage": match *which { "erase" => "erase", "backend-c" => "backend-c", "backend-prepare" => "backend-prepare", _ => "core-check" },
                "prepare_ms": m["prepare_ms"],
                "output_bytes": m["output_bytes"],
                "instructions": instrs,
                "program": spec.name, "workload": "chapter13",
                "fns": spec.fns,
                "units": spec.units,
                "scoped": spec.scoped,
                "stmts": stmts,
                "bytes": text.len(),
                "checker": which,
                "threads": threads,
                "parse_ms": round(m["parse_ms"].as_f64().unwrap_or(0.0)),
                "check_ms": round(check_ms),
                "stmts_per_s": rate.round(),
                "rss_kb": m["rss_kb"],
            }));
        }
    }
    if record && ok {
        let dirty = !sh(root, "git", &["status", "--porcelain"]).is_empty();
        let line = json!({
            "date": sh(root, "date", &["-u", "+%Y-%m-%d"]),
            "commit": format!(
                "{}{}",
                sh(root, "git", &["rev-parse", "--short", "HEAD"]),
                if dirty { "+changes" } else { "" }
            ),
            "note": note,
            "machine": machine(root),
            "results": results,
        });
        let path = root.join("perf/log.jsonl");
        let _ = fs::create_dir_all(path.parent().unwrap());
        let mut all = fs::read_to_string(&path).unwrap_or_default();
        all.push_str(&line.to_string());
        all.push('\n');
        fs::write(&path, all).expect("perf/log.jsonl is writable");
        println!("recorded in perf/log.jsonl");
    }
    ok
}

fn round(ms: f64) -> f64 {
    (ms * 1000.0).round() / 1000.0
}

/// `cargo xtask bench`: build with optimization, then run `bench-run`.
pub fn launch(root: &Path, args: &[String]) -> bool {
    Command::new("cargo")
        .args([
            "run",
            "--release",
            "--quiet",
            "--package",
            "xtask",
            "--",
            "bench-run",
        ])
        .args(args)
        .current_dir(root.join("compiler"))
        .status()
        .is_ok_and(|s| s.success())
}

/// The programs the gate counts: one of short functions, one of long.
const GATED: &[&str] = &["small", "long"];

/// `cargo xtask bench-gate`: build with optimization, then run `gate`.
pub fn launch_gate(root: &Path, args: &[String]) -> bool {
    Command::new("cargo")
        .args([
            "run",
            "--release",
            "--quiet",
            "--package",
            "xtask",
            "--",
            "bench-gate-run",
        ])
        .args(args)
        .current_dir(root.join("compiler"))
        .status()
        .is_ok_and(|s| s.success())
}

/// Compare the instructions the checker executes here with what it executes
/// at the commit of `base` that this tree contains, both built and counted
/// on this machine. What `base` gained since then is not here, so counting
/// it would lay its changes to the cost on this tree. Fails if any program
/// costs more than `limit` percent more.
pub fn gate(root: &Path, base: &str, limit: f64) -> bool {
    let start = sh(root, "git", &["merge-base", base, "HEAD"]);
    if start.is_empty() {
        eprintln!("error: {base} and this tree share no commit; fetch the history");
        return false;
    }
    let base = start.as_str();
    let dir = root.join("compiler/target/bench");
    let _ = fs::create_dir_all(&dir);
    let exe = std::env::current_exe().expect("this program has a path");
    let mut files: Vec<(&str, PathBuf, &str)> = SPECS
        .iter()
        .filter(|s| GATED.contains(&s.name))
        .map(|spec| {
            let file = dir.join(format!("{}.json", spec.name));
            let text = generate(spec).json();
            fs::write(&file, text).expect("target/bench is writable");
            (spec.name, file, "chapter13")
        })
        .collect();
    let file = dir.join("source.prvb");
    fs::write(&file, source(root, 1 << 20)).expect("target/bench is writable");
    files.push(("source", file, "parse"));
    let (package, _, _) = package(root, &dir, 20);
    files.push(("package", package.clone(), "resolve"));
    files.push(("types", package, "types"));
    files.push(("elab", elab_package(&dir, SPECS[1].fns).0, "elab"));
    // Count one complete rotation of the templates. Proof search on
    // 1,000 functions under Callgrind would dominate the entire gate.
    files.push(("fill", elab_package(&dir, UNITS.len()).0, "fill"));
    // Counting the standard library takes minutes, so it runs beside the
    // rest. The program carries the library, and no file is read.
    let std_row = ("std/line", PathBuf::new(), "std");
    let count_std = |exe: &Path| {
        let exe = exe.to_owned();
        std::thread::spawn(move || instructions(&exe, Path::new(""), "std"))
    };
    let std_here = count_std(&exe);
    let Some(mut here): Option<Vec<u64>> = files
        .iter()
        .map(|(name, f, which)| {
            let count = instructions(&exe, f, which);
            if count.is_none() {
                eprintln!("error: row `{name}` was lost");
            }
            count
        })
        .collect()
    else {
        eprintln!("error: instructions could not be counted; the reason is above");
        return false;
    };

    // the base, checked out and built beside this tree
    let tree = dir.join("base");
    let tree_str = tree.to_string_lossy().to_string();
    sh(root, "git", &["worktree", "remove", "--force", &tree_str]);
    let added = Command::new("git")
        .args(["worktree", "add", "--quiet", "--detach", &tree_str, base])
        .current_dir(root)
        .status()
        .is_ok_and(|s| s.success());
    if !added {
        eprintln!("error: could not check out {base}");
        return false;
    }
    let target = dir.join("base-target");
    let built = Command::new("cargo")
        .args(["build", "--release", "--quiet", "--package", "xtask"])
        .env("CARGO_TARGET_DIR", &target)
        .current_dir(tree.join("compiler"))
        .status()
        .is_ok_and(|s| s.success());
    let base_exe = target.join("release/xtask");
    // what the base cannot measure, because it has no such stage, is not compared
    let std_there = built.then(|| count_std(&base_exe));
    let mut there = Vec::new();
    let mut missing_core = false;
    for (name, file, which) in &files {
        let mut count = built
            .then(|| instructions(&base_exe, file, which))
            .flatten();
        if *which == "chapter13" && count.is_none() {
            // A changed prelude can make the base reject a generated
            // program in its first function (e.g. List's new level).
            // Ask that revision to elaborate the same workload in its
            // own format. Never time a failed check as a baseline.
            eprintln!("regenerating {name} with the base compiler");
            let generated = tree
                .join("compiler/target/bench")
                .join(format!("{name}.json"));
            if built
                && Command::new(&base_exe)
                    .args(["bench-run", "--only", name])
                    .current_dir(&tree)
                    .output()
                    .is_ok_and(|out| out.status.success())
            {
                count = instructions(&base_exe, &generated, which);
            }
            missing_core |= count.is_none();
        }
        there.push(count);
    }
    sh(root, "git", &["worktree", "remove", "--force", &tree_str]);
    let Some(count) = std_here.join().expect("counting does not panic") else {
        eprintln!("error: checking the standard library could not be counted");
        return false;
    };
    files.push(std_row);
    here.push(count);
    there.push(std_there.and_then(|t| t.join().expect("counting does not panic")));
    if missing_core {
        eprintln!("error: the base could not check a complete Core workload");
        return false;
    }
    let mut ok = true;
    println!(
        "{:<8} {:>14} {:>14} {:>8}",
        "program", "base", "here", "change"
    );
    for (((name, _, _), b), h) in files.iter().zip(&there).zip(&here) {
        let Some(b) = b else {
            println!("{name:<8} {:>14} {h:>14} {:>8}", "none", "new");
            continue;
        };
        let change = (*h as f64 / *b as f64 - 1.0) * 100.0;
        println!("{name:<8} {b:>14} {h:>14} {change:>+7.2}%");
        if change > limit {
            ok = false;
        }
    }
    if !ok {
        eprintln!(
            "error: a measured stage executes over {limit}% more instructions than at {base}"
        );
    }
    ok
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_rejected_core_program_is_not_a_measurement() {
        let count = |out| measured_instructions("chapter13", out, b"Collected : 1234");
        let why = count(br#"{"accepted":false,"error":"no proof"}"#).unwrap_err();
        assert!(why.contains("no proof"), "{why}");
        assert_eq!(count(br#"{"accepted":true}"#), Ok(1234));
    }

    #[test]
    fn mixed_benchmark_reads_every_generated_module() {
        let dir = std::env::temp_dir().join(format!("proverb-mixed-bench-{}", std::process::id()));
        fs::create_dir_all(dir.join("litmus/topic")).unwrap();
        fs::write(
            dir.join("litmus/topic/case.accept.prvb"),
            "pub fn same() {}",
        )
        .unwrap();
        let (input, _, count) = package(&dir, &dir, 2);
        assert_eq!(count, 2);
        let source = benchmark_source(&input).unwrap();
        assert_eq!(source.files.len(), count);
        let resolved = proverb_resolve::resolve(vec![source]);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn import_programs_resolve_with_the_built_in_crates() {
        let dir = std::env::temp_dir().join(format!("proverb-import-bench-{}", std::process::id()));
        for named in [false, true] {
            let (_, resolved) = resolve_imports(&imports_package(&dir, named), 2).unwrap();
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn peak_memory_counts_in_kilobytes() {
        const USED: usize = 64 << 20;
        std::hint::black_box(vec![1u8; USED]);
        let peak = peak_rss_kb();
        // The same number in bytes or in pages is outside.
        assert!((USED as u64 / 1024..16 << 20).contains(&peak), "{peak}");
    }

    #[test]
    fn generated_workloads_resolve_language_names_in_the_package_runner() {
        let dir = std::env::temp_dir().join(format!("proverb-elab-bench-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join("main.prvb");
        fs::write(&path, source_program(1, &SPECS[0])).unwrap();
        let ok = one_elab(&dir, 2, 1, false) && one_elab(&dir, 2, 1, true);
        fs::write(&path, "fn bad(n: u32) { prove(n === 7); }").unwrap();
        let rejects = one_elab(&dir, 1, 1, false) && !one_elab(&dir, 1, 1, true);
        fs::remove_file(path).unwrap();
        fs::remove_dir(dir).unwrap();
        assert!(ok && rejects);
    }

    #[test]
    fn generated_workloads_verify_and_erase_after_serialization() {
        for scoped in [true, false] {
            let spec = Spec {
                name: "test",
                fns: 9,
                units: 7,
                scoped,
            };
            let p = generate(&spec);
            let count = statements(&p);
            let p = PreludeProgram::parse(&p.json()).unwrap();
            assert_eq!(count, statements(&p));
            let mut st = p.store();
            let checked = Checked13::verifying_parallel(&mut st, &p.program, None, 2).unwrap();
            let ir = erase(&checked, proverb_target::Target::LITTLE_64, 1).unwrap();
            assert_eq!(
                ir.functions
                    .iter()
                    .filter(|f| f.name.contains("bench_function_"))
                    .count(),
                9
            );
        }
    }
}
