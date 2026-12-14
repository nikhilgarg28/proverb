//! `cargo xtask bench`: how long the core checker takes on programs of known
//! size, and the log of those times in `perf/log.jsonl`.
//!
//! The programs are generated, so that their size can be chosen and so that
//! a time can be divided by a count of statements. Each function is a run of
//! units, and each unit is a few statements of one kind the checker treats
//! differently: heap cells, arithmetic under a test, a loop, a struct that
//! owns a permission, a lifetime, a call that changes its argument, and a
//! `case`. Every measurement is taken in a process of its own, so that the
//! peak memory reported belongs to that measurement alone.

use proverb_core::syntax::*;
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

fn int() -> Ty {
    Ty::Int(32)
}
fn loc(x: &str) -> Place {
    Place::Loc(x.to_string())
}
fn copy(x: &str) -> Operand {
    Operand::Copy(loc(x))
}
fn mv(x: &str) -> Operand {
    Operand::Move(loc(x))
}
fn var(x: &str, t: Ty) -> Stmt {
    Stmt::Var(x.to_string(), t)
}
fn set(x: &str, r: RVal) -> Stmt {
    Stmt::Assign(loc(x), r)
}
fn end(x: &str) -> Stmt {
    Stmt::End(x.to_string())
}
fn call(f: &str, args: Vec<Arg>, largs: Vec<LArg>, binds: &[&str]) -> RVal {
    RVal::Call(
        f.to_string(),
        args,
        largs,
        binds.iter().map(|b| b.to_string()).collect(),
    )
}
fn eq(a: Term, b: Term) -> Term {
    Term::App(
        Box::new(Term::App(
            Box::new(Term::Const("eq".to_string())),
            Box::new(a),
        )),
        Box::new(b),
    )
}

/// One unit of kind `kind`, with every name it declares ending in `n`.
fn unit(kind: usize, n: usize, scoped: bool, out: &mut Vec<Stmt>) {
    let x = |s: &str| format!("{s}{n}");
    let c = (n % 50) as u64 + 1;
    let mut ends: Vec<String> = Vec::new();
    match kind {
        // allocate, write, read, prove what was read, take, free
        0 => {
            let (p, r, v, w, q) = (x("p"), x("r"), x("v"), x("w"), x("q"));
            let (u, pt, u2) = (x("u"), x("pt"), x("uu"));
            out.push(var(&p, Ty::Ptr(Box::new(int()))));
            out.push(set(&p, call("alloc", vec![], vec![], &[&u])));
            out.push(var(&r, Ty::Unit));
            out.push(set(
                &r,
                call(
                    "init",
                    vec![Arg::Val(copy(&p)), Arg::Val(Operand::Nat(c))],
                    vec![LArg::Own(u.clone())],
                    &[&pt],
                ),
            ));
            out.push(var(&v, int()));
            out.push(set(
                &v,
                call(
                    "read",
                    vec![Arg::Val(copy(&p))],
                    vec![LArg::Shr(pt.clone())],
                    &[],
                ),
            ));
            out.push(Stmt::Prove(eq(Term::Var(v.clone()), Term::Nat(c))));
            out.push(var(&w, int()));
            out.push(set(
                &w,
                call(
                    "take",
                    vec![Arg::Val(copy(&p))],
                    vec![LArg::Own(pt)],
                    &[&u2],
                ),
            ));
            out.push(var(&q, Ty::Unit));
            out.push(set(
                &q,
                call("free", vec![Arg::Val(copy(&p))], vec![LArg::Own(u2)], &[]),
            ));
            ends.extend([p, r, v, w, q]);
        }
        // a division that a test makes safe
        1 => {
            let (a, t, d) = (x("a"), x("t"), x("d"));
            out.push(var(&a, int()));
            out.push(set(
                &a,
                call("opaque", vec![Arg::Val(Operand::Nat(c))], vec![], &[]),
            ));
            out.push(var(&t, Ty::Bool));
            out.push(set(
                &t,
                RVal::Prim("lt".to_string(), Operand::Nat(0), copy(&a)),
            ));
            out.push(Stmt::Ite(
                copy(&t),
                Box::new(Stmt::Block(vec![
                    var(&d, int()),
                    set(
                        &d,
                        RVal::Prim("div".to_string(), Operand::Nat(100), copy(&a)),
                    ),
                    end(&d),
                ])),
                Box::new(Stmt::Skip),
            ));
            ends.extend([a, t]);
        }
        // a counting loop
        2 => {
            let (i, cnd, j, l) = (x("i"), x("c"), x("j"), x("L"));
            out.push(var(&i, int()));
            out.push(set(&i, RVal::Use(Operand::Nat(0))));
            out.push(Stmt::Loop(
                l.clone(),
                Box::new(Stmt::Block(vec![
                    var(&cnd, Ty::Bool),
                    set(
                        &cnd,
                        RVal::Prim("lt".to_string(), copy(&i), Operand::Nat(3)),
                    ),
                    Stmt::Ite(
                        copy(&cnd),
                        Box::new(end(&cnd)),
                        Box::new(Stmt::Block(vec![end(&cnd), Stmt::Brk(l.clone())])),
                    ),
                    var(&j, int()),
                    set(&j, RVal::Prim("add".to_string(), mv(&i), Operand::Nat(1))),
                    set(&i, RVal::Use(mv(&j))),
                    end(&j),
                    Stmt::Cont(l),
                ])),
            ));
            ends.push(i);
        }
        // a struct that owns its cell: made, then taken apart
        3 => {
            let (b, w) = (x("b"), x("w"));
            out.push(var(&b, Ty::Named("Box".to_string())));
            out.push(set(&b, call("make", vec![], vec![], &[])));
            out.push(var(&w, int()));
            out.push(set(
                &w,
                call("destroy", vec![Arg::Val(mv(&b))], vec![], &[]),
            ));
            ends.extend([w, b]);
        }
        // a lifetime: lend, read through the reference, end
        4 => {
            let (y, r, a, v) = (x("y"), x("r"), x("a"), x("v"));
            out.push(var(&y, int()));
            out.push(set(&y, RVal::Use(Operand::Nat(c))));
            out.push(Stmt::Lend(r.clone(), y.clone(), a.clone(), false));
            out.push(var(&v, int()));
            out.push(set(
                &v,
                call(
                    "get",
                    vec![Arg::Val(copy(&r))],
                    vec![LArg::Shr(a.clone())],
                    &[],
                ),
            ));
            out.push(Stmt::Unlend(y.clone(), a));
            ends.extend([v, r, y]);
        }
        // a call that changes its argument, and a proof of what it did
        5 => {
            let (a, r) = (x("a"), x("r"));
            out.push(var(&a, int()));
            out.push(set(&a, RVal::Use(Operand::Nat(c))));
            out.push(var(&r, Ty::Unit));
            out.push(set(&r, call("bump", vec![Arg::Mut(loc(&a))], vec![], &[])));
            out.push(Stmt::Prove(eq(Term::Var(a.clone()), Term::Nat(c + 1))));
            ends.extend([r, a]);
        }
        // a case whose arm must deal with a linear payload
        _ => {
            let (t, e, t2, r) = (x("t"), x("e"), x("s"), x("r"));
            out.push(var(&t, Ty::Named("Ticket".to_string())));
            out.push(set(&t, call("mint", vec![], vec![], &[])));
            out.push(var(&e, Ty::Named("Res".to_string())));
            out.push(set(&e, call("fail", vec![Arg::Val(mv(&t))], vec![], &[])));
            out.push(Stmt::CaseE(
                mv(&e),
                vec![
                    Arm {
                        variant: "Ok".to_string(),
                        binds: vec![],
                        body: Stmt::Skip,
                    },
                    Arm {
                        variant: "Err".to_string(),
                        binds: vec![t2.clone()],
                        body: Stmt::Block(vec![
                            var(&r, Ty::Unit),
                            set(&r, call("redeem", vec![Arg::Val(mv(&t2))], vec![], &[])),
                            end(&r),
                            end(&t2),
                        ]),
                    },
                ],
            ));
            ends.extend([e, t]);
        }
    }
    if scoped {
        out.extend(ends.iter().map(|x| end(x)));
    }
}

const KINDS: usize = 7;

fn generate(spec: &Spec) -> Program {
    let mut prog: Program = serde_json::from_str(include_str!("bench_base.json"))
        .expect("bench_base.json is a program");
    for f in 0..spec.fns {
        let mut body = Vec::new();
        for u in 0..spec.units {
            unit((f + u) % KINDS, u, spec.scoped, &mut body);
        }
        body.push(Stmt::Ret(mv("x"), vec![]));
        prog.fns.push(FnDecl {
            trusted: None,
            intrinsic: None,
            permission_step: false,
            deed_contract: None,
            lresults: Vec::new(),
            ret_mode: proverb_core::Mode::Val,
            typed_postcondition: None,
            linkage: proverb_core::Linkage::Internal,
            name: format!("f{f}"),
            params: vec![Param {
                name: "x".to_string(),
                mode: Mode::Val,
                ty: int(),
            }],
            lparams: vec![],
            needs: vec![],
            needs_p: vec![],
            ret: int(),
            gives: vec![],
            gives_p: vec![],
            body: Some(Stmt::Block(body)),
        });
    }
    prog
}

/// The same workloads, with public scalar roots so C compilation must retain
/// each generated function rather than discard an unused translation unit.
pub(super) fn backend_program(functions: usize, units: usize) -> Program {
    let mut p = generate(&Spec {
        name: "backend",
        fns: functions,
        units,
        scoped: true,
    });
    let base = p.fns.len() - functions;
    for (i, f) in p.fns[base..].iter_mut().enumerate() {
        f.linkage = proverb_core::Linkage::Export(format!("bench_function_{i}"));
    }
    p
}

/// Statements, not counting blocks and `skip`.
fn count(s: &Stmt) -> usize {
    match s {
        Stmt::Skip => 0,
        Stmt::Block(ss) => ss.iter().map(count).sum(),
        Stmt::Ite(_, t, e) => 1 + count(t) + count(e),
        Stmt::CaseE(_, arms) => 1 + arms.iter().map(|a| count(&a.body)).sum::<usize>(),
        Stmt::Loop(_, b) => 1 + count(b),
        _ => 1,
    }
}

fn statements(p: &Program) -> usize {
    p.fns
        .iter()
        .filter_map(|f| f.body.as_ref())
        .map(count)
        .sum()
}

/// The checkers that can be measured: a name, and the function.
type Checker = fn(&Program, usize) -> Result<(), String>;

fn checker(name: &str) -> Option<Checker> {
    match name {
        "interned" => Some(proverb_core::check_program_on),
        _ => None,
    }
}

/// The configurations measured for each program: checker, threads (0 = all).
const CONFIGS: &[(&str, usize)] = &[
    ("interned", 1),
    ("interned", 0),
    ("erase", 1),
    ("erase", 0),
    ("backend-prepare", 1),
    ("backend-prepare", 0),
    ("backend-c", 1),
    ("backend-c", 0),
];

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
fn measured(run: Checker, prog: &Program, threads: usize) -> Result<(), String> {
    run(prog, threads)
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
    if which == "imports" {
        return one_imports(Path::new(file), threads, runs);
    }
    if which == "elab" {
        return one_elab(Path::new(file), threads, runs);
    }
    let text = fs::read_to_string(file).unwrap_or_default();
    if which == "parse" {
        return one_parse(&text, runs);
    }
    if matches!(which.as_str(), "erase" | "backend-c" | "backend-prepare") {
        return one_runtime(&text, which, threads, runs);
    }
    let Some(run) = checker(which) else {
        eprintln!("error: no checker named {which}");
        return false;
    };
    let t0 = Instant::now();
    let prog: Program = match serde_json::from_str(&text) {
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
        verdict = measured(run, &prog, threads);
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
    let p: Program = serde_json::from_str(text).expect("generated core is JSON");
    let parse_ms = start.elapsed().as_secs_f64() * 1000.0;
    let start = Instant::now();
    let checked = match proverb_erase::Checked::new(&p) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {e}");
            return false;
        }
    };
    let prepare_ms = start.elapsed().as_secs_f64() * 1000.0;
    let ir = if which != "erase" {
        match proverb_erase::erase(&checked, 1) {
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
            let out = match proverb_erase::erase(&checked, threads) {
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

/// One measurement of name resolution on the package in `dir`. Parsing is
/// done before each run and is not measured.
fn one_resolve(dir: &Path, threads: usize, runs: usize) -> bool {
    let sources = match proverb_resolve::PackageSource::read(dir) {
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

/// One measurement of name resolution on the organized package in `dir`,
/// with the standard library. Reading and parsing are not measured.
fn one_imports(dir: &Path, threads: usize, runs: usize) -> bool {
    let cfg = proverb_syntax::configuration::Configuration::default();
    let read = || {
        let own = proverb_resolve::organization::read_crate(
            dir,
            &dir.join("src/lib.prvb"),
            "imports",
            &cfg,
        )?;
        let std = proverb_resolve::organized_standard(proverb_target::Target::host());
        let sources = vec![own.source, std.source];
        let mut parsed = own.parsed;
        parsed.extend(std.parsed);
        let mut organization: Vec<_> = own.modules.into_iter().map(Some).collect();
        organization.extend(std.modules.into_iter().map(Some));
        Ok::<_, std::io::Error>((sources, parsed, organization))
    };
    let started = Instant::now();
    let mut best = f64::MAX;
    let mut errors = 0;
    for _ in 0..runs {
        let (sources, parsed, organization) = match read() {
            Ok(input) => input,
            Err(e) => {
                eprintln!("error: {}: {e}", dir.display());
                return false;
            }
        };
        let t = Instant::now();
        let resolved = measured_imports(sources, parsed, organization, threads);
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
            "instructions": instructions(exe, dir, &package, "imports"),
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
    let sources = match proverb_resolve::PackageSource::read(dir) {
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

/// Elaboration's measured call; see `measured`.
#[inline(never)]
fn measured_elab(
    resolved: &proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
    threads: usize,
) -> proverb_elab::Elaborated {
    proverb_elab::elaborate(resolved, checked, threads)
}

/// One measurement of elaboration on the package in `dir`. The stages
/// before it are run once, before, and are not measured.
fn one_elab(dir: &Path, threads: usize, runs: usize) -> bool {
    let sources = match proverb_resolve::PackageSource::read(dir) {
        // every package is resolved against the standard library
        Ok(s) => proverb_resolve::with_std(vec![s]),
        Err(e) => {
            eprintln!("error: {}: {e}", dir.display());
            return false;
        }
    };
    let parsed = proverb_resolve::parse_all(&sources, threads);
    let resolved = proverb_resolve::resolve_parsed(sources, parsed, threads);
    let checked = proverb_types::check_with_locals(&resolved, threads);
    let started = Instant::now();
    let mut best = f64::MAX;
    let mut left_out = 0;
    for _ in 0..runs {
        let t = Instant::now();
        let elaborated = measured_elab(&resolved, &checked, threads);
        best = best.min(t.elapsed().as_secs_f64());
        left_out = elaborated.diags.len();
        if started.elapsed().as_secs_f64() > 1.0 {
            break;
        }
    }
    let out = json!({
        "parse_ms": 0.0,
        "check_ms": best * 1e3,
        "rss_kb": peak_rss_kb(),
        // most litmus programs are outside what elaboration covers yet
        "accepted": true,
        "errors": left_out,
    });
    println!("{out}");
    true
}

/// A package for name resolution: every litmus program in a module of its
/// own, the whole repeated in `copies` directories.
fn package(root: &Path, dir: &Path, copies: usize) -> (PathBuf, usize, usize) {
    let out = dir.join("package");
    let _ = fs::remove_dir_all(&out);
    let litmus = root.join("litmus");
    let (mut lines, mut files) = (0, 0);
    for copy in 0..copies {
        for path in crate::repo::files(&litmus, "prvb") {
            let rel = path.strip_prefix(&litmus).unwrap_or(&path);
            // a directory is a module, so its name is one a module can have
            let module: Vec<String> = rel
                .with_extension("")
                .iter()
                .map(|p| p.to_string_lossy().replace(['-', '.'], "_"))
                .collect();
            let at = out.join(format!("c{copy}")).join(module.join("/"));
            let _ = fs::create_dir_all(&at);
            let text = fs::read_to_string(&path).unwrap_or_default();
            lines += text.lines().count();
            files += 1;
            fs::write(at.join("main.prvb"), text).expect("target/bench is writable");
        }
    }
    (out, lines, files)
}

/// Measure name resolution and type checking on one package, print their
/// lines of the table, and give the entries for the log.
fn bench_package(root: &Path, dir: &Path, exe: &Path) -> Option<Vec<Value>> {
    let (package, lines, files) = package(root, dir, 200);
    let mut entries = Vec::new();
    for (stage, threads) in [
        ("resolve", 1),
        ("resolve", 0),
        ("types", 1),
        ("types", 0),
        ("elab", 1),
        ("elab", 0),
    ] {
        let out = Command::new(exe)
            .arg("bench-one")
            .arg(&package)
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
                .then(|| instructions(exe, dir, &package, stage))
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
        "instructions": instructions(exe, dir, &file, "parse"),
    }))
}

/// Instructions executed by one check, counted by valgrind; `None` if
/// valgrind is not installed or the program could not make the measurement.
/// Unlike a time, the count is the same from one
/// run to the next on one machine and one build.
fn instructions(exe: &Path, dir: &Path, file: &Path, which: &str) -> Option<u64> {
    let out = Command::new("valgrind")
        .arg("--tool=callgrind")
        .arg(format!(
            "--callgrind-out-file={}",
            dir.join("callgrind.out").display()
        ))
        .arg("--toggle-collect=*bench*measured*")
        .arg(exe)
        .arg("bench-one")
        .arg(file)
        .args([which, "1", "once"])
        .output()
        .ok()?;
    // a program that does not know `bench-one`, or cannot read the file,
    // fails or counts nothing: that is no measurement
    if !out.status.success() {
        return None;
    }
    String::from_utf8_lossy(&out.stderr)
        .lines()
        .find_map(|l| l.split("Collected :").nth(1))
        .and_then(|n| n.trim().parse().ok())
        .filter(|n| *n > 0)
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

fn machine() -> Value {
    let cpu = fs::read_to_string("/proc/cpuinfo")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("model name"))
                .and_then(|l| l.split(':').nth(1).map(|v| v.trim().to_string()))
        })
        .unwrap_or_else(|| "unknown".to_string());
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
        let text = serde_json::to_string(&prog).expect("a program serializes");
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
            let instrs = (*which == "interned" && *threads == 1)
                .then(|| instructions(&exe, &dir, &file, which))
                .flatten();
            results.push(json!({
                "stage": match *which { "erase" => "erase", "backend-c" => "backend-c", "backend-prepare" => "backend-prepare", _ => "core-check" },
                "prepare_ms": m["prepare_ms"],
                "output_bytes": m["output_bytes"],
                "instructions": instrs,
                "program": spec.name,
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
            "machine": machine(),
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
/// at `base`, both built and counted on this machine. Fails if any program
/// costs more than `limit` percent more.
pub fn gate(root: &Path, base: &str, limit: f64) -> bool {
    let dir = root.join("compiler/target/bench");
    let _ = fs::create_dir_all(&dir);
    let exe = std::env::current_exe().expect("this program has a path");
    let mut files: Vec<(&str, PathBuf, &str)> = SPECS
        .iter()
        .filter(|s| GATED.contains(&s.name))
        .map(|spec| {
            let file = dir.join(format!("{}.json", spec.name));
            let text = serde_json::to_string(&generate(spec)).expect("a program serializes");
            fs::write(&file, text).expect("target/bench is writable");
            (spec.name, file, "interned")
        })
        .collect();
    let file = dir.join("source.prvb");
    fs::write(&file, source(root, 1 << 20)).expect("target/bench is writable");
    files.push(("source", file, "parse"));
    let (package, _, _) = package(root, &dir, 20);
    files.push(("package", package.clone(), "resolve"));
    files.push(("types", package.clone(), "types"));
    files.push(("elab", package, "elab"));
    let Some(here): Option<Vec<u64>> = files
        .iter()
        .map(|(_, f, which)| instructions(&exe, &dir, f, which))
        .collect()
    else {
        eprintln!("error: instructions could not be counted; is valgrind installed?");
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
    let there: Vec<Option<u64>> = files
        .iter()
        .map(|(_, f, which)| {
            built
                .then(|| instructions(&base_exe, &dir, f, which))
                .flatten()
        })
        .collect();
    sh(root, "git", &["worktree", "remove", "--force", &tree_str]);
    if there.iter().all(Option::is_none) {
        // a base from before the bench existed, or one that reads another
        // serialized form: there is nothing to compare with
        println!("bench-gate: {base} cannot be measured on these programs; nothing compared");
        return true;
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
