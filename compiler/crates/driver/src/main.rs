mod build;
mod build_options;
mod cache;
mod core_io;
#[cfg(unix)]
mod daemon;
mod dependency_trust;
mod exit;
mod feature_report;
mod fmt;
#[cfg(jit)]
mod jit;
mod kv;
mod manifest;
mod native;
mod package_graph;
mod pipeline;
mod proof_timings;
mod restart;
mod rust_bridge;
mod rust_commands;
mod session;
mod sysroot;
mod testing;
mod timings;
mod toolchain;

// The `proverb` command. So far it reads source and says what is wrong with
// its syntax, its names and its types; each later stage of the compiler
// adds a command that prints what that stage makes.

use exit::{ExitCode, Outcome};
use proverb_syntax::{Source, parse_direct_captures, render_json, render_text};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

const USAGE: &str = "\
usage: proverb <command>

  fmt [--check | --diff] [<path>..]  format Proverb sources; use --help
  parse [--tree] [--json] <file>..   check the syntax of source files
                                     --tree prints each file's syntax tree
                                     --json prints each error as one line of JSON
  resolve [--names] [<path>..]       resolve a manifest package or explicit source files
                                     --names prints what each name refers to
  typecheck [--types] [<path>..]       check the names and types of packages, read as for `resolve`
                                     --types prints the type of each local
  elab [--core] [<path>..]             translate packages to the core and check it there
                                     --core prints the core program as JSON
  test                              run package or --std tests; use --help
  features                          explain enabled package features; use --help
  add / remove                      edit package dependencies; use --help\n\
  update                            refresh Git selections in Proverb.lock
  cargo tree / update               Cargo's own commands, for the Rust crates of a package
  bridge show <path>                the Proverb signatures of a Rust crate, module or item, such
                                     as regex::Regex, and why something has none
  bridge status / generate          how much of each Rust crate crosses; make the bridge by itself
  std build                         check and store the standard library for this compiler ahead of use
  build / check / run               compile, check through core, or build and execute; use --help
                                     aliases: b / c / r
  explain <code>                     what an error code means and how to fix it
  daemon status|stop                 every command that compiles does so in a process that
                                     stays: say how this workspace's does, or end it

  resolve, typecheck and elab read the standard library they were built with;
  --std <dir> reads the one in <dir> instead, and with no <path> checks it alone
  erase [--threads N] [--json] <file>  check core JSON and print erased runtime IR
  emit-c [--threads N] [--json] <file> check core JSON and print C11 code
  emit-header [--json] <file>          print the public C interface
                                     --json renders errors as JSON
";

/// Checking allocates and frees small terms all the time, and the system
/// allocator took about a quarter of it. This serves the compiler alone:
/// the programs it builds or runs name their own allocator.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// The pages of `diagnostics/`, by code.
const PAGES: &[(&str, &str)] = &include!(concat!(env!("OUT_DIR"), "/pages.rs"));

fn main() -> std::process::ExitCode {
    let started_ns = timings::monotonic_ns();
    let args: Vec<String> = std::env::args().skip(1).collect();
    #[cfg(jit)]
    if args == ["--image-worker"] {
        // SAFETY: Jitter execs this private entry with its control socket
        // on stdin, before any runtime, database or compiler threads exist.
        let ended = unsafe { jitter::isolate::worker_main() };
        if let Err(e) = &ended {
            eprintln!("Jitter image failed: {e:#}");
        }
        return Outcome::from(match ended {
            Ok(()) => ExitCode::SUCCESS,
            Err(_) => ExitCode::FAILURE,
        })
        .finish();
    }
    let outcome = run(args, started_ns);
    kv::shutdown();
    outcome.finish()
}

#[cfg(unix)]
fn run(args: Vec<String>, started_ns: Option<u64>) -> Outcome {
    let session = session::Session::forever();
    match args.first().map(String::as_str) {
        Some(daemon::DETACH) if args.len() == 2 => daemon::detach(&args[1]).into(),
        Some(daemon::STAY) if args.len() == 2 => daemon::serve(&args[1]).into(),
        Some("daemon") => daemon::command(&args[1..]).into(),
        Some(command) if compiles(command) => daemon::request(args, started_ns),
        Some("add" | "remove" | "rm" | "update" | "cargo" | "bridge" | "features" | "fmt") => {
            daemon::prepare(&args);
            dispatch(&args, started_ns, session)
        }
        _ => dispatch(&args, started_ns, session),
    }
}

#[cfg(unix)]
use daemon::abandoned;

#[cfg(not(unix))]
fn abandoned() -> bool {
    false
}

/// A host without Unix sockets has no daemon.
#[cfg(not(unix))]
fn run(args: Vec<String>, started_ns: Option<u64>) -> Outcome {
    dispatch(&args, started_ns, session::Session::forever())
}

#[cfg(unix)]
fn compiles(command: &str) -> bool {
    let builds = matches!(
        command,
        "check" | "c" | "build" | "b" | "run" | "r" | "test"
    );
    let stages = matches!(command, "resolve" | "typecheck" | "elab" | "std");
    builds || stages || matches!(command, "erase" | "emit-c" | "emit-header")
}

/// Do what a command says, in the daemon if it compiles.
fn dispatch(args: &[String], started_ns: Option<u64>, session: &mut session::Session) -> Outcome {
    let mut build = |mode| build::command(mode, &args[1..], session);
    let code = match args.first().map(String::as_str) {
        Some("check" | "c") => return build(build_options::Mode::Check),
        Some("build" | "b") => return build(build_options::Mode::Build),
        Some("run" | "r") => return build(build_options::Mode::Run),
        Some("add") => manifest::edit::command(true, &args[1..]),
        Some("remove" | "rm") => manifest::edit::command(false, &args[1..]),
        Some("update") => update_lock(&args[1..]),
        Some("cargo") => rust_commands::cargo(&args[1..]),
        Some("bridge") => rust_commands::bridge(&args[1..]),
        Some("features") => feature_report::command(&args[1..]),
        Some("test") => testing::command(&args[1..], started_ns, session),
        Some("std") => sysroot::command(&args[1..]),
        Some("fmt") => fmt::run(&args[1..]),
        Some("parse") => parse_files(&args[1..]),
        Some("resolve") => source_command(SourceStage::Resolve, &args[1..]),
        Some("typecheck") => source_command(SourceStage::Typecheck, &args[1..]),
        Some("--help" | "-h") => {
            print!("{USAGE}\n{}", build_options::HELP);
            ExitCode::SUCCESS
        }
        Some("--version") => {
            println!("proverb {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        Some("elab") => source_command(SourceStage::Elaborate, &args[1..]),
        Some("explain") => explain(args.get(1)),
        Some("erase") => core_output(&args[1..], "erase"),
        Some("emit-c") => core_output(&args[1..], "emit-c"),
        Some("emit-header") => core_output(&args[1..], "emit-header"),
        _ => {
            eprint!("{USAGE}");
            ExitCode::from(2)
        }
    };
    code.into()
}

/// Developer commands over serialized core. The input remains on disk for
/// reporting a compiler bug; fixture verdicts are never trusted.
fn core_output(args: &[String], stage: &str) -> ExitCode {
    let mut threads = 0;
    let mut json = false;
    let mut file = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--threads" => {
                let Some(n) = args.next().and_then(|s| s.parse().ok()) else {
                    eprint!("{USAGE}");
                    return ExitCode::from(2);
                };
                threads = n;
            }
            "--json" => json = true,
            s if !s.starts_with('-') && file.is_none() => file = Some(arg),
            _ => {
                eprint!("{USAGE}");
                return ExitCode::from(2);
            }
        }
    }
    let Some(file) = file else {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    };
    let result = (|| -> Result<String, (&str, String)> {
        let text = std::fs::read_to_string(file)
            .map_err(|e| ("P0900", format!("cannot read core: {e}")))?;
        let ir = core_io::erase(&text, threads)?;
        if stage == "emit-header" {
            proverb_backend_c::header(&ir).map_err(|e| ("P0901", e))
        } else if stage == "emit-c" {
            let mut options = proverb_backend_c::Options::model_memory();
            options.threads = threads;
            proverb_backend_c::emit(&ir, &options).map_err(|e| ("P0901", e))
        } else {
            serde_json::to_string_pretty(&ir).map_err(|e| ("P0901", e.to_string()))
        }
    })();
    match result {
        Ok(out) => {
            println!("{out}");
            ExitCode::SUCCESS
        }
        Err((code, message)) => {
            let help = if code == "P0900" {
                "If this core was produced from source, this is a compiler bug; include the input file in a report."
            } else {
                "Check the supported core fragment and trusted runtime bindings; use `proverb explain P0901`."
            };
            if json {
                println!(
                    "{}",
                    serde_json::json!({ "code": code, "file": file, "message": message, "help": help })
                );
            } else {
                eprintln!("error[{code}]: {message}\n  --> {file}\nhelp: {help}");
            }
            ExitCode::FAILURE
        }
    }
}

fn parse_files(args: &[String]) -> ExitCode {
    let tree = args.iter().any(|a| a == "--tree");
    let json = args.iter().any(|a| a == "--json");
    if let Some(arg) = args
        .iter()
        .find(|arg| arg.starts_with("--") && !matches!(arg.as_str(), "--tree" | "--json"))
    {
        eprintln!("error: unknown option {arg:?}");
        return ExitCode::from(2);
    }
    let files: Vec<&String> = args.iter().filter(|a| !a.starts_with("--")).collect();
    if files.is_empty() {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    }
    // Files are independent: each is read and parsed on whichever thread
    // takes it, and what was found is printed in the order they were named.
    let next = AtomicUsize::new(0);
    let done: Vec<Mutex<Option<(String, usize)>>> =
        files.iter().map(|_| Mutex::new(None)).collect();
    let work = || {
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            let Some(file) = files.get(i) else { break };
            *done[i].lock().unwrap() = Some(parse_file(file, tree, json));
        }
    };
    let threads = proverb_work::workers(0).min(files.len());
    std::thread::scope(|scope| {
        for _ in 1..threads {
            scope.spawn(work);
        }
        work();
    });
    let mut errors = 0;
    for slot in done {
        let (out, n) = slot.into_inner().unwrap().unwrap_or_default();
        // the tree goes to standard output, as do errors as JSON
        if tree || json {
            print!("{out}");
        } else {
            eprint!("{out}");
        }
        errors += n;
    }
    if errors > 0 {
        if !json {
            eprintln!("{errors} error{}", if errors == 1 { "" } else { "s" });
        }
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

/// What is to be printed for one file, and how many errors it has.
fn parse_file(file: &str, tree: bool, json: bool) -> (String, usize) {
    let text = match std::fs::read_to_string(file) {
        Ok(t) => t,
        Err(e) => return (format!("error: cannot read {file}: {e}\n"), 1),
    };
    let parsed = parse_direct_captures(&text);
    let mut out = String::new();
    if tree {
        out.push_str(&parsed.tree.dump(&text));
    }
    let source = Source::new(file, &text);
    for d in &parsed.diags {
        if json {
            out.push_str(&render_json(&source, d));
            out.push('\n');
        } else if !tree {
            out.push_str(&render_text(&source, d));
            out.push('\n');
        }
    }
    (out, parsed.diags.len())
}

/// The exit status of a source command, after its diagnostics: errors fail
/// it; warnings only when the build denies them (RFC 0050 W1).
fn outcome(errors: usize, warnings: usize, options: &build_options::Options) -> ExitCode {
    if warnings > 0 && !options.json {
        eprintln!("{}", warning_count(warnings));
    }
    if errors == 0 && options.deny_warnings && warnings > 0 {
        eprintln!("{}", denied_warnings(warnings));
        return ExitCode::FAILURE;
    }
    self::errors(errors)
}

/// How many warnings a command reported.
pub(crate) fn warning_count(n: usize) -> String {
    format!("{n} warning{}", if n == 1 { "" } else { "s" })
}

/// Why a build that denies warnings failed.
pub(crate) fn denied_warnings(n: usize) -> String {
    let (what, them) = if n == 1 {
        ("a warning", "it")
    } else {
        ("warnings", "them")
    };
    format!("error: the source has {what}, and --deny-warnings makes {them} fail the build")
}

fn errors(n: usize) -> ExitCode {
    match n {
        0 => ExitCode::SUCCESS,
        n => {
            eprintln!("{n} error{}", if n == 1 { "" } else { "s" });
            ExitCode::FAILURE
        }
    }
}

fn update_lock(args: &[String]) -> ExitCode {
    const HELP: &str = "usage: proverb update [--manifest-path PATH] [--offline] [--json]";
    if args
        .iter()
        .any(|arg| matches!(arg.as_str(), "--help" | "-h"))
    {
        println!("{HELP}");
        return ExitCode::SUCCESS;
    }
    let parse = || {
        let mut index = 0;
        while let Some(arg) = args.get(index) {
            match arg.as_str() {
                "--offline" | "--json" => {}
                "--manifest-path" if args.get(index + 1).is_some() => index += 1,
                option if option.starts_with("--manifest-path=") => {}
                option => return Err(format!("unsupported update argument {option:?}")),
            }
            index += 1;
        }
        build_options::Options::parse(build_options::Mode::Check, args)
    };
    let mut options = match parse() {
        Ok(options) => options,
        Err(error) => {
            eprintln!("error: {error}\n{HELP}");
            return ExitCode::from(2);
        }
    };
    options.refresh_sources = true;
    match manifest::Resolution::load(&options) {
        Ok(Some(_)) => ExitCode::SUCCESS,
        Ok(None) => {
            eprintln!("error: update needs Proverb.toml");
            ExitCode::FAILURE
        }
        Err(error) => {
            pipeline::render_failure(&error, &options);
            ExitCode::FAILURE
        }
    }
}

#[derive(Clone, Copy)]
enum SourceStage {
    Resolve,
    Typecheck,
    Elaborate,
}

fn source_command(stage: SourceStage, args: &[String]) -> ExitCode {
    if args.iter().any(|arg| arg == "--help" || arg == "-h") {
        print!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    let flag = match stage {
        SourceStage::Resolve => "--names",
        SourceStage::Typecheck => "--types",
        SourceStage::Elaborate => "--core",
    };
    let detail = args.iter().any(|arg| arg == flag);
    let selection: Vec<_> = args.iter().filter(|arg| *arg != flag).cloned().collect();
    let options = match build_options::Options::parse(build_options::Mode::Check, &selection) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("error: {error}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    let result = (|| -> pipeline::Result<Option<ExitCode>> {
        let Some(resolution) = manifest::Resolution::load(&options)? else {
            return Ok(None);
        };
        let roots = resolution.select_packages(&options)?;
        let graph = package_graph::PackageGraph::load(&roots, &resolution)?;
        let mut status = ExitCode::SUCCESS;
        for (root, options) in roots.iter().enumerate() {
            let input = pipeline::PackageInput {
                resolution: &resolution,
                graph: &graph,
                root,
            };
            if matches!(stage, SourceStage::Elaborate) {
                core_io::elaborate(options, Some(input), detail)?;
                continue;
            }
            let resolved = pipeline::resolve_manifest(options, input)?;
            if examine(&resolved, stage, detail, options) != ExitCode::SUCCESS {
                status = ExitCode::FAILURE;
            }
        }
        Ok(Some(status))
    })();
    match result {
        Ok(Some(status)) => status,
        Ok(None) if matches!(stage, SourceStage::Elaborate) => {
            match core_io::elaborate(&options, None, detail) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    pipeline::render_failure(&e, &options);
                    ExitCode::FAILURE
                }
            }
        }
        Ok(None) => match pipeline::standard_only(&options) {
            Ok((resolved, _)) => examine(&resolved, stage, detail, &options),
            Err(error) => {
                pipeline::render_failure(&error, &options);
                ExitCode::FAILURE
            }
        },
        Err(error) => {
            pipeline::render_failure(&error, &options);
            ExitCode::FAILURE
        }
    }
}

fn report_exposed_impls(resolved: &proverb_resolve::Resolved, json: bool) -> usize {
    let errors = proverb_types::items::exposed_class_impls(resolved);
    let diagnostics = errors.iter().map(|(file, d)| (file.0 as usize, d));
    pipeline::report(&resolved.world.files, diagnostics, json);
    errors.len()
}

fn examine(
    resolved: &proverb_resolve::Resolved,
    stage: SourceStage,
    detail: bool,
    options: &build_options::Options,
) -> ExitCode {
    if matches!(stage, SourceStage::Resolve) && detail {
        print!("{}", resolved.dump());
    }
    let files = resolved.files.iter().map(|f| &f.diags[..]);
    let mut warnings = report_files(resolved, files, options.json);
    if matches!(stage, SourceStage::Resolve) {
        return outcome(resolved.errors(), warnings, options);
    }
    if resolved.errors() > 0 {
        let extra = report_exposed_impls(resolved, options.json);
        return outcome(resolved.errors() + extra, warnings, options);
    }
    if matches!(stage, SourceStage::Typecheck) {
        let checked =
            proverb_types::check_for_target(resolved, options.threads, detail, options.target);
        if detail {
            print!("{}", checked.dump(resolved));
        }
        let files = checked.files.iter().map(|f| &f.diags[..]);
        warnings += report_files(resolved, files, options.json);
        return outcome(checked.errors(), warnings, options);
    }
    unreachable!("elaboration uses the source pipeline")
}

fn explain(code: Option<&String>) -> ExitCode {
    let Some(code) = code else {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    };
    match PAGES.iter().find(|(c, _)| c.eq_ignore_ascii_case(code)) {
        Some((_, page)) => {
            print!("{page}");
            ExitCode::SUCCESS
        }
        None => {
            eprintln!("error: there is no error code `{code}`; codes are written like P0010");
            ExitCode::FAILURE
        }
    }
}

/// Print what a stage found in each file, and count the warnings.
fn report_files<'d>(
    resolved: &proverb_resolve::Resolved,
    files: impl Iterator<Item = &'d [proverb_syntax::Diagnostic]>,
    json: bool,
) -> usize {
    let diagnostics = files
        .enumerate()
        .flat_map(|(file, ds)| ds.iter().map(move |d| (file, d)));
    pipeline::report(&resolved.world.files, diagnostics, json)
}
