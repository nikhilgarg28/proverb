mod build;
mod build_options;
mod cache;
mod dependency_trust;
mod feature_report;
#[cfg(feature = "jitter")]
mod jit;
#[cfg(feature = "kv")]
mod kv;
mod manifest;
mod package_graph;
mod pipeline;
mod sysroot;
mod testing;
mod timings;
mod toolchain;

// The `proverb` command. So far it reads source and says what is wrong with
// its syntax, its names and its types; each later stage of the compiler
// adds a command that prints what that stage makes.

use proverb_syntax::{Source, parse, parse_module, render_json, render_text};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

const USAGE: &str = "\
usage: proverb <command>

  parse [--tree] [--json] <file>..   check the syntax of source files
                                     --tree prints each file's syntax tree
                                     --json prints each error as one line of JSON
  resolve [--names] [<path>..]       resolve a manifest package or explicit source files
                                     --names prints what each name refers to
  typecheck [--types] [<path>..]       check the names and types of packages, read as for `resolve`
                                     --types prints the type of each local
  elab [--core] [<path>..]             translate packages to the core and check it there
                                     --core prints the core program as JSON
  test                              run manifest unit tests; use --help
  features                          explain enabled package features; use --help
  add / remove                      edit package dependencies; use --help\n\
  update                            refresh Git selections in Proverb.lock
  std build                         check and store the standard library for this compiler ahead of use
  build / check / run               compile, check through core, or build and execute; use --help
                                     aliases: b / c / r
  explain <code>                     what an error code means and how to fix it

  resolve, typecheck and elab read the standard library they were built with;
  --std <dir> reads the one in <dir> instead, and with no <path> checks it alone
  erase [--threads N] [--json] <file>  check core JSON and print erased runtime IR
  emit-c [--threads N] [--json] <file> check core JSON and print C11 code
  emit-header [--json] <file>          print the public C interface
                                     --json renders errors as JSON
";

/// The pages of `diagnostics/`, by code.
const PAGES: &[(&str, &str)] = &include!(concat!(env!("OUT_DIR"), "/pages.rs"));

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    #[cfg(feature = "jitter")]
    if args == ["--image-worker"] {
        // SAFETY: Jitter execs this private entry with its control socket
        // on stdin, before any runtime, database or compiler threads exist.
        return match unsafe { jitter::isolate::worker_main() } {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("Jitter image failed: {e:#}");
                ExitCode::FAILURE
            }
        };
    }
    match args.first().map(String::as_str) {
        Some("add") => manifest::edit::command(true, &args[1..]),
        Some("remove" | "rm") => manifest::edit::command(false, &args[1..]),
        Some("update") => update_lock(&args[1..]),
        Some("features") => feature_report::command(&args[1..]),
        Some("test") => testing::command(&args[1..]),
        Some("std") => sysroot::command(&args[1..]),
        Some("parse") => parse_files(&args[1..]),
        Some("resolve") => source_command(SourceStage::Resolve, &args[1..]),
        Some("check" | "c") => build::command(build_options::Mode::Check, &args[1..]),
        Some("build" | "b") => build::command(build_options::Mode::Build, &args[1..]),
        Some("run" | "r") => build::command(build_options::Mode::Run, &args[1..]),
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
    }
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
        let value: serde_json::Value = serde_json::from_str(&text)
            .map_err(|e| ("P0900", format!("invalid core JSON: {e}")))?;
        let program: proverb_core::Program =
            serde_json::from_value(value.get("program").unwrap_or(&value).clone())
                .map_err(|e| ("P0900", format!("invalid core JSON: {e}")))?;
        let checked = proverb_erase::Checked::new(&program).map_err(|e| {
            let code = if e.kind == proverb_erase::ErrorKind::Rejected {
                "P0900"
            } else {
                "P0901"
            };
            (code, e.to_string())
        })?;
        let ir = proverb_erase::erase(&checked, threads).map_err(|e| ("P0901", e.to_string()))?;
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
    let loose = args.iter().any(|a| a == "--loose");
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
            *done[i].lock().unwrap() = Some(parse_file(file, tree, json, loose));
        }
    };
    let threads = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .min(files.len());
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
fn parse_file(file: &str, tree: bool, json: bool, loose: bool) -> (String, usize) {
    let text = match std::fs::read_to_string(file) {
        Ok(t) => t,
        Err(e) => return (format!("error: cannot read {file}: {e}\n"), 1),
    };
    let parsed = if loose {
        parse(&text)
    } else {
        parse_module(&text)
    };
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

/// The packages named on the command line, with the standard library, or
/// why there are none.
fn packages(
    options: &build_options::Options,
) -> pipeline::Result<Vec<proverb_resolve::PackageSource>> {
    let mut sources = Vec::new();
    for path in &options.paths {
        if !options.default_source_path || options.standard.is_none() {
            sources.push(
                proverb_resolve::PackageSource::read(path)
                    .map_err(|e| pipeline::Failure::io(path, e))?,
            );
        }
    }
    if let Some(path) = &options.standard {
        let mut source = proverb_resolve::PackageSource::read(path)
            .map_err(|e| pipeline::Failure::io(path, e))?;
        source.name = "std".into();
        source.standard = true;
        sources.push(source);
    }
    Ok(proverb_resolve::with_std_for_target(
        sources,
        options.target,
    ))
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
            let resolved = pipeline::resolve_manifest(options, input)?;
            if examine(&resolved, stage, detail, options) != ExitCode::SUCCESS {
                status = ExitCode::FAILURE;
            }
        }
        Ok(Some(status))
    })();
    match result {
        Ok(Some(status)) => status,
        Ok(None) => match packages(&options) {
            Ok(sources) => examine(&proverb_resolve::resolve(sources), stage, detail, &options),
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

fn examine(
    resolved: &proverb_resolve::Resolved,
    stage: SourceStage,
    detail: bool,
    options: &build_options::Options,
) -> ExitCode {
    if matches!(stage, SourceStage::Resolve) && detail {
        print!("{}", resolved.dump());
    }
    for (index, file) in resolved.files.iter().enumerate() {
        for diagnostic in &file.diags {
            pipeline::report_source(resolved, index, diagnostic, options.json);
        }
    }
    if matches!(stage, SourceStage::Resolve) || resolved.errors() > 0 {
        return outcome(resolved.errors(), resolved.warnings(), options);
    }
    if matches!(stage, SourceStage::Typecheck) {
        let checked =
            proverb_types::check_for_target(resolved, options.threads, detail, options.target);
        if detail {
            print!("{}", checked.dump(resolved));
        }
        report_types(resolved, &checked, options.json);
        let warnings = resolved.warnings() + checked.warnings();
        return outcome(checked.errors(), warnings, options);
    }
    let checked = proverb_types::check_for_target(resolved, options.threads, true, options.target);
    report_types(resolved, &checked, options.json);
    let warnings = resolved.warnings() + checked.warnings();
    if checked.errors() > 0 || options.deny_warnings && warnings > 0 {
        return outcome(checked.errors(), warnings, options);
    }
    let elaborated = proverb_elab::elaborate(resolved, &checked, options.threads);
    if detail {
        match serde_json::to_string_pretty(&elaborated.program) {
            Ok(json) => println!("{json}"),
            Err(e) => eprintln!("error: {e}"),
        }
    }
    for (file, diagnostic) in &elaborated.diags {
        pipeline::report_source(resolved, file.0 as usize, diagnostic, options.json);
    }
    let mut n = elaborated.diags.len();
    if n == 0
        && let Some((file, d)) = proverb_elab::check_core(resolved, &elaborated)
    {
        pipeline::report_source(resolved, file.0 as usize, &d, options.json);
        n += 1;
    }
    self::errors(n)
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

fn report_types(
    resolved: &proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
    json: bool,
) {
    for (index, file) in checked.files.iter().enumerate() {
        for diagnostic in &file.diags {
            pipeline::report_source(resolved, index, diagnostic, json);
        }
    }
}
