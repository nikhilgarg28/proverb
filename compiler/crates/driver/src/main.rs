mod build;
mod build_options;
mod pipeline;
mod timings;

// The `proverb` command. So far it reads source and says what is wrong with
// its syntax, its names and its types; each later stage of the compiler
// adds a command that prints what that stage makes.

use proverb_syntax::{Source, parse, render_json, render_text};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

const USAGE: &str = "\
usage: proverb <command>

  parse [--tree] [--json] <file>..   check the syntax of source files
                                     --tree prints each file's syntax tree
                                     --json prints each error as one line of JSON
  resolve [--names] <path>..         say what is wrong with the names of packages:
                                     a directory is a package, a file a package of one file
                                     --names prints what each name refers to
  expand <path>..                    print each file whose macro uses were expanded, as expanded
  typecheck [--types] <path>..       check the names and types of packages, read as for `resolve`
                                     --types prints the type of each local
  elab [--core] <path>..             translate packages to the core and check it there
                                     --core prints the core program as JSON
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
    match args.first().map(String::as_str) {
        Some("parse") => parse_files(&args[1..]),
        Some("resolve") => resolve(&args[1..]),
        Some("expand") => expand(&args[1..]),
        Some("check" | "c") => build::command(build_options::Mode::Check, &args[1..]),
        Some("build" | "b") => build::command(build_options::Mode::Build, &args[1..]),
        Some("run" | "r") => build::command(build_options::Mode::Run, &args[1..]),
        Some("typecheck") => check(&args[1..]),
        Some("--help" | "-h") => {
            print!("{USAGE}\n{}", build_options::HELP);
            ExitCode::SUCCESS
        }
        Some("--version") => {
            println!("proverb {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        Some("elab") => elab(&args[1..]),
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
fn parse_file(file: &str, tree: bool, json: bool) -> (String, usize) {
    let text = match std::fs::read_to_string(file) {
        Ok(t) => t,
        Err(e) => return (format!("error: cannot read {file}: {e}\n"), 1),
    };
    let parsed = parse(&text);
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
fn packages(args: &[String]) -> Result<Vec<proverb_resolve::PackageSource>, ExitCode> {
    let read = |path: &str| {
        proverb_resolve::PackageSource::read(std::path::Path::new(path)).map_err(|e| {
            eprintln!("error: cannot read {path}: {e}");
            ExitCode::FAILURE
        })
    };
    let mut sources = Vec::new();
    let mut std = None;
    let raw_args = args;
    let mut args = args.iter();
    while let Some(a) = args.next() {
        if a == "--std" {
            let Some(dir) = args.next() else {
                eprint!("{USAGE}");
                return Err(ExitCode::from(2));
            };
            let mut source = read(dir)?;
            source.name = "std".to_string();
            source.standard = true;
            std = Some(source);
        } else if matches!(a.as_str(), "--pointer-width" | "--endian") {
            args.next(); // validated by source_target for typecheck/elab
        } else if !a.starts_with("--") {
            sources.push(read(a)?);
        }
    }
    if sources.is_empty() && std.is_none() {
        eprint!("{USAGE}");
        return Err(ExitCode::from(2));
    }
    sources.extend(std);
    let target = source_target(raw_args).map_err(|e| {
        eprintln!("error: {e}");
        ExitCode::from(2)
    })?;
    Ok(proverb_resolve::with_std_for_target(sources, target))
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

fn resolve(args: &[String]) -> ExitCode {
    let names = args.iter().any(|a| a == "--names");
    let sources = match packages(args) {
        Ok(s) => s,
        Err(code) => return code,
    };
    let resolved = proverb_comptime::resolve(sources);
    if names {
        print!("{}", resolved.dump());
    }
    eprint!("{}", resolved.render());
    errors(resolved.errors())
}

/// Each file whose text the uses of macros changed, as it reads once they
/// are expanded (RFC 0006). Variables of templates are printed with the
/// names the compiler gave them.
fn expand(args: &[String]) -> ExitCode {
    let sources = match packages(args) {
        Ok(s) => s,
        Err(code) => return code,
    };
    let resolved = proverb_comptime::resolve(sources);
    for f in &resolved.world.files {
        if f.shown.is_some() {
            println!("// {}\n{}", f.path, f.text);
        }
    }
    eprint!("{}", resolved.render());
    errors(resolved.errors())
}

fn check(args: &[String]) -> ExitCode {
    let target = match source_target(args) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let types = args.iter().any(|a| a == "--types");
    let sources = match packages(args) {
        Ok(s) => s,
        Err(code) => return code,
    };
    let resolved = proverb_comptime::resolve(sources);
    let checked = if types {
        proverb_types::check_for_target(&resolved, 0, true, target)
    } else {
        proverb_types::check_for_target(&resolved, 0, false, target)
    };
    if types {
        print!("{}", checked.dump(&resolved));
    }
    eprint!("{}", resolved.render());
    eprint!("{}", checked.render(&resolved));
    errors(resolved.errors() + checked.errors())
}

fn elab(args: &[String]) -> ExitCode {
    let target = match source_target(args) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    let core = args.iter().any(|a| a == "--core");
    let sources = match packages(args) {
        Ok(s) => s,
        Err(code) => return code,
    };
    let resolved = proverb_comptime::resolve(sources);
    let checked = proverb_types::check_for_target(&resolved, 0, true, target);
    eprint!("{}", resolved.render());
    eprint!("{}", checked.render(&resolved));
    let errors = resolved.errors() + checked.errors();
    if errors > 0 {
        return self::errors(errors);
    }
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 0);
    if core {
        match serde_json::to_string_pretty(&elaborated.program) {
            Ok(json) => println!("{json}"),
            Err(e) => eprintln!("error: {e}"),
        }
    }
    eprint!("{}", elaborated.render(&resolved));
    let mut n = elaborated.diags.len();
    if n == 0
        && let Some((file, d)) = proverb_elab::check_core(&resolved, &elaborated)
    {
        let f = resolved.world.file(file);
        eprintln!("{}", proverb_syntax::render_text(&f.source(), &d));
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

fn source_target(args: &[String]) -> Result<proverb_target::Target, String> {
    let mut target = proverb_target::Target::host();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--pointer-width" => {
                target.pointer_width = args
                    .next()
                    .and_then(|s| s.parse().ok())
                    .and_then(proverb_target::PointerWidth::from_bits)
                    .ok_or("--pointer-width needs 32 or 64")?
            }
            "--endian" => {
                target.endian = match args.next().map(String::as_str) {
                    Some("little") => proverb_target::Endian::Little,
                    Some("big") => proverb_target::Endian::Big,
                    _ => return Err("--endian needs little or big".into()),
                }
            }
            _ => (),
        }
    }
    Ok(target)
}
