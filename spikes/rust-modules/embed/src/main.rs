//! `proverb-rustc <rustc> <arguments of rustc>`, as cargo runs its
//! `rustc-wrapper`.
//!
//! A crate without `.prvb` files goes straight to rustc. Otherwise:
//!
//! 1. `to-rust outline` gives each Proverb module's types and signatures.
//! 2. rustc, in this process, reads the crate with the outlines in place of
//!    the missing modules. It stops before it checks any body, and answers what
//!    the modules ask about Rust.
//! 3. `to-rust module` checks each module and writes its Rust beside it.
//! 4. The real rustc, or clippy, compiles the crate.
#![feature(rustc_private)]
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_infer;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;
extern crate rustc_trait_selection;

mod facade;

use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::{Compiler, Config};
use rustc_middle::ty::TyCtxt;
use std::collections::HashMap;
use std::io;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::time::Instant;

struct Module {
    source: PathBuf,
    path: Vec<String>,
    text: String,
}

/// Gives rustc the outline of a module whose Rust file need not exist.
struct Outlines(HashMap<PathBuf, String>);

impl rustc_span::source_map::FileLoader for Outlines {
    fn file_exists(&self, path: &Path) -> bool {
        self.0.contains_key(&absolute(path)) || path.exists()
    }
    fn read_file(&self, path: &Path) -> io::Result<String> {
        match self.0.get(&absolute(path)) {
            Some(text) => Ok(text.clone()),
            None => std::fs::read_to_string(path),
        }
    }
    fn read_binary_file(&self, path: &Path) -> io::Result<Arc<[u8]>> {
        std::fs::read(path).map(Into::into)
    }
    fn current_directory(&self) -> io::Result<PathBuf> {
        std::env::current_dir()
    }
}

struct Ask<'a> {
    outlines: Option<HashMap<PathBuf, String>>,
    modules: &'a [Module],
    facade: Option<Result<(String, Vec<String>), String>>,
}

impl Callbacks for Ask<'_> {
    fn config(&mut self, config: &mut Config) {
        config.file_loader = Some(Box::new(Outlines(self.outlines.take().unwrap())));
    }

    fn after_expansion<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let paths: Vec<_> = self.modules.iter().map(|m| m.path.clone()).collect();
        let text: String = self.modules.iter().map(|m| m.text.clone() + "\n").collect();
        self.facade = Some(facade::Facade::new(tcx, &text, &paths).run());
        Compilation::Stop
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Err(e) = proverb(&args) {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
    let e = Command::new(&args[0]).args(&args[1..]).exec();
    eprintln!("error: {}: {e}", args[0]);
    std::process::exit(1);
}

fn proverb(args: &[String]) -> Result<(), String> {
    let after = |flag: &str| args.iter().position(|a| a == flag).and_then(|i| args.get(i + 1));
    let root = args.iter().skip(1).find(|a| a.ends_with(".rs") && Path::new(a).exists());
    let (Some(name), Some(root)) = (after("--crate-name"), root) else { return Ok(()) };
    let src = absolute(Path::new(root)).parent().unwrap().to_path_buf();
    let mut files = Vec::new();
    find(&src, Path::new(root), &mut files);
    if files.is_empty() {
        return Ok(());
    }
    let start = Instant::now();
    let tool = std::env::var("TO_RUST").map_err(|_| "TO_RUST isn't set")?;
    let mut modules = Vec::new();
    let mut outlines = HashMap::new();
    for source in files {
        let text = std::fs::read_to_string(&source).map_err(|e| e.to_string())?;
        let rel = source.strip_prefix(&src).unwrap().with_extension("");
        let path = rel.iter().map(|p| p.to_string_lossy().into_owned()).collect();
        outlines.insert(source.with_extension("rs"), run(Command::new(&tool).arg("outline").arg(name).arg(&source))?);
        modules.push(Module { source, path, text });
    }
    let outlined = start.elapsed();

    // the real rustc's arguments, without what it writes
    let mut ask_args = vec!["proverb-rustc".to_string()];
    let mut rest = args[1..].iter().filter(|a| !a.ends_with("clippy-driver") && !a.ends_with("/rustc") && *a != "rustc");
    while let Some(a) = rest.next() {
        if ["-o", "--out-dir"].contains(&a.as_str()) {
            rest.next();
        } else if a == "-C" {
            let v = rest.next().unwrap();
            if !v.starts_with("incremental") {
                ask_args.extend([a.clone(), v.clone()]);
            }
        } else if !a.starts_with("--emit") && !a.starts_with("--json") && !a.starts_with("--error-format") {
            ask_args.push(a.clone());
        }
    }
    let mut ask = Ask { outlines: Some(outlines), modules: &modules, facade: None };
    let done = rustc_driver::catch_fatal_errors(|| rustc_driver::compiler_entrypoint(&ask_args, &mut ask));
    let (Ok(_), Some(facade)) = (done, ask.facade) else {
        return Err("rustc could not read the crate".into());
    };
    let asked = start.elapsed();

    // the crate's Proverb modules are one program, checked once
    let (facade, left_out) = facade.map_err(|e| format!("{name}: no Proverb form for {e}"))?;
    for e in &left_out {
        eprintln!("note: {name}: left out {e}");
    }
    if std::env::var_os("PROVERB_SHOW").is_some() {
        eprintln!("{facade}");
    }
    let sources: String = modules
        .iter()
        .map(|m| format!("// file: {name}/{}/mod.prvb\n{}\n", m.path.join("/"), m.text))
        .collect();
    let temp = std::env::temp_dir().join(format!("proverb-rustc-{}", std::process::id()));
    std::fs::create_dir_all(&temp).map_err(|e| e.to_string())?;
    let program = temp.join("program.prvb");
    std::fs::write(&program, format!("{sources}{facade}")).map_err(|e| e.to_string())?;
    let names: Vec<_> = modules.iter().map(|m| format!("{name}::{}", m.path.join("::"))).collect();
    let all = run(Command::new(&tool).arg("modules").arg(names.join(",")).arg(&program))?;
    let mut written = Vec::new();
    for (m, part) in modules.iter().zip(all.split("//@ ").skip(1)) {
        let (_, rust) = part.split_once('\n').unwrap_or_default();
        let file = m.source.file_name().unwrap().to_string_lossy();
        // `include_bytes!` tells cargo that the crate is read from this file too
        written.push((m, format!(
            "// @generated from {file} by Proverb. Do not edit.\n{rust}\nconst _: &[u8] = include_bytes!(\"{file}\");\n"
        )));
    }
    for (m, text) in written {
        let temp = temp.join("module.rs");
        std::fs::write(&temp, text).map_err(|e| e.to_string())?;
        run(Command::new("rustfmt").args(["--edition", "2024"]).arg(&temp))?;
        // cargo builds again when a source is newer than its last build
        let time = std::fs::metadata(&m.source).and_then(|d| d.modified()).map_err(|e| e.to_string())?;
        std::fs::File::options().append(true).open(&temp).and_then(|f| f.set_modified(time)).map_err(|e| e.to_string())?;
        // cargo may compile a library and its tests at the same time
        let to = m.source.with_extension("rs");
        let near = to.with_extension(format!("rs.{}", std::process::id()));
        std::fs::copy(&temp, &near).map_err(|e| e.to_string())?;
        std::fs::File::options().append(true).open(&near).and_then(|f| f.set_modified(time)).map_err(|e| e.to_string())?;
        std::fs::rename(&near, &to).map_err(|e| e.to_string())?;
    }
    let _ = std::fs::remove_dir_all(&temp);
    if std::env::var_os("PROVERB_TIMES").is_some() {
        eprintln!(
            "proverb: {name}: outline {outlined:.1?}, ask rustc {:.1?}, check {:.1?}",
            asked - outlined,
            start.elapsed() - asked
        );
    }
    Ok(())
}

/// The Proverb modules of a crate: those that a `mod` line of the module above
/// names. Another `.prvb` file, such as the input of a test, is not one.
fn find(dir: &Path, above: &Path, out: &mut Vec<PathBuf>) {
    let text = std::fs::read_to_string(above).unwrap_or_default();
    let declared = |p: &Path| {
        let line = format!("mod {};", p.file_stem().unwrap_or_default().to_string_lossy());
        text.lines().any(|l| l.trim_start().trim_start_matches("pub(crate) ").trim_start_matches("pub ") == line)
    };
    let mut entries: Vec<_> = std::fs::read_dir(dir).into_iter().flatten().flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if !declared(&p) {
            continue;
        }
        if p.is_dir() {
            let inside = p.join("mod.rs");
            find(&p, &if inside.exists() { inside } else { p.with_extension("rs") }, out);
        } else if p.extension().is_some_and(|e| e == "prvb") {
            out.push(p);
        }
    }
}

fn absolute(path: &Path) -> PathBuf {
    std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf())
}

fn run(command: &mut Command) -> Result<String, String> {
    let done = command.output().map_err(|e| format!("{command:?}: {e}"))?;
    if !done.status.success() {
        return Err(String::from_utf8_lossy(&done.stderr).trim_start_matches("error: ").into());
    }
    Ok(String::from_utf8_lossy(&done.stdout).into())
}
