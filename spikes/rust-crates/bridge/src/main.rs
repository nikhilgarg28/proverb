//! `rust-bridge <package>` lets a Proverb package use Rust crates.
//!
//! `<package>/rust/Cargo.toml` names the crates, as any Cargo.toml does. The
//! program writes `use rust::regex::Regex;`. This program
//!
//! 1. runs cargo on `<package>/rust` with itself in the place of rustc, and
//!    asks rustc there what the Proverb files use;
//! 2. prints a Rust library with one C function for each function used, and a
//!    Proverb package `rust` that calls them;
//! 3. builds the Rust library.
#![feature(rustc_private)]
extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_infer;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;
extern crate rustc_trait_selection;

mod facts;
mod form;
mod print;

use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::Compiler;
use rustc_middle::ty::TyCtxt;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::{Command, exit};

struct Ask {
    text: String,
    package: PathBuf,
}

impl Callbacks for Ask {
    fn after_expansion<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let found = match facts::Reader::new(tcx, &self.text, on_tokio(&self.package)).run() {
            Ok(found) => found,
            Err(e) => {
                eprintln!("error: {e}");
                exit(1);
            }
        };
        if !found.wrong.is_empty() {
            for e in &found.wrong {
                eprintln!("error: {e}");
            }
            exit(1);
        }
        for e in &found.left_out {
            eprintln!("note: left out {e}");
        }
        if std::env::var_os("RUST_BRIDGE_SURVEY").is_some() {
            let of = |f: &Vec<facts::Function>| f.iter().filter(|f| !f.again).count();
            let crossed = of(&found.functions) + found.handles.iter().map(|h| of(&h.functions)).sum::<usize>() + found.mirrors.iter().map(|m| of(&m.1)).sum::<usize>();
            eprintln!("survey: {crossed} cross, {} don't, {} types", found.left_out.len(), found.handles.len() + found.mirrors.len());
            let all = found.functions.iter().map(|f| (String::new(), f)).chain(found.handles.iter().flat_map(|h| h.functions.iter().map(|f| (h.name.clone() + "::", f))));
            for (on, f) in all.filter(|(_, f)| f.waits && !f.again) {
                eprintln!("survey: async {on}{}", f.name);
            }
            for e in &found.left_out_async {
                eprintln!("survey: not async {e}");
            }
        }
        let (shim, files) = print::print(&found);
        let krate = tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE).to_string();
        write(&self.package.join("shim/src/lib.rs"), &shim.replace("crate::", &format!("{krate}::")));
        for (path, text) in files {
            write(&self.package.join(path), &text);
        }
        Compilation::Continue
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if let Ok(package) = std::env::var("RUST_BRIDGE_PACKAGE") {
        // cargo runs `rust-bridge rustc <arguments>`
        let text = std::env::var("RUST_BRIDGE_TEXT").unwrap();
        if !args.iter().any(|a| a.starts_with("rust_bridge")) {
            exit(Command::new(&args[1]).args(&args[2..]).status().unwrap().code().unwrap_or(1));
        }
        // a crate is read even if no Rust code names it
        let mut to: Vec<String> = vec!["rustc".into(), "-Zunstable-options".into()];
        for (i, a) in args.iter().enumerate().skip(2) {
            to.push(if args[i - 1] == "--extern" { format!("force:{a}") } else { a.clone() });
        }
        let mut ask = Ask { text: std::fs::read_to_string(text).unwrap(), package: package.into() };
        rustc_driver::compiler_entrypoint(&to, &mut ask);
        return;
    }
    let Some(package) = args.get(1) else {
        eprintln!("usage: rust-bridge <package>");
        exit(2);
    };
    let package = std::path::absolute(package).unwrap();
    let rust = package.join("rust");
    let mut text = String::new();
    sources(&package.join("src"), &mut text);
    let mut hash = DefaultHasher::new();
    text.hash(&mut hash);
    // printed again if this program changed
    std::fs::metadata(std::env::current_exe().unwrap()).and_then(|m| m.modified()).unwrap().hash(&mut hash);
    let _ = std::fs::create_dir_all(rust.join("target"));
    let program = rust.join("target/program.txt");
    write(&program, &text);
    let manifest = std::fs::read_to_string(rust.join("Cargo.toml")).unwrap_or_else(|e| {
        eprintln!("error: {}: {e}", rust.join("Cargo.toml").display());
        exit(1);
    });
    let name = manifest.lines().find_map(|l| l.strip_prefix("name = ")).unwrap().trim_matches('"').to_string();
    let start = std::time::Instant::now();
    run(Command::new("cargo")
        .args(["rustc", "--quiet", "--lib", "--manifest-path"])
        .arg(rust.join("Cargo.toml"))
        .arg("--")
        .arg("--cfg")
        .arg(format!("rust_bridge_{:x}", hash.finish()))
        .env("RUSTC_BOOTSTRAP", "1")
        .env("RUSTC_WORKSPACE_WRAPPER", std::env::current_exe().unwrap())
        .env("RUST_BRIDGE_PACKAGE", &rust)
        .env("RUST_BRIDGE_TEXT", &program));
    let asked = start.elapsed();

    // the library, with the same crates
    let lib = format!("{}_shim", name.replace('-', "_"));
    let dependencies: String = manifest
        .split("\n[")
        .filter_map(|s| s.strip_prefix("dependencies]"))
        .map(|s| s.replace("path = \"", "path = \"../").replace("\"..//", "\"/"))
        .collect();
    // types come from crates that this one doesn't list, too: the same version
    let shim = std::fs::read_to_string(rust.join("shim/src/lib.rs")).unwrap();
    let lock = std::fs::read_to_string(rust.join("Cargo.lock")).unwrap_or_default();
    let mut more = String::new();
    for package in lock.split("[[package]]").skip(1) {
        let get = |key: &str| package.lines().find_map(|l| l.strip_prefix(key)).map(|v| v.trim_matches('"').to_string());
        let (Some(of), Some(version)) = (get("name = "), get("version = ")) else { continue };
        let ident = of.replace('-', "_");
        let used = shim.match_indices(&format!("{ident}::")).any(|(i, _)| !shim[..i].ends_with(|c: char| c.is_alphanumeric() || c == '_' || c == ':'));
        let listed = dependencies.lines().any(|l| l.split(['=', '.', ' ']).next() == Some(&of));
        if used && !listed && of != name && !more.contains(&format!("\n{of} =")) {
            more += &format!("\n{of} = {{ version = \"={version}\", default-features = false }}");
        }
    }
    // what the shim itself uses of Tokio, on top of what the crates turn on
    let features = if shim.contains("tokio::runtime::Builder") { "[features]\ndefault = [\"tokio/rt-multi-thread\"]\n\n" } else { "" };
    let dependencies = format!("{}{more}\n", dependencies.trim_end());
    write(&rust.join("shim/Cargo.toml"), &format!(
        "[package]\nname = \"{lib}\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n[lib]\ncrate-type = [\"cdylib\"]\n\n[profile.dev]\npanic = \"abort\"\n\n[profile.release]\npanic = \"abort\"\n\n[workspace]\n\n{features}[dependencies]\n{name} = {{ path = \"..\" }}{}",
        if dependencies.is_empty() { "\n".into() } else { dependencies }
    ));
    write(&rust.join("Proverb.toml"), &format!(
        "manifest-version = 1\n[package]\nname = \"rust\"\nversion = \"0.0.0\"\n\n[native.shim]\nlink = \"{lib}\"\n"
    ));
    let file = format!("lib{lib}.{}", if cfg!(target_os = "macos") { "dylib" } else { "so" });
    let to = rust.join("lib").join(&file);
    let _ = std::fs::create_dir_all(rust.join("lib"));
    let name_it = if cfg!(target_os = "macos") { "install_name" } else { "soname" };
    run(Command::new("cargo")
        .args(["rustc", "--quiet", "--release", "--manifest-path"])
        .arg(rust.join("shim/Cargo.toml"))
        .arg("--target-dir")
        .arg(rust.join("target"))
        .arg("--")
        .arg(format!("-Clink-arg=-Wl,-{name_it},{}", to.display())));
    std::fs::copy(rust.join("target/release").join(&file), &to).unwrap();
    if std::env::var_os("PROVERB_TIMES").is_some() {
        eprintln!("rust-bridge: ask and print {asked:.1?}, build {:.1?}", start.elapsed() - asked);
    }
}

/// The crates that use Tokio, through others or not, as Cargo.lock says.
fn on_tokio(package: &Path) -> std::collections::BTreeSet<String> {
    let lock = std::fs::read_to_string(package.join("Cargo.lock")).unwrap_or_default();
    let mut uses = std::collections::BTreeMap::new();
    for p in lock.split("[[package]]").skip(1) {
        let Some(name) = p.lines().find_map(|l| l.strip_prefix("name = ")) else { continue };
        let on = p.split_once("dependencies = [").map_or("", |(_, d)| d.split(']').next().unwrap());
        let on: Vec<_> = on.split('"').filter_map(|d| d.split(' ').next()).map(|d| d.replace('-', "_")).collect();
        uses.entry(name.trim_matches('"').replace('-', "_")).or_insert_with(Vec::new).extend(on);
    }
    let mut found: std::collections::BTreeSet<_> = uses.keys().filter(|n| *n == "tokio").cloned().collect();
    loop {
        let more: Vec<_> = uses.iter().filter(|(n, on)| !found.contains(*n) && on.iter().any(|d| found.contains(d))).map(|(n, _)| n.clone()).collect();
        if more.is_empty() {
            return found;
        }
        found.extend(more);
    }
}

fn run(command: &mut Command) {
    if !command.status().is_ok_and(|s| s.success()) {
        exit(1);
    }
}

/// Leaves a file alone that is already right, so that nothing is built again.
fn write(path: &Path, text: &str) {
    if std::fs::read_to_string(path).is_ok_and(|old| old == text) {
        return;
    }
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

fn sources(dir: &Path, out: &mut String) {
    let mut entries: Vec<_> = std::fs::read_dir(dir).into_iter().flatten().flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            sources(&p, out);
        } else if p.extension().is_some_and(|e| e == "prvb") {
            *out += &std::fs::read_to_string(&p).unwrap();
        }
    }
}

/// A path that also works in another crate: `crate::` is replaced later.
#[macro_export]
macro_rules! named {
    ($e:expr) => {
        rustc_middle::ty::print::with_no_trimmed_paths!(rustc_middle::ty::print::with_crate_prefix!($e))
    };
}
