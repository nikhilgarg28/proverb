//! Makes the bridge to a program's Rust crates (RFC 0228, `rust.bridge`).
//!
//! The program's names below `rust` are read from its sources. A program of its
//! own, `proverb-rust-bridge`, runs in the place of rustc and prints a Rust library
//! and a Proverb package, which has all that the program uses. Cargo builds the
//! library, and the program is linked to it. Each crate of the program sees the
//! Rust crates that it lists through one more package, its view.
//!
//! Everything lies in one folder of the build directory:
//!
//! - `names`: a crate that names each Rust crate, for rustc to look at
//! - `shim`: the C functions, in Rust
//! - `proverb`: the Proverb package that calls them
//! - `views`: one package for each set of Rust crates that a crate lists
//! - `lib`: the built library

use crate::build_options::{Mode, Options};
use crate::manifest::{bad, rust_crates};
use crate::pipeline::{Failure, Result};
use proverb_syntax::lex::lex;
use rust_crates::{Crates, write};
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::{fs, time::UNIX_EPOCH};
use toml::{Table, Value};

/// What a view calls the package that has everything.
pub const ALL: &str = "all_rust";
const HEAD: &str = "manifest-version = 1\n[package]\nname = \"rust\"\nversion = \"0.0.0\"\n";

pub struct Bridge {
    pub folder: PathBuf,
    crates: Crates,
    /// The platform to build for, if it isn't just this machine, and flags of
    /// rustc for it.
    target: Option<&'static str>,
    /// Whether the program may run in memory.
    in_memory: bool,
    /// What rustc calls the static library there.
    library: &'static str,
    flags: String,
    /// The manifests of all packages, and whether each lists Rust crates.
    packages: Vec<(PathBuf, bool)>,
    made: OnceCell<Option<Made>>,
}

/// A dynamic library, and the C functions in it that Proverb code calls.
#[derive(Clone)]
pub struct Library {
    pub path: PathBuf,
    pub names: Arc<BTreeSet<String>>,
}

pub struct Made {
    /// The manifest of the package with everything that the program uses.
    pub manifest: PathBuf,
    pub link_arguments: Vec<String>,
    /// The same C functions for a program in memory.
    pub library: Option<Library>,
    pub folder: PathBuf,
    /// The modules of its root, one for each Rust crate, and its other names.
    modules: Vec<String>,
    items: Vec<String>,
}

impl Bridge {
    pub fn new(crates: Crates, packages: Vec<(PathBuf, bool)>, options: &Options) -> Self {
        let triple = options.platform.triple();
        let cpu = options.target_cpu.map(|cpu| cpu.name());
        let ours = triple == proverb_target::Platform::host().triple() && cpu.is_none();
        let mut folder = crates.folder.join("bridge");
        if !ours {
            folder.push(match cpu {
                Some(cpu) => format!("{triple}-{cpu}"),
                None => triple.into(),
            });
        }
        Self {
            folder,
            target: (!ours).then_some(triple),
            in_memory: ours && options.jit && options.mode == Mode::Run,
            library: if triple.ends_with("-msvc") {
                "proverb_rust_shim.lib"
            } else {
                "libproverb_rust_shim.a"
            },
            flags: cpu.map_or_else(String::new, |cpu| format!("-Ctarget-cpu={cpu}")),
            crates,
            packages,
            made: OnceCell::new(),
        }
    }

    /// Makes it, once in each run of the compiler. There is none for a program
    /// that lists Rust crates and never names one.
    pub fn made(&self) -> Result<Option<&Made>> {
        if let Some(made) = self.made.get() {
            return Ok(made.as_ref());
        }
        let used = self.used()?;
        let made = used.any.then(|| self.make(&used)).transpose()?;
        Ok(self.made.get_or_init(|| made).as_ref())
    }

    fn make(&self, used: &Used) -> Result<Made> {
        let folder = &self.folder;
        let io = |path: &Path| {
            let path = path.to_path_buf();
            move |error: std::io::Error| Failure::io(&path, error)
        };
        fs::create_dir_all(folder).map_err(io(folder))?;
        // Another run of the compiler may make the same files.
        let guard = folder.join("in-use");
        let file = fs::File::create(&guard).map_err(io(&guard))?;
        file.lock().map_err(io(&guard))?;

        self.name(used)?;
        self.ask(used)?;
        let (link_arguments, library) = self.build()?;
        let root = folder.join("proverb/src/lib.prvb");
        let text = fs::read_to_string(&root).map_err(io(&root))?;
        let manifest = folder.join("proverb/Proverb.toml");
        write(&manifest, HEAD.as_bytes())?;
        let (mut modules, mut items) = (vec![], vec![]);
        for line in text.lines() {
            let Some((kind, rest)) = line
                .strip_prefix("pub ")
                .and_then(|line| line.split_once(' '))
            else {
                continue;
            };
            let end = rest.find(|c: char| c != '_' && !c.is_alphanumeric());
            let name = rest[..end.unwrap_or(rest.len())].to_string();
            match kind {
                "mod" => modules.push(name),
                "struct" | "enum" | "trait" | "type" => items.push(name),
                _ => {}
            }
        }
        Ok(Made {
            manifest,
            link_arguments,
            library,
            folder: folder.clone(),
            modules,
            items,
        })
    }

    /// The crate that rustc is asked about, and the workspace with the library.
    fn name(&self, used: &Used) -> Result<()> {
        let mut text = String::from("// Made by the Proverb compiler. Do not edit.\n");
        for name in self.crates.listed.keys() {
            writeln!(text, "pub extern crate {name};").unwrap();
        }
        // Not for the program to name, but rustc names a type only by a crate
        // that is here.
        for name in self.crates.found.keys() {
            writeln!(text, "extern crate {name};").unwrap();
        }
        // Cargo asks again if this file changes.
        let asks = proverb_package::sha256(self.asked(used).as_bytes());
        write!(
            text,
            "pub extern crate std as rust_std;\n// {asks} {}\n",
            stamp(&program()?)
        )
        .unwrap();
        write(&self.folder.join("names/src/lib.rs"), text.as_bytes())?;
        write(
            &self.folder.join("Cargo.toml"),
            b"[workspace]\nmembers = [\"names\", \"shim\"]\nresolver = \"3\"\n\n\
              [profile.release]\npanic = \"abort\"\n",
        )?;
        let mut names = package("proverb-rust-names");
        let mut dependencies = self.listed();
        dependencies.extend(self.others(|_| true));
        names.insert("dependencies".into(), Value::Table(dependencies));
        write(
            &self.folder.join("names/Cargo.toml"),
            names.to_string().as_bytes(),
        )?;
        // Cargo wants the other member to be there.
        let shim = self.folder.join("shim/Cargo.toml");
        if !shim.exists() {
            write(&shim, package("proverb-rust-shim").to_string().as_bytes())?;
            write(&self.folder.join("shim/src/lib.rs"), b"")?;
        }
        // Start from the program's versions. Cargo adds these two packages.
        let lock = self.crates.lock.to_string();
        let from = self.folder.join("from.lock");
        let ours = self.folder.join("Cargo.lock");
        if !ours.exists() || fs::read(&from).ok().as_deref() != Some(lock.as_bytes()) {
            write(&ours, lock.as_bytes())?;
            write(&from, lock.as_bytes())?;
        }
        Ok(())
    }

    /// The lines that the bridge reads.
    fn asked(&self, used: &Used) -> String {
        let mut text = used.text(&self.crates.tokio, &self.crates.stated);
        writeln!(text, "runtime {}", self.tokio()).unwrap();
        text
    }

    /// The name that this program has for Tokio.
    fn tokio(&self) -> &str {
        let mut listed = self.crates.listed.iter();
        let renamed = listed.find(|(_, c)| c.value.get("package") == Some(&"tokio".into()));
        renamed.map_or("tokio", |(name, _)| name)
    }

    fn listed(&self) -> Table {
        let listed = self.crates.listed.values();
        listed
            .map(|c| (c.key.clone(), Value::Table(c.value.clone())))
            .collect()
    }

    /// Crates that no package lists, if their name is wanted.
    fn others(&self, wanted: impl Fn(&str) -> bool) -> Table {
        let found = self.crates.found.iter();
        found
            .filter(|(name, _)| wanted(name))
            .map(|(name, entry)| (name.clone(), Value::Table(entry.clone())))
            .collect()
    }

    fn cargo(&self, package: &str) -> Command {
        let mut command = rust_crates::command(&self.crates.toolchain.join("bin/cargo"));
        command
            .args(["rustc", "--quiet", "--release", "--offline", "--lib", "-p"])
            .arg(package)
            .current_dir(&self.folder);
        if let Some(target) = self.target {
            command.args(["--target", target]);
            if !self.flags.is_empty() {
                // Only for this platform, so not for build scripts and macros.
                let name = target.to_uppercase().replace(['-', '.'], "_");
                command.env(format!("CARGO_TARGET_{name}_RUSTFLAGS"), &self.flags);
            }
        }
        command
    }

    /// Cargo's own command, on the workspace that has the program's Rust crates.
    pub fn run_cargo(&self, arguments: &[String]) -> Result<std::process::ExitStatus> {
        rust_crates::command(&self.crates.toolchain.join("bin/cargo"))
            .args(arguments)
            .current_dir(&self.crates.folder)
            .status()
            .map_err(|error| Failure::io(&self.crates.folder, error))
    }

    /// The Proverb signatures of an item, or of a module or crate, as text.
    pub fn show(&self, path: &str) -> Result<String> {
        let used = Used {
            show: Some(path.strip_prefix("rust::").unwrap_or(path).into()),
            ..Used::default()
        };
        self.name(&used)?;
        let shown = self.folder.join("show.txt");
        let _ = fs::remove_file(&shown);
        self.ask(&used)?;
        fs::read_to_string(&shown).map_err(|error| Failure::io(&shown, error))
    }

    /// A line for each Rust crate that a package lists.
    pub fn status(&self) -> Result<String> {
        let used = Used {
            count: self.crates.listed.keys().cloned().collect(),
            ..Used::default()
        };
        self.name(&used)?;
        let counts = self.folder.join("counts.txt");
        let _ = fs::remove_file(&counts);
        self.ask(&used)?;
        let counts = fs::read_to_string(&counts).map_err(|error| Failure::io(&counts, error))?;
        let mut out = String::new();
        for line in counts.lines() {
            let mut parts = line.split('\t');
            let mut next = || parts.next().unwrap_or_default();
            let (name, cross, all, generic) = (next(), next(), next(), next());
            let version = self.crates.listed.get(name).map_or("", |c| &c.version);
            write!(out, "{name} {version}: {cross} of {all} functions cross").unwrap();
            if generic != "0" {
                write!(out, "; generic types that need a named instance: {generic}").unwrap();
            }
            out.push('\n');
        }
        Ok(out)
    }

    fn ask(&self, used: &Used) -> Result<()> {
        let uses = self.folder.join("used.txt");
        write(&uses, self.asked(used).as_bytes())?;
        let errors = self.folder.join("errors.txt");
        write(&errors, b"")?;
        let libraries = self.crates.toolchain.join("lib");
        let output = self
            .cargo("proverb-rust-names")
            .env("RUSTC_WORKSPACE_WRAPPER", program()?)
            .env("RUSTC_BOOTSTRAP", "1")
            .env("PROVERB_BRIDGE_USED", &uses)
            .env("PROVERB_BRIDGE_TO", &self.folder)
            // where the bridge finds rustc's own library
            .env("DYLD_LIBRARY_PATH", &libraries)
            .env("LD_LIBRARY_PATH", &libraries)
            .output()
            .map_err(|error| Failure::io(&self.folder, error))?;
        if output.status.success() {
            return Ok(());
        }
        let wrong = fs::read_to_string(&errors).unwrap_or_default();
        let Some((name, first)) = wrong.lines().find_map(|line| line.split_once('\t')) else {
            let mut failure = bad(
                &self.packages[0].0,
                "a Rust crate of this program doesn't build",
            );
            failure.file = None;
            failure.help = String::from_utf8_lossy(&output.stderr).trim().into();
            return Err(failure);
        };
        let place = used.paths.get(name);
        if used.show.is_some() {
            let mut failure = bad(&self.packages[0].0, first);
            failure.file = None;
            failure.help = "Name a crate that the program lists, or a module or item in it.".into();
            return Err(failure);
        }
        let mut failure = match place {
            Some(use_) => bad(
                &use_.file,
                format!(
                    "`rust::{name}` in line {} can't be used: {first}",
                    use_.line
                ),
            ),
            None => bad(&self.packages[0].0, first),
        };
        let more: Vec<_> = wrong
            .lines()
            .skip(1)
            .map(|l| l.replace('\t', ": "))
            .collect();
        failure.help = if more.is_empty() {
            "Only public Rust items that have a form in Proverb can be named.".into()
        } else {
            format!("There is more:\n{}", more.join("\n"))
        };
        Err(failure)
    }

    /// Builds the library, and gives what the linker needs for it.
    fn build(&self) -> Result<(Vec<String>, Option<Library>)> {
        let folder = &self.folder;
        let source = folder.join("shim/src/lib.rs");
        let text = fs::read_to_string(&source).map_err(|error| Failure::io(&source, error))?;
        let mut dependencies = self.listed();
        dependencies.extend(self.others(|name| names_crate(&text, name)));
        let tokio = self.tokio();
        let key = self.crates.listed.get(tokio).map_or(tokio, |c| &c.key);
        if text.contains("::runtime::Builder::new_multi_thread")
            && let Some(Value::Table(tokio)) = dependencies.get_mut(key)
        {
            let features = tokio.entry("features").or_insert(Value::Array(vec![]));
            if let Some(features) = features.as_array_mut() {
                features.push("rt-multi-thread".into());
            }
        }
        let mut manifest = package("proverb-rust-shim");
        manifest.insert("dependencies".into(), Value::Table(dependencies));
        let path = folder.join("shim/Cargo.toml");
        write(&path, manifest.to_string().as_bytes())?;
        let native = folder.join("native.txt");
        let output = self
            .cargo("proverb-rust-shim")
            .arg("--crate-type")
            .arg(match self.in_memory {
                true => "staticlib,cdylib",
                false => "staticlib",
            })
            .arg("--")
            .arg(format!("--print=native-static-libs={}", native.display()))
            .output()
            .map_err(|error| Failure::io(folder, error))?;
        if !output.status.success() {
            let mut failure = Failure::new(
                903,
                "rustc refuses the bridge to the Rust crates of this program",
                String::from_utf8_lossy(&output.stderr).trim(),
            );
            failure.file = Some(source);
            return Err(failure);
        }
        let built = folder
            .join("target")
            .join(self.target.unwrap_or_default())
            .join("release");
        let to = self.keep(&built.join(self.library), "a")?;
        let library = match self.in_memory {
            true => {
                let (start, end) = (std::env::consts::DLL_PREFIX, std::env::consts::DLL_SUFFIX);
                let library = built.join(format!("{start}proverb_rust_shim{end}"));
                let names = text.split("extern \"C\" fn ").skip(1);
                let names = names.filter_map(|rest| Some(rest.split_once('(')?.0.to_string()));
                Some(Library {
                    path: self.keep(&library, &end[1..])?,
                    names: Arc::new(names.collect()),
                })
            }
            false => None,
        };
        let mut arguments = vec![to.to_string_lossy().into_owned()];
        let native = fs::read_to_string(&native).unwrap_or_default();
        // A Proverb program is linked to these in any case.
        let ours = ["-lSystem", "-lc", "-lm"];
        let native = native
            .split_whitespace()
            .filter(|name| !ours.contains(name));
        arguments.extend(native.map(String::from));
        Ok((arguments, library))
    }

    /// Copies a library to a name that has its content, since a program is
    /// linked again if the name changes.
    fn keep(&self, library: &Path, kind: &str) -> Result<PathBuf> {
        let folder = self.folder.join("lib").join(kind);
        let known = folder.join("known.txt");
        let now = stamp(library);
        let old = fs::read_to_string(&known).unwrap_or_default();
        let old = old.split_once('\n').filter(|(at, _)| *at == now);
        if let Some(to) = old
            .map(|(_, name)| folder.join(name))
            .filter(|to| to.exists())
        {
            return Ok(to);
        }
        let bytes = fs::read(library).map_err(|error| Failure::io(library, error))?;
        let hash = blake3::hash(&bytes).to_hex();
        let name = format!("libproverb_rust-{}.{kind}", &hash[..16]);
        let _ = fs::remove_dir_all(&folder);
        let to = folder.join(&name);
        write(&to, &bytes)?;
        write(&known, format!("{now}\n{name}").as_bytes())?;
        Ok(to)
    }

    /// What the sources of the program say about Rust.
    fn used(&self) -> Result<Used> {
        let mut used = Used::default();
        for (manifest, lists) in &self.packages {
            let mut files = vec![];
            if manifest.extension().is_some_and(|e| e == "prvb") {
                files.push(manifest.clone());
            } else if let Some(folder) = manifest.parent() {
                sources(folder, &mut files).map_err(|error| Failure::io(folder, error))?;
            }
            for file in files {
                let text = fs::read_to_string(&file).map_err(|error| Failure::io(&file, error))?;
                used.read(&text, lists.then_some(&file));
            }
        }
        Ok(used)
    }
}

impl Made {
    /// The manifest of a package `rust` with only these crates.
    pub fn view(&self, crates: &BTreeSet<String>) -> Result<PathBuf> {
        let mut text = String::from("// Made by the Proverb compiler. Do not edit.\n");
        for name in &self.items {
            writeln!(text, "pub use {ALL}::{name};").unwrap();
        }
        for name in &self.modules {
            if name == "rust_std"
                || crates.contains(name.trim_end_matches('_'))
                || crates.contains(name)
            {
                writeln!(text, "pub use {ALL}::{name};").unwrap();
            }
        }
        let names: Vec<_> = crates.iter().map(String::as_str).collect();
        let hash = proverb_package::sha256(names.join(" ").as_bytes());
        let folder = self.folder.join("views").join(&hash[..16]);
        write(&folder.join("src/lib.prvb"), text.as_bytes())?;
        let manifest = folder.join("Proverb.toml");
        write(&manifest, HEAD.as_bytes())?;
        Ok(manifest)
    }
}

/// Whether the compiler made a file for the Rust crates of a program.
pub fn is_made(path: &Path) -> bool {
    let mut parts = path.components().rev().map(|part| part.as_os_str());
    parts.any(|part| part == "bridge")
        && ["rust", "proverb-cache", "target"]
            .iter()
            .all(|name| parts.next() == Some(name.as_ref()))
}

/// `proverb-rust-bridge`, which lies beside the compiler.
fn program() -> Result<PathBuf> {
    let path = std::env::var_os("PROVERB_RUST_BRIDGE").map(PathBuf::from);
    let path = path.or_else(|| {
        let ours = std::env::current_exe().ok()?;
        Some(ours.with_file_name(format!(
            "proverb-rust-bridge{}",
            std::env::consts::EXE_SUFFIX
        )))
    });
    path.filter(|path| path.is_file()).ok_or_else(|| {
        Failure::new(
            903,
            "this program uses Rust crates, and this build of Proverb has no bridge to Rust",
            "Run `cargo xtask rust-bridge` in the `compiler/` folder of the Proverb repository.",
        )
    })
}

/// Tells versions of a large file apart without reading it.
fn stamp(path: &Path) -> String {
    let data = fs::metadata(path).ok();
    let changed = data.as_ref().and_then(|data| data.modified().ok());
    let changed = changed.and_then(|at| at.duration_since(UNIX_EPOCH).ok());
    let length = data.map_or(0, |data| data.len());
    format!("{length} {}", changed.map_or(0, |at| at.as_nanos()))
}

fn package(name: &str) -> Table {
    let package = [("name", name), ("version", "0.0.0"), ("edition", "2024")];
    let package = package.map(|(key, value)| (key.to_string(), value.into()));
    Table::from_iter([(
        "package".to_string(),
        Value::Table(Table::from_iter(package)),
    )])
}

/// Whether Rust code has a path that starts with this crate.
fn names_crate(text: &str, name: &str) -> bool {
    text.match_indices(&format!("{name}::"))
        .any(|(at, _)| !text[..at].ends_with(|c: char| c == '_' || c == ':' || c.is_alphanumeric()))
}

/// The Proverb files of a package, without those of a package inside it.
fn sources(folder: &Path, files: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in fs::read_dir(folder)? {
        let entry = entry?;
        let path = entry.path();
        if entry.file_type()?.is_dir() {
            let name = entry.file_name();
            let skipped = name == "target" || name.to_string_lossy().starts_with('.');
            if !skipped && !path.join("Proverb.toml").is_file() {
                sources(&path, files)?;
            }
        } else if path.extension().is_some_and(|e| e == "prvb") {
            files.push(path);
        }
    }
    files.sort();
    Ok(())
}

/// Where the program names a Rust item first.
struct Place {
    file: PathBuf,
    line: usize,
}

/// What a program says about Rust, by its tokens. That is more than it uses:
/// names are known only when the package that this is for exists.
#[derive(Default)]
struct Used {
    /// Paths below `rust` that are written out, as `regex::Regex::new`.
    paths: BTreeMap<String, Place>,
    /// Those that start with a name from a `use`, which something else may have too.
    maybe: BTreeSet<String>,
    /// Each name after `.` or `::`. A Rust function without such a call is left out.
    called: BTreeSet<String>,
    /// Whether anything follows `rust::`.
    any: bool,
    /// What `proverb bridge show` asks for.
    show: Option<String>,
    /// The crates that `proverb bridge status` counts the functions of.
    count: Vec<String>,
}

impl Used {
    /// For the bridge, which describes the lines.
    fn text(&self, tokio: &BTreeSet<String>, stated: &BTreeSet<String>) -> String {
        let mut out = String::new();
        let lines = [
            ("use", self.paths.keys().collect::<Vec<_>>()),
            ("maybe", self.maybe.iter().collect()),
            ("call", self.called.iter().collect()),
            ("stated", stated.iter().collect()),
            ("tokio", tokio.iter().collect()),
        ];
        for (kind, names) in lines {
            for name in names {
                writeln!(out, "{kind} {name}").unwrap();
            }
        }
        if let Some(path) = &self.show {
            writeln!(out, "show {path}").unwrap();
        }
        for name in &self.count {
            writeln!(out, "count {name}").unwrap();
        }
        out
    }

    /// Reads one file. Without its path, only the calls: its package lists no
    /// Rust crate, and may still get values of Rust types from another.
    fn read(&mut self, text: &str, file: Option<&PathBuf>) {
        let tokens: Vec<(&str, usize)> = lex(text)
            .toks
            .iter()
            .map(|t| (&text[t.start as usize..t.end as usize], t.start as usize))
            .collect();
        let at = |i: usize| tokens.get(i).map_or("", |t| t.0);
        for i in 1..tokens.len() {
            if matches!(at(i - 1), "." | "::") && is_name(at(i)) {
                self.called.insert(at(i).into());
            }
        }
        let Some(file) = file else { return };
        self.any |= (1..tokens.len()).any(|i| at(i - 1) == "rust" && at(i) == "::");
        let line = |i: usize| 1 + text[..tokens[i].1].matches('\n').count();
        let mut found = vec![];
        let mut short = BTreeMap::new();
        for i in 0..tokens.len() {
            if at(i) == "use" && at(i + 1) == "rust" {
                imports(&at, &mut (i + 1), &mut vec![], &mut |path, name, i| {
                    short.insert(name.to_string(), path.clone());
                    found.push((path, i));
                });
            }
        }
        for i in 0..tokens.len() {
            if at(i + 1) != "::" || !is_name(at(i)) || i > 0 && matches!(at(i - 1), "::" | "use") {
                continue;
            }
            let mut path = vec![at(i)];
            let mut next = i + 1;
            while at(next) == "::" && is_name(at(next + 1)) {
                path.push(at(next + 1));
                next += 2;
            }
            if path.len() == 1 {
                continue; // `bytes::{` in an import
            }
            if path[0] == "rust" {
                found.push((path[1..].iter().map(|p| p.to_string()).collect(), i));
            } else if let Some(start) = short.get(path[0]) {
                let whole = [start.join("::"), path[1..].join("::")].join("::");
                self.maybe.insert(whole);
            }
        }
        for (path, i) in found {
            // `rust::Rust` or `rust::HashMap_String_u32`: the bridge has it, or not
            if path.len() > 1 {
                let place = || Place {
                    file: file.clone(),
                    line: line(i),
                };
                self.paths.entry(path.join("::")).or_insert_with(place);
            }
        }
    }
}

fn is_name(token: &str) -> bool {
    token.starts_with(|c: char| c == '_' || c.is_alphabetic())
}

/// Every import of the tree at `i`: its path below `rust`, its name here and
/// the token where it is.
fn imports<'t>(
    at: &impl Fn(usize) -> &'t str,
    i: &mut usize,
    before: &mut Vec<String>,
    found: &mut impl FnMut(Vec<String>, &str, usize),
) {
    let length = before.len();
    let start = *i;
    loop {
        if at(*i) == "{" {
            *i += 1;
            while !matches!(at(*i), "}" | "") {
                imports(at, i, before, found);
                if at(*i) == "," {
                    *i += 1;
                } else if at(*i) != "}" {
                    break; // a mistake, which the parser reports
                }
            }
            *i += 1;
            break;
        }
        if !is_name(at(*i)) {
            *i += 1;
            break;
        }
        if at(*i) != "self" {
            before.push(at(*i).into());
        }
        *i += 1;
        if at(*i) == "::" {
            *i += 1;
            continue;
        }
        let mut name = before.last().cloned().unwrap_or_default();
        if at(*i) == "as" {
            name = at(*i + 1).into();
            *i += 2;
        }
        found(before[1..].to_vec(), &name, start);
        break;
    }
    before.truncate(length);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(text: &str) -> Used {
        let mut used = Used::default();
        used.read(text, Some(&PathBuf::from("a.prvb")));
        used
    }

    #[test]
    fn imports_and_paths_are_found() {
        let used = read(
            "use rust::regex::{Regex, bytes::{self, Regex as Bytes}};\n\
             use rust::{Rust, semver};\n\
             // rust::not::This\n\
             fn f() { rust::json::Value::new(); semver::Version::parse(\"rust::a::b\"); }",
        );
        let paths: Vec<_> = used
            .paths
            .iter()
            .map(|(path, at)| (path.as_str(), at.line))
            .collect();
        assert_eq!(
            paths,
            [
                ("json::Value::new", 4),
                ("regex::Regex", 1),
                ("regex::bytes", 1),
                ("regex::bytes::Regex", 1),
            ]
        );
        assert_eq!(
            used.maybe,
            BTreeSet::from(["semver::Version::parse".into()])
        );
        assert!(used.called.contains("parse") && !used.called.contains("f"));
    }

    #[test]
    fn a_crate_is_named_at_the_start_of_a_path() {
        assert!(names_crate("fn f(x: regex::Regex)", "regex"));
        assert!(!names_crate(
            "fn f(x: my_regex::Regex, y: a::regex::B)",
            "regex"
        ));
    }
}
