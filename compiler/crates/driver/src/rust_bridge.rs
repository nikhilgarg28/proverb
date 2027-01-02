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
//! - `sizes`: the generic Rust types that the program has values of, for rustc to lay out
//! - `proverb`: the Proverb package that calls them
//! - `views`: one package for each set of Rust crates that a crate lists
//! - `lib`: the built library

use crate::build_options::{Mode, Options};
use crate::manifest::{bad, rust_crates};
use crate::pipeline::{Failure, Result};
use proverb_codegen::Reference;
use proverb_erase::{Operand, Program, Rust, RustArgument, RustCall, RustType};
use proverb_syntax::lex::lex;
use rust_crates::{Crates, write};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex, OnceLock};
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
    offline: bool,
    /// What rustc calls the static library there.
    library: &'static str,
    flags: String,
    /// The manifests of all packages, and whether each lists Rust crates.
    packages: Vec<(PathBuf, bool)>,
    made: OnceLock<Option<Made>>,
    linked: Mutex<Linked>,
}

/// What the program is linked to, once the library is built.
#[derive(Clone, Default)]
pub struct Linked {
    pub arguments: Vec<String>,
    /// The same C functions for a program in memory.
    pub library: Option<Library>,
}

/// The generic Rust code that the program names.
pub struct Generic {
    /// As erasure wants it, without sizes.
    rust: Rust,
    /// The Rust types and their bytes, by the paths of the declarations: the
    /// type without its type arguments, and its lifetimes.
    types: BTreeMap<String, (String, String)>,
    /// The traits that a program can implement.
    traits: BTreeMap<String, Trait>,
    /// By the names of functions: for each type parameter, which values have that
    /// type or one that belongs to it, as the bridge writes it.
    lent: BTreeMap<String, Vec<String>>,
    /// For what stands for a type that Rust chose, or for one that belongs to it:
    /// the trait for which that was chosen, and its path in Rust.
    roots: BTreeMap<String, (String, String)>,
}

/// How a type implements a trait of Rust with what the program has.
#[derive(Debug, Clone)]
struct Trait {
    path: String,
    /// The traits with a type that Rust chooses, as `Hasher` for `Hash`.
    picked: Vec<String>,
    /// For each member its header, and its body behind `\u{2}` up to `\u{3}`.
    members: String,
    /// It stands for the type of a closure, and `members` is the body.
    call: Option<Call>,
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
    pub folder: PathBuf,
    /// The modules of its root, one for each Rust crate, and its other names.
    modules: Vec<String>,
    items: Vec<String>,
    pub generic: Option<Generic>,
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
            offline: options.offline,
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
            made: OnceLock::new(),
            linked: Mutex::default(),
        }
    }

    /// Makes it, once in each run of the compiler. There is none for a program
    /// that lists Rust crates and never names one.
    pub fn made(&self) -> Result<Option<&Made>> {
        if let Some(made) = self.made.get() {
            return Ok(made.as_ref());
        }
        self.toolchain()?;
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
        let generic = self.generic()?;
        // the library has one function for each instance that the program uses,
        // and nobody knows yet which ones those are
        if generic.is_none() {
            write(&folder.join(INSTANCES), b"")?;
            self.build()?;
        }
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
            folder: folder.clone(),
            modules,
            items,
            generic,
        })
    }

    /// The crate that rustc is asked about, and the workspace with the library.
    fn name(&self, used: &Used) -> Result<()> {
        let target = self
            .target
            .unwrap_or_else(|| proverb_target::Platform::host().triple());
        // Keep Rust's normal prelude so rustc prints the public std paths
        // (e.g. std::io::Error) in the signatures used to build the shim.
        let mut text = if crate::manifest::rust_toolchain::supports_std(target) {
            String::from("pub use ::std;\n")
        } else {
            String::from("#![no_std]\n")
        };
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
            "pub fn from_value<P, T: Into<P>>(value: T) -> P {{ value.into() }}\n// {asks} {}\n",
            stamp(&program()?)
        )
        .unwrap();
        write(&self.folder.join("names/src/lib.rs"), text.as_bytes())?;
        write(
            &self.folder.join("Cargo.toml"),
            b"[workspace]\nmembers = [\"names\", \"shim\", \"sizes\"]\nresolver = \"3\"\n\n\
              [profile.release]\npanic = \"abort\"\n",
        )?;
        let mut names = package("proverb-rust-names");
        let dependencies = self.dependencies(|_| true);
        names.insert("dependencies".into(), Value::Table(dependencies));
        write(
            &self.folder.join("names/Cargo.toml"),
            names.to_string().as_bytes(),
        )?;
        // Cargo wants the other members to be there.
        for (member, name) in [
            ("shim", "proverb-rust-shim"),
            ("sizes", "proverb-rust-sizes"),
        ] {
            let manifest = self.folder.join(member).join("Cargo.toml");
            if !manifest.exists() {
                write(&manifest, package(name).to_string().as_bytes())?;
                write(&self.folder.join(member).join("src/lib.rs"), b"")?;
            }
        }
        // Start from the program's versions. Cargo adds these two packages.
        let lock = if self.crates.lock.is_empty() {
            "version = 4\n".into()
        } else {
            self.crates.lock.to_string()
        };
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
        let mut text = used.text(&self.crates.tokio);
        writeln!(text, "runtime {}", self.tokio()).unwrap();
        let names = self.names(&text);
        writeln!(text, "names {names}").unwrap();
        text
    }

    /// What the names of this program's C functions have that no other
    /// program's have, as two of them can be linked into one C program. Like
    /// Cargo, this tells packages apart by where they are.
    fn names(&self, used: &str) -> String {
        let mut all = blake3::Hasher::new();
        for (manifest, _) in &self.packages {
            all.update(manifest.as_os_str().as_encoded_bytes());
            all.update(b"\n");
        }
        all.update(self.crates.lock.to_string().as_bytes());
        all.update(used.as_bytes());
        all.finalize().to_hex()[..16].into()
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

    /// What a Rust crate of the bridge depends on: what the packages list, and
    /// the others that it names. The runtime for futures is there whenever the
    /// program has Tokio, and then with the same feature in each of these
    /// crates, since a feature can change the size of a type.
    fn dependencies(&self, named: impl Fn(&str) -> bool) -> Table {
        let tokio = self.tokio();
        let mut all = self.listed();
        all.extend(self.others(|name| name == tokio || named(name)));
        let key = self.crates.listed.get(tokio).map_or(tokio, |c| &c.key);
        if let Some(Value::Table(tokio)) = all.get_mut(key) {
            let features = tokio.entry("features").or_insert(Value::Array(vec![]));
            if let Some(features) = features.as_array_mut() {
                features.push("rt-multi-thread".into());
            }
        }
        all
    }

    /// Crates that no package lists, if their name is wanted.
    fn others(&self, wanted: impl Fn(&str) -> bool) -> Table {
        let found = self.crates.found.iter();
        found
            .filter(|(name, _)| wanted(name))
            .map(|(name, entry)| (name.clone(), Value::Table(entry.clone())))
            .collect()
    }

    // A std-only program did not need Cargo during version resolution.
    fn toolchain(&self) -> Result<&Path> {
        let cell = &self.crates.toolchain;
        if let Some(folder) = cell.get() {
            return Ok(folder);
        }
        let target = self
            .target
            .unwrap_or_else(|| proverb_target::Platform::host().triple());
        let (folder, _) =
            crate::manifest::rust_toolchain::find(&self.packages[0].0, target, self.offline)?;
        Ok(cell.get_or_init(|| folder))
    }

    fn cargo(&self, package: &str) -> Result<Command> {
        let mut command = rust_crates::command(&self.toolchain()?.join("bin/cargo"));
        command
            .args(["rustc", "--quiet", "--release", "--offline", "--lib", "-p"])
            .arg(package)
            // stronger than the environment and the files of Cargo, which
            // are stronger than the manifest
            .args(["--config", "profile.release.panic=\"abort\""])
            .current_dir(&self.folder);
        if let Some(target) = self.target {
            command.args(["--target", target]);
            if !self.flags.is_empty() {
                // Only for this platform, so not for build scripts and macros.
                let name = target.to_uppercase().replace(['-', '.'], "_");
                command.env(format!("CARGO_TARGET_{name}_RUSTFLAGS"), &self.flags);
            }
        }
        Ok(command)
    }

    /// Cargo's own command, on the workspace that has the program's Rust crates.
    pub fn run_cargo(&self, arguments: &[String]) -> Result<std::process::ExitStatus> {
        if self.crates.listed.is_empty() {
            return Err(bad(
                &self.packages[0].0,
                "this package has no Rust crates for Cargo",
            ));
        }
        rust_crates::command(&self.toolchain()?.join("bin/cargo"))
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
        if self.crates.listed.is_empty() {
            return Ok(String::new());
        }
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

    /// Runs the bridge in the place of rustc on a crate that is made for it.
    fn by_bridge(&self, package: &str) -> Result<std::process::Output> {
        let libraries = self.toolchain()?.join("lib");
        self.cargo(package)?
            .env("RUSTC_WORKSPACE_WRAPPER", program()?)
            .env("RUSTC_BOOTSTRAP", "1")
            .env("PROVERB_BRIDGE_USED", self.folder.join("used.txt"))
            .env("PROVERB_BRIDGE_TO", &self.folder)
            // where the bridge finds rustc's own library
            .env("DYLD_LIBRARY_PATH", &libraries)
            .env("LD_LIBRARY_PATH", &libraries)
            .output()
            .map_err(|error| Failure::io(&self.folder, error))
    }

    fn ask(&self, used: &Used) -> Result<()> {
        let uses = self.folder.join("used.txt");
        write(&uses, self.asked(used).as_bytes())?;
        let errors = self.folder.join("errors.txt");
        write(&errors, b"")?;
        let output = self.by_bridge("proverb-rust-names")?;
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

    /// Builds the library.
    fn build(&self) -> Result<()> {
        let folder = &self.folder;
        let source = folder.join("shim/src/lib.rs");
        let mut text = fs::read_to_string(&source).map_err(|error| Failure::io(&source, error))?;
        text += &fs::read_to_string(folder.join(INSTANCES)).unwrap_or_default();
        let mut manifest = package("proverb-rust-shim");
        manifest.insert(
            "dependencies".into(),
            Value::Table(self.dependencies(|name| names_crate(&text, name))),
        );
        let path = folder.join("shim/Cargo.toml");
        write(&path, manifest.to_string().as_bytes())?;
        let native = folder.join("native.txt");
        let output = self
            .cargo("proverb-rust-shim")?
            // only in this crate (`CALLS`)
            .env("RUSTC_BOOTSTRAP", "proverb_rust_shim")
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
            return Err(refused(&source, &output));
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
        *self.linked.lock().unwrap_or_else(|e| e.into_inner()) = Linked { arguments, library };
        Ok(())
    }

    pub fn linked(&self) -> Linked {
        self.linked
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone()
    }

    /// What the bridge listed of generic code, if the program uses any.
    fn generic(&self) -> Result<Option<Generic>> {
        let path = self.folder.join("generic.txt");
        let text = fs::read_to_string(&path).map_err(|error| Failure::io(&path, error))?;
        let used = self.folder.join("used.txt");
        let used = fs::read_to_string(&used).map_err(|error| Failure::io(&used, error))?;
        let names = used.lines().find_map(|line| line.strip_prefix("names "));
        let mut rust = Rust {
            names: names.unwrap_or_default().into(),
            ..Rust::default()
        };
        let mut types = BTreeMap::new();
        let mut traits = BTreeMap::new();
        let mut lent = BTreeMap::new();
        let mut roots = BTreeMap::new();
        for line in text.lines() {
            let mut parts = line.split('\t');
            let mut next = || parts.next().unwrap_or_default().to_string();
            match &*next() {
                "function" => {
                    let (name, count) = (next(), next().parse().unwrap_or(0));
                    let places = parts.next();
                    if let Some(places) = places {
                        let places = places.split(',').map(String::from).collect();
                        lent.insert(last(&name).to_string(), places);
                    }
                    rust.functions.insert(name, count);
                }
                "type" => {
                    let (name, of) = (next(), (next(), next()));
                    rust.types.insert(name.clone());
                    types.insert(name, of);
                }
                "picked" => {
                    let (name, root, path, of) = (next(), next(), next(), next());
                    rust.types.insert(name.clone());
                    roots.insert(last(&name).to_string(), (root, path));
                    types.insert(name, ("picked".into(), of));
                }
                "room" => {
                    let (name, of) = (next(), (next(), next()));
                    rust.rooms.insert(name.clone());
                    types.insert(name, of);
                }
                "trait" => {
                    let (name, path, uses, picked) = (next(), next(), next(), next());
                    let uses = uses.split(',').filter_map(|one| {
                        let (name, count) = one.rsplit_once(':')?;
                        Some((name.to_string(), count.parse().ok()?))
                    });
                    rust.traits.insert(name.clone(), uses.collect());
                    let picked = picked.split(',').filter(|one| !one.is_empty());
                    let of = Trait {
                        path,
                        picked: picked.map(String::from).collect(),
                        members: next(),
                        call: None,
                    };
                    traits.insert(name, of);
                }
                "call" => {
                    let (name, path, used) = (next(), next(), next());
                    let (params, lifetimes, inputs, output) = (next(), next(), next(), next());
                    let params = params.split(',').filter(|one| !one.is_empty());
                    let call = Call {
                        kind: path.clone(),
                        params: params.map(String::from).collect(),
                        lifetimes,
                        inputs,
                        output,
                    };
                    let (by, count) = used.rsplit_once(':').unwrap_or_default();
                    let uses = vec![(by.to_string(), count.parse().unwrap_or(0))];
                    rust.traits.insert(name.clone(), uses);
                    let of = Trait {
                        path,
                        picked: vec![],
                        members: next(),
                        call: Some(call),
                    };
                    traits.insert(name, of);
                }
                _ => {}
            }
        }
        let any = !(rust.functions.is_empty() && rust.rooms.is_empty());
        Ok(any.then_some(Generic {
            rust,
            types,
            traits,
            lent,
            roots,
        }))
    }

    /// Erases the program. One that uses generic Rust code is erased until the
    /// sizes that its Rust types had there are those that rustc gives them
    /// (`rust.generic.sizes`). If it is to run, the library is built for its
    /// instances then.
    pub fn settle<E>(
        &self,
        package: &str,
        mut erase: impl FnMut(Option<&Rust>) -> std::result::Result<Program, E>,
        fail: impl Fn(E) -> Failure,
        runs: bool,
    ) -> Result<Program> {
        let generic = self.made()?.and_then(|made| made.generic.as_ref());
        let Some(generic) = generic else {
            return erase(None).map_err(fail);
        };
        let guard = self.folder.join("in-use");
        let file = fs::File::create(&guard).map_err(|error| Failure::io(&guard, error))?;
        file.lock().map_err(|error| Failure::io(&guard, error))?;
        let generic = &generic.within(package);
        let mut rust = generic.rust.clone();
        // what the last build found is most often right
        let known = self.folder.join("sizes/known.txt");
        for line in fs::read_to_string(&known).unwrap_or_default().lines() {
            if let Some((room, name)) = read_room(line) {
                rust.sizes.insert(name.into(), room);
            }
        }
        for _ in 0..ROUNDS {
            let program = erase(Some(&rust)).map_err(&fail)?;
            let sizes = self.sizes(generic, &program)?;
            let same = (program.rust_rooms.iter())
                .all(|room| sizes.get(&room.shown) == Some(&(room.size, room.align)));
            if same {
                if !runs {
                    return Ok(program);
                }
                let lines = sizes
                    .iter()
                    .map(|(name, (size, align))| format!("{size} {align} {name}\n"));
                write(&known, lines.collect::<String>().as_bytes())?;
                let text = generic.instances(&program)?;
                write(&self.folder.join(INSTANCES), text.as_bytes())?;
                self.build()?;
                return Ok(program);
            }
            rust.sizes = sizes;
        }
        let mut failure = Failure::new(
            903,
            "a type of this program holds itself through a Rust type",
            "Put one of the values behind a pointer, as in a `Box`.",
        );
        failure.file = None;
        Err(failure)
    }

    /// What rustc gives the program's generic Rust types, if its own types have
    /// the sizes that they have in this program.
    fn sizes(&self, generic: &Generic, program: &Program) -> Result<BTreeMap<String, (u64, u64)>> {
        if program.rust_rooms.is_empty() {
            return Ok(BTreeMap::new());
        }
        let mut own = Own::new(program)?;
        let mut types = String::new();
        for (i, room) in program.rust_rooms.iter().enumerate() {
            if room.arguments.iter().any(|a| generic.stands(a)) {
                return Err(only_lent(last(&room.name)));
            }
            let arguments = own.write(generic, &room.arguments, &room.own).join(", ");
            let of = generic.named(&room.name, &arguments);
            writeln!(types, "pub type Room{i} = {of};").unwrap();
        }
        // a Rust type may ask for these of its arguments
        for call in program.rust_calls.values() {
            own.implements(generic, call);
        }
        let text = format!("{CALLS}{MADE}{}{types}", own.text(generic, false));
        let source = self.folder.join("sizes/src/lib.rs");
        let answer = self.folder.join("sizes.txt");
        let bridge = stamp(&self::program()?);
        let asked = self.folder.join("sizes/asked.txt");
        let question = format!("{bridge}\n{}\n{text}", self.crates.lock);
        if fs::read_to_string(&asked).ok().as_ref() != Some(&question) || !answer.exists() {
            let _ = fs::remove_file(&answer);
            let mut manifest = package("proverb-rust-sizes");
            let dependencies = self.dependencies(|name| names_crate(&text, name));
            manifest.insert("dependencies".into(), Value::Table(dependencies));
            write(
                &self.folder.join("sizes/Cargo.toml"),
                manifest.to_string().as_bytes(),
            )?;
            write(&source, text.as_bytes())?;
            let output = self.by_bridge("proverb-rust-sizes")?;
            if !output.status.success() {
                return Err(refused(&source, &output));
            }
            write(&asked, question.as_bytes())?;
        }
        let text = fs::read_to_string(&answer).map_err(|error| Failure::io(&answer, error))?;
        let rooms = text.lines().filter_map(read_room);
        let rooms: BTreeMap<_, _> = rooms.map(|(room, name)| (name.to_string(), room)).collect();
        let named = program.rust_rooms.iter().enumerate().map(|(i, room)| {
            let found = rooms.get(&format!("Room{i}")).copied();
            (room.shown.clone(), found.unwrap_or_default())
        });
        Ok(named.collect())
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
        // Only the view calls the module std. The package behind it still
        // needs Proverb's std for its own signatures.
        for module in &self.modules {
            let Some(name) = module.strip_prefix("rust_") else {
                continue;
            };
            if crates.contains(name.trim_end_matches('_')) || crates.contains(name) {
                writeln!(text, "pub use {ALL}::{module} as {name};").unwrap();
            }
        }
        let names: Vec<_> = crates.iter().map(String::as_str).collect();
        let hash = proverb_package::sha256(names.join(" ").as_bytes());
        let folder = self.folder.join("views").join(&hash[..16]);
        if !crates.contains("prelude") || !self.modules.iter().any(|m| m == "rust_prelude") {
            text.push_str("pub mod prelude;\n");
            write(
                &folder.join("src/prelude.prvb"),
                format!("pub use {ALL}::Rust;\n").as_bytes(),
            )?;
        }
        if crates.contains("std") && !self.modules.iter().any(|m| m == "rust_std") {
            // Importing the module alone asks rustc for no individual item.
            text.push_str("pub mod std;\n");
            write(&folder.join("src/std.prvb"), b"")?;
        }
        write(&folder.join("src/lib.prvb"), text.as_bytes())?;
        let manifest = folder.join("Proverb.toml");
        write(&manifest, HEAD.as_bytes())?;
        Ok(manifest)
    }
}

/// The type of a closure of Rust (`rust.generic.kept`).
#[derive(Debug, Clone)]
struct Call {
    /// `Fn`, `FnMut` or `FnOnce`.
    kind: String,
    params: Vec<String>,
    /// `<'f1>`, or nothing.
    lifetimes: String,
    /// A tuple.
    inputs: String,
    output: String,
}

impl Call {
    /// How Rust calls `Own{n}`, at these type arguments of the trait.
    fn implementation(&self, n: usize, arguments: &[String], body: &str, runs: bool) -> String {
        let Self {
            lifetimes,
            inputs,
            output,
            ..
        } = self;
        let body = if runs { body } else { "loop {}" };
        let named: String = (self.params.iter().zip(arguments))
            .map(|(name, of)| format!("type {name} = {of};\n"))
            .collect();
        // what can be called often can be called once
        let all = [
            (
                "FnOnce",
                "call_once",
                "mut self",
                "FnMut::call_mut(&mut self, all)",
            ),
            ("FnMut", "call_mut", "&mut self", "Fn::call(&*self, all)"),
            ("Fn", "call", "&self", ""),
        ];
        let mut out = format!("const _: () = {{\n{named}");
        for (kind, name, this, by_next) in all {
            let of = match kind {
                "FnOnce" => format!("type Output = {output}; "),
                _ => String::new(),
            };
            let last = *kind == *self.kind;
            let body = if last { body } else { by_next };
            writeln!(
                out,
                "impl{lifetimes} {kind}<{inputs}> for Own{n} {{ {of}extern \"rust-call\" fn {name}({this}, all: {inputs}) -> {output} {{ {body} }} }}"
            )
            .unwrap();
            if last {
                break;
            }
        }
        out + "};\n"
    }
}

/// How often the sizes may change. Each round after the first adds what the
/// one before found out, so a program would need types of that depth.
const ROUNDS: usize = 64;
/// The functions of the library for one choice of type arguments each.
const INSTANCES: &str = "shim/src/instances.rs";
const MADE: &str = "// Made by the Proverb compiler. Do not edit.
#![allow(unused, private_interfaces)]
use std::cell::UnsafeCell;
use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicPtr, Ordering::Relaxed};
";

/// The library implements the traits of closures for the program's types.
/// The version of rustc is fixed, so what is unstable doesn't change.
const CALLS: &str = "#![feature(fn_traits, unboxed_closures)]\n";

fn refused(source: &Path, output: &std::process::Output) -> Failure {
    let mut failure = Failure::new(
        903,
        "rustc refuses the bridge to the Rust crates of this program",
        String::from_utf8_lossy(&output.stderr).trim(),
    );
    failure.file = Some(source.into());
    failure
}

/// `24 8 Vec<u32>`: a size, an alignment and a name.
fn read_room(line: &str) -> Option<((u64, u64), &str)> {
    let (size, rest) = line.split_once(' ')?;
    let (align, name) = rest.split_once(' ')?;
    Some(((size.parse().ok()?, align.parse().ok()?), name))
}

/// The program's types that Rust code is used with, as Rust types that have
/// only a size (`rust.generic.bytes`).
struct Own {
    layouts: Vec<proverb_codegen::native_layout::Layout>,
    /// By name: the number, the declaration.
    found: BTreeMap<String, (usize, String)>,
    /// The traits of Rust that each has, as far as they are asked for.
    implemented: Vec<(usize, String, Vec<String>)>,
    /// Those whose bytes may be copied.
    copies: BTreeSet<usize>,
}

impl Own {
    /// What the types of the program implement of Rust's traits.
    /// The positions in `implemented` of what the types of a call implement.
    fn implements(&mut self, generic: &Generic, call: &RustCall) -> Vec<usize> {
        let mut out = vec![];
        for (at, name, arguments) in &call.implemented {
            let n = self.number(&call.own[*at]);
            let arguments = (arguments.iter())
                .flat_map(|a| self.write(generic, std::slice::from_ref(a), &call.own))
                .collect();
            let one = (n, name.clone(), arguments);
            let known = self.implemented.iter().position(|x| *x == one);
            out.push(known.unwrap_or_else(|| {
                self.implemented.push(one);
                self.implemented.len() - 1
            }));
        }
        out
    }

    fn new(program: &Program) -> Result<Self> {
        let layouts = proverb_codegen::native_layout::layouts(program);
        Ok(Self {
            layouts: layouts.map_err(|e| Failure::new(902, e, ""))?,
            found: BTreeMap::new(),
            implemented: vec![],
            copies: BTreeSet::new(),
        })
    }

    fn number(&mut self, t: &RustType) -> usize {
        if let Some((n, _)) = self.found.get(&t.name) {
            return *n;
        }
        let n = self.found.len();
        let layout = &self.layouts[t.ty.0];
        let (size, align) = (layout.size, layout.align);
        let mut text = format!("// {}\n", t.name.replace('\n', " "));
        let bytes = format!("[MaybeUninit<u8>; {size}]");
        let held = match t.cell {
            true => format!("UnsafeCell<{bytes}>"),
            false => bytes,
        };
        let copies = t.copy && !t.cell;
        if copies {
            text += "#[derive(Copy)]\n";
        }
        writeln!(
            text,
            "#[repr(C, align({align}))]\npub struct Own{n}({held});"
        )
        .unwrap();
        // Proverb asks for what Rust's bounds ask for (`rust.generic.bounds`)
        writeln!(
            text,
            "unsafe impl Send for Own{n} {{}}\nunsafe impl Sync for Own{n} {{}}"
        )
        .unwrap();
        if !copies {
            write!(
                text,
                "static DROP{n}: AtomicPtr<u8> = AtomicPtr::new(std::ptr::null_mut());
impl Drop for Own{n} {{
    fn drop(&mut self) {{
        let f = DROP{n}.load(Relaxed);
        if !f.is_null() {{
            let f: extern \"C\" fn(*mut u8) = unsafe {{ std::mem::transmute(f) }};
            f((self as *mut Self).cast());
        }}
    }}
}}
"
            )
            .unwrap();
        }
        self.found.insert(t.name.clone(), (n, text));
        if copies {
            self.copies.insert(n);
        }
        n
    }

    /// Type arguments as Rust writes them.
    fn write(&mut self, generic: &Generic, of: &[RustArgument], own: &[RustType]) -> Vec<String> {
        let one = |a: &RustArgument| match a {
            RustArgument::Same(name) => name.clone(),
            RustArgument::Own(i) => format!("Own{}", self.number(&own[*i])),
            RustArgument::Rust(name, inside) => {
                let inside = self.write(generic, inside, own).join(", ");
                generic.named(name, &inside)
            }
        };
        of.iter().map(one).collect()
    }

    /// The types, with what they implement. Without `runs`, only their sizes
    /// matter.
    fn text(&self, generic: &Generic, runs: bool) -> String {
        let mut all: Vec<_> = self.found.values().collect();
        all.sort();
        let mut out: String = all.into_iter().map(|(_, text)| &**text).collect();
        let mut clones = BTreeSet::new();
        for (i, (n, name, arguments)) in self.implemented.iter().enumerate() {
            let Some(of) = generic.traits.get(name) else {
                continue;
            };
            if of.path == "std::clone::Clone" {
                clones.insert(*n);
            }
            for (function, _) in generic.rust.traits[name].iter().filter(|_| runs) {
                let function = last(function);
                writeln!(
                    out,
                    "static USES{i}_{function}: AtomicPtr<u8> = AtomicPtr::new(std::ptr::null_mut());"
                )
                .unwrap();
            }
            let uses = format!("USES{i}");
            if let Some(call) = &of.call {
                let text = call.implementation(*n, arguments, &of.members, runs);
                out += &text.replace("USES@", &uses);
                continue;
            }
            let mut members = String::new();
            for member in of.members.split('\u{3}') {
                let Some((header, body)) = member.split_once('\u{2}') else {
                    continue;
                };
                let body = if runs { body } else { "loop {}" };
                writeln!(members, "    {} {{ {body} }}", header.trim()).unwrap();
            }
            let members = members.replace("USES@", &uses);
            writeln!(out, "impl {} for Own{n} {{\n{members}}}", of.path).unwrap();
        }
        for n in self.copies.difference(&clones) {
            writeln!(
                out,
                "impl Clone for Own{n} {{ fn clone(&self) -> Self {{ *self }} }}"
            )
            .unwrap();
        }
        out
    }
}

impl Generic {
    /// A Rust type at these type arguments.
    fn named(&self, name: &str, arguments: &str) -> String {
        let (path, lifetimes) = &self.types[name];
        match arguments.is_empty() {
            true if path == "picked" => lifetimes.clone(),
            true => path.clone(),
            false => format!("{path}<{lifetimes}{arguments}>"),
        }
    }

    /// With the name that the bridge's package has in a program.
    fn within(&self, package: &str) -> Self {
        let path = |path: &String| path.replacen("rust::", &format!("{package}::"), 1);
        let all = |paths: &BTreeSet<String>| paths.iter().map(path).collect();
        Self {
            rust: Rust {
                names: self.rust.names.clone(),
                functions: (self.rust.functions.iter())
                    .map(|(name, count)| (path(name), *count))
                    .collect(),
                types: all(&self.rust.types),
                rooms: all(&self.rust.rooms),
                traits: (self.rust.traits.iter())
                    .map(|(name, uses)| {
                        let uses = uses.iter().map(|(name, count)| (path(name), *count));
                        (path(name), uses.collect())
                    })
                    .collect(),
                ..Rust::default()
            },
            traits: (self.traits.iter())
                .map(|(name, of)| (path(name), of.clone()))
                .collect(),
            lent: self.lent.clone(),
            roots: self.roots.clone(),
            types: self
                .types
                .iter()
                .map(|(k, v)| (path(k), v.clone()))
                .collect(),
        }
    }

    /// A C function for each instance that the program uses.
    fn instances(&self, program: &Program) -> Result<String> {
        let mut own = Own::new(program)?;
        let mut calls: Vec<_> = program.rust_calls.iter().collect();
        // an error names a function of Rust sooner than one of the bridge
        calls.sort_by_key(|(_, call)| (!call.function.starts_with("rs"), &call.symbol));
        let mut functions = String::new();
        // for each type that Rust chooses, what Proverb calls with it
        let mut tables: BTreeMap<&str, (bool, Vec<String>)> = BTreeMap::new();
        for (&slot, call) in calls {
            let chosen = match self.chosen(call) {
                Err(_) if unused(program, slot) => {
                    let (name, all) = (&call.symbol, vec!["_: *mut u8"; call.parameters]);
                    let all = all.join(", ");
                    writeln!(
                        functions,
                        "#[unsafe(no_mangle)]\npub unsafe extern \"C\" fn {name}({all}) {{ std::process::abort() }}"
                    )
                    .unwrap();
                    continue;
                }
                chosen => chosen?,
            };
            let implemented = own.implements(self, call);
            let arguments = own.write(self, &call.arguments, &call.own);
            let uses: Vec<_> = (call.implemented.iter().zip(implemented))
                .flat_map(|((_, name, _), i)| self.rust.traits[name].iter().map(move |f| (i, &f.0)))
                .collect();
            let first = call.parameters - call.own.len() - uses.len();
            let all: Vec<_> = (0..call.parameters)
                .map(|i| format!("p{i}: *mut u8"))
                .collect();
            let given: Vec<_> = (0..first).map(|i| format!("p{i}")).collect();
            let drops = call
                .own
                .iter()
                .enumerate()
                .filter(|(_, t)| !t.copy || t.cell);
            let drops: String = drops
                .map(|(i, t)| {
                    let (n, p) = (own.number(t), first + i);
                    format!("    if !p{p}.is_null() {{ DROP{n}.store(*p{p}.cast::<*mut u8>(), Relaxed) }}\n")
                })
                .collect();
            let uses: String = uses
                .iter()
                .enumerate()
                .map(|(i, (n, f))| {
                    let p = first + call.own.len() + i;
                    let f = last(f);
                    format!("    USES{n}_{f}.store(*p{p}.cast::<*mut u8>(), Relaxed);\n")
                })
                .collect();
            let function = self.function(call, &arguments, chosen.as_ref());
            let function = match chosen {
                None => function,
                // nothing is there, so no value of its type is needed
                Some(chosen) if chosen.at.is_none() => function,
                Some(Places { of, at, owns }) => {
                    let table = tables.entry(of).or_default();
                    table.1.push(function);
                    table.0 |= owns;
                    let types = vec!["*mut u8"; given.len()].join(", ");
                    // the first is where the result goes
                    format!(
                        "std::mem::transmute::<_, unsafe fn({types})>((*(*p{}.cast::<Chosen>()).all.add({})).0)",
                        at.unwrap_or_default() + 1,
                        table.1.len() - 1
                    )
                }
            };
            write!(
                functions,
                "#[unsafe(no_mangle)]
pub unsafe extern \"C\" fn {}({}) {{ unsafe {{
{drops}{uses}    {function}({})
}} }}
",
                call.symbol,
                all.join(", "),
                given.join(", "),
            )
            .unwrap();
        }
        let chosen = (own.implemented.iter()).filter_map(|(_, name, _)| self.traits.get(name));
        for of in chosen.flat_map(|of| &of.picked) {
            tables.entry(of).or_default();
        }
        for (of, (owns, all)) in &tables {
            let path = (self.roots.values()).find(|(root, _)| root == of);
            let path = path.map_or("", |(_, path)| path);
            let all: String = (all.iter())
                .map(|f| format!("Entry({f} as *const ()), "))
                .collect();
            writeln!(
                functions,
                "struct Table_{of}<P>(std::marker::PhantomData<P>);
impl<P: {path}> Table_{of}<P> {{ const ALL: &'static [Entry] = &[{all}]; const OWNED: bool = {owns}; }}
impl<P: {path}> Mode for Table_{of}<P> {{
    type Of<T> = Chosen;
    fn put<T>(x: T) -> Chosen {{ Chosen {{ at: boxed(x), all: Self::ALL.as_ptr() }} }}
    unsafe fn take<T>(x: Chosen) -> T {{ unsafe {{ unboxed(x.at) }} }}
    unsafe fn at<T>(p: *mut u8) -> *mut T {{ unsafe {{ (*p.cast::<Chosen>()).at.cast() }} }}
}}"
            )
            .unwrap();
        }
        // a size that rustc gave is checked where it is used
        for (i, room) in program.rust_rooms.iter().enumerate() {
            let arguments = own.write(self, &room.arguments, &room.own).join(", ");
            let (size, align) = (room.size, room.align);
            let of = self.named(&room.name, &arguments);
            writeln!(
                functions,
                "type Room{i} = {of};\nconst _: () = assert!(size_of::<Room{i}>() == {size} && align_of::<Room{i}>() == {align});"
            )
            .unwrap();
        }
        Ok(format!("{MADE}{CHOSEN}{}{functions}", own.text(self, true)))
    }

    /// For a function that is called with types that Rust chose, which are one
    /// and those that belong to it: where its table is.
    fn chosen(&self, call: &RustCall) -> Result<Option<Places<'_>>> {
        let Some(places) = self.lent.get(&call.function) else {
            return match call.arguments.iter().any(|a| self.stands(a)) {
                true => Err(only_lent(&call.function)),
                false => Ok(None),
            };
        };
        let mut found: Option<Places<'_>> = None;
        // what follows the function's own type arguments says what belongs to them
        for (one, places) in call.arguments.iter().zip(places) {
            if !self.stands(one) {
                continue;
            }
            let of = (self.picked(one)).filter(|_| places != "x");
            let Some((of, itself)) = of else {
                return Err(only_lent(&call.function));
            };
            let now = found.get_or_insert(Places {
                of,
                at: None,
                owns: false,
            });
            if now.of != of {
                return Err(only_lent(&call.function));
            }
            for place in places.split('+') {
                now.owns |= itself && place.ends_with(['v', 'r']);
                let at = place.trim_end_matches('v').parse().ok();
                now.at = now.at.or(at);
            }
        }
        // these have a place where there is no value, so no record to read
        let empty = ["nothing", "forget"].contains(&&*call.function);
        match &found {
            // `S::new()`, for which nothing says yet which type it is
            Some(found) if found.at.is_none() && !empty => Err(only_lent(&call.function)),
            _ => Ok(found),
        }
    }

    /// The instance of a generic function, for types that are written so.
    fn function(&self, call: &RustCall, arguments: &[String], chosen: Option<&Places>) -> String {
        let name = &call.function;
        let Some(places) = self.lent.get(name) else {
            return format!("super::generic_{name}::<{}>", arguments.join(", "));
        };
        let own = match places[..] == [""] {
            true => 0,
            false => places.len(),
        };
        if chosen.is_some_and(|chosen| chosen.at.is_none()) {
            return format!("super::generic_{name}::<Chosen, Plain>");
        }
        let modes = call.arguments.iter().take(own).map(|one| match chosen {
            Some(chosen) if self.stands(one) => format!("Table_{}<P>", chosen.of),
            _ => "Plain".into(),
        });
        let all: Vec<_> = (arguments.iter().take(own).cloned()).chain(modes).collect();
        format!("super::generic_{name}::<{}>", all.join(", "))
    }

    /// Whether it has a type in it that stands for one that Rust chose.
    fn stands(&self, argument: &RustArgument) -> bool {
        match argument {
            RustArgument::Rust(_, inside) => {
                self.picked(argument).is_some() || inside.iter().any(|a| self.stands(a))
            }
            _ => false,
        }
    }

    /// For a type argument that stands for the type that Rust chose, or for one
    /// that belongs to it (`rust.generic.picked`): the trait for which that was
    /// chosen, and whether it is that type itself.
    fn picked(&self, argument: &RustArgument) -> Option<(&str, bool)> {
        match argument {
            RustArgument::Rust(name, _) => {
                let name = last(name);
                let (root, _) = self.roots.get(name)?;
                Some((root, name.strip_prefix("Pick_") == Some(root)))
            }
            _ => None,
        }
    }
}

/// Where a call has values of types that Rust chose.
struct Places<'a> {
    /// The trait for which the type was chosen.
    of: &'a str,
    /// The first of these values.
    at: Option<usize>,
    /// The program owns one afterwards, or did before.
    owns: bool,
}

/// What Rust chose a type for is known by its address, and has no size here.
/// Whether nothing can call this function with the types that Rust chose: a
/// stand-in has each member of its traits, and the compiler lowers every
/// function without type parameters.
fn unused(program: &Program, slot: usize) -> bool {
    let package = |i: usize| program.functions[i].name.split("::").next();
    let (mut seen, mut next) = (BTreeSet::new(), vec![slot]);
    while let Some(of) = next.pop() {
        if !seen.insert(of) {
            continue;
        }
        let kept = (program.statics.iter().flat_map(|s| &s.init))
            .any(|o| matches!(o, Operand::Function(i) | Operand::ForeignFn(i) if *i == of));
        // what the bridge itself declares runs only where something calls it
        if kept || package(of) != package(slot) {
            return false;
        }
        for (i, f) in program.functions.iter().enumerate() {
            proverb_codegen::references(f, |to| match to {
                Reference::Function(to) | Reference::ForeignFn(to) if to == of => next.push(i),
                _ => {}
            });
        }
    }
    true
}

fn only_lent(name: &str) -> Failure {
    // `rs12_insert`, as the bridge calls it
    let name = match name.split_once('_') {
        Some((number, rest)) if number.starts_with("rs") => rest,
        _ => name,
    };
    Failure::new(
        903,
        format!("`{name}` is used with a type that Rust chose, which can't cross there"),
        "A Rust function can only borrow such a value, and only one type of a call can be chosen \
         by Rust. It is the type parameter of a method that the program implements for a Rust trait.",
    )
}

/// The last part of a path.
fn last(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or(path)
}

const CHOSEN: &str = "use super::*;
";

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
    fn text(&self, tokio: &BTreeSet<String>) -> String {
        let mut out = String::new();
        let lines = [
            ("use", self.paths.keys().collect::<Vec<_>>()),
            ("maybe", self.maybe.iter().collect()),
            ("call", self.called.iter().collect()),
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
            if path.len() > 1 && path != ["prelude", "Rust"] {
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
    fn the_prelude_is_proverbs_and_std_is_rusts() {
        let used = read(
            "use rust::prelude::Rust; use rust::std as rstd; use rust::std::vec::Vec; fn f() needs(&rust::prelude::Rust) { rstd::mem::drop(3); }",
        );
        let asks = used.text(&BTreeSet::new());
        assert!(!asks.contains("use prelude::Rust"), "{asks}");
        assert!(asks.contains("use std::vec::Vec"), "{asks}");
        assert!(asks.contains("maybe std::mem::drop"), "{asks}");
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
