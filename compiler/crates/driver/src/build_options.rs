use proverb_codegen::c_call::Convention;
use std::path::PathBuf;

pub const HELP: &str = "\
usage: proverb build [<path>..] [options]
       proverb check [<path>..] [options]
       proverb run [<path>..] [options]

Aliases: b = build, c = check, r = run.

A <path> to a .prvb file is a single-file package: its manifest is the
file's `---proverb` frontmatter, and its lock and build output are kept in
the per-user cache (PROVERB_CACHE_DIR, or the platform's cache directory).

Results are also kept in target/ for later, within a size budget:
PROVERB_CACHE_BUDGET (bytes, or with a K, M or G suffix; default 2G).
Over it, the least recently used ones are removed.

  --profile dev|release       optimization profile (default: dev)
  --cache | --no-cache        go on from what earlier commands left in memory and in
                              target/, or do everything again but the standard library
                              (default: --cache for dev, --no-cache for release)
  --jit | --aot               run: compile into memory, or write an executable first
                              (default: --jit for dev on Linux x86-64, else --aot)
  --backend cranelift|llvm|c   dev uses Cranelift, release LLVM O3, on Linux on
                              x86-64 and 64-bit ARM and on macOS on Apple silicon;
                              other hosts default to C
  --target-cpu <cpu>          processors an LLVM build may run on: x86-64, x86-64-v2,
                              x86-64-v3, x86-64-v4, generic (64-bit ARM), apple-m1, or
                              native (this one); the default is the oldest that the
                              system runs on; also sets cfg(target_feature = ..), so
                              check takes it
  --emit <kind>               exe (default), obj, c, rust, header, clif, or llvm-ir;
                              all except exe are libraries with no host launcher
  -o, --output <path>          output path (default: target/<profile>/<name>[suffix])
                              --emit rust writes a checked Cargo workspace
                              --emit c writes a directory; a .c path writes one file
  --core                      read core JSON instead of source (explicit file required)
  --manifest-path <path>      select an exact Proverb.toml or .prvb file
  --locked                    require an existing, sufficient Proverb.lock
  --offline                   resolve and build from available local sources
  --frozen                    combine --locked and --offline
  --toolchain <name>          select a pinned Linux C toolchain for build or run
  -p, --package <name>         select a workspace package (repeatable)
  --workspace                 select every workspace package
  --lib / --bin <name>         select a manifest crate target
  --cfg <option>              select a declared exact flag/value
  --features <names>          enable package features (comma or space separated)
  --no-default-features       opt out of the root package's default features
  --std <directory>           replace the built-in standard library
  --target <triple>           target as rustc names it, e.g. aarch64-unknown-linux-gnu
                              (default: host): `cfg` facts, pointer width, byte order
                              and C types; other targets can be checked, or built with
                              --emit c or a C compiler for them in CC
  --pointer-width 32|64       selected target pointer width, with a pointer-sized C long
  --endian little|big          selected target byte order
  --threads <N>               worker count; 0 uses available cores (default: 0)
  --executable                check the executable entry as well (`check` only)
  --types                     print local types while checking source
  --timings                   print compiler stage timings to stderr
  --timings-json <path>        write a machine-readable compiler timing report
  --trust-report <path>        write assumptions from admitted Core as JSON
  --json                      render compiler diagnostics as JSON
  --deny-warnings             fail the build when the source has warnings
  --verify-incremental        check every reused result against a fresh one
  -h, --help                  show this help

With no source path, search from the current directory for Proverb.toml.
`check` checks source through elaboration, core and runtime IR, without codegen
or linking. `typecheck` retains the earlier source name/type-only command.
`run` builds an executable and returns its process status; program arguments
are not supported yet. CC names a C compiler/linker-driver executable.
";
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Build,
    Check,
    Run,
    /// Checks targets as `Check` does, and builds those with tests.
    Test,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Backend {
    C,
    Cranelift,
    Llvm,
}
impl Backend {
    pub fn name(self) -> &'static str {
        match self {
            Self::C => "c",
            Self::Cranelift => "cranelift",
            Self::Llvm => "llvm",
        }
    }
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Emit {
    Exe,
    Object,
    C,
    Rust,
    Header,
    Clif,
    LlvmIr,
}
impl Emit {
    pub fn suffix(self) -> &'static str {
        match self {
            Self::Exe => "",
            Self::Object => ".o",
            Self::C => "-c",
            Self::Rust => "-rust",
            Self::Header => ".h",
            Self::Clif => ".clif",
            Self::LlvmIr => ".ll",
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            Self::Exe => "exe",
            Self::Object => "obj",
            Self::C => "c",
            Self::Rust => "rust",
            Self::Header => "header",
            Self::Clif => "clif",
            Self::LlvmIr => "llvm-ir",
        }
    }
}
#[derive(Clone)]
pub struct Options {
    pub mode: Mode,
    /// The target `--target` names, by default this machine.
    pub platform: proverb_target::Platform,
    /// What the compiler assumes of its data: the platform's, unless
    /// `--pointer-width` or `--endian` says otherwise.
    pub target: proverb_target::Target,
    pub target_given: bool,
    pub paths: Vec<PathBuf>,
    pub default_source_path: bool,
    pub manifest: Option<PathBuf>,
    pub locked: bool,
    pub offline: bool,
    pub refresh_sources: bool,
    /// Whether `proverb cargo update` just changed what Cargo locks.
    pub cargo_updated: bool,
    pub toolchain: Option<String>,
    pub packages: Vec<String>,
    pub workspace: bool,
    pub lib: bool,
    pub bin: Option<String>,
    pub integration: Option<String>,
    pub cfg: Vec<String>,
    pub features: Vec<String>,
    pub default_features: bool,
    pub test_build: bool,
    pub release: bool,
    /// Go on from what earlier commands left, and leave this one's results.
    pub cache: bool,
    /// Compile what this command runs into memory.
    pub jit: bool,
    pub backend: Backend,
    /// Only an LLVM build takes one; the default is every x86-64 processor.
    pub target_cpu: Option<proverb_backend_llvm::TargetCpu>,
    pub emit: Emit,
    pub emit_given: bool,
    pub output: Option<PathBuf>,
    /// Where default artifacts go; `target` in the working directory when unset.
    pub output_root: Option<PathBuf>,
    pub core: bool,
    pub standard: Option<PathBuf>,
    pub threads: usize,
    pub executable_check: bool,
    pub types: bool,
    pub timings: bool,
    pub timings_json: Option<PathBuf>,
    pub trust_report: Option<PathBuf>,
    pub json: bool,
    /// Warnings fail the build, for continuous integration (RFC 0050 W1).
    pub deny_warnings: bool,
    /// Every reused per-item result is computed again and compared
    /// (RFC 0056).
    pub verify_incremental: bool,
    /// Nobody asked yet: get ready for this command, and leave out what
    /// others would see of it.
    pub ahead: bool,
}
impl Options {
    /// Whether what earlier commands left is of no use.
    pub fn afresh(&self) -> bool {
        !self.cache
            || self.core
            || self.types
            || self.standard.is_some()
            || self.trust_report.is_some()
    }

    pub fn parse(mode: Mode, raw: &[String]) -> Result<Self, String> {
        let mut args = Vec::new();
        for a in raw {
            if a.starts_with("--")
                && let Some((name, value)) = a.split_once('=')
            {
                args.extend([name.to_string(), value.to_string()]);
            } else {
                args.push(a.clone());
            }
        }
        let mut result = Self {
            mode,
            platform: proverb_target::Platform::host(),
            target: proverb_target::Target::host(),
            target_given: false,
            paths: vec![],
            default_source_path: false,
            manifest: None,
            locked: false,
            offline: false,
            refresh_sources: false,
            cargo_updated: false,
            toolchain: None,
            packages: vec![],
            workspace: false,
            lib: false,
            bin: None,
            integration: None,
            cfg: vec![],
            features: vec![],
            default_features: true,
            test_build: false,
            release: false,
            cache: true,
            jit: false,
            backend: Backend::C,
            target_cpu: None,
            emit: Emit::Exe,
            emit_given: false,
            output: None,
            output_root: None,
            core: false,
            standard: None,
            threads: 0,
            executable_check: false,
            types: false,
            timings: false,
            timings_json: None,
            trust_report: None,
            json: false,
            deny_warnings: false,
            verify_incremental: false,
            ahead: false,
        };
        let (mut backend, mut cache, mut jit) = (None, None, None);
        let mut i = 0;
        while i < args.len() {
            let a = &args[i];
            let mut value = || -> Result<&str, String> {
                i += 1;
                args.get(i)
                    .map(String::as_str)
                    .ok_or_else(|| format!("{a} needs a value"))
            };
            match a.as_str() {
                "--locked" => result.locked = true,
                "--offline" => result.offline = true,
                "--frozen" => {
                    result.locked = true;
                    result.offline = true;
                }

                "--target" => {
                    result.target_given = true;
                    result.platform = proverb_target::Platform::from_triple(value()?)?;
                    result.target = result.platform.target();
                }
                "--pointer-width" => {
                    result.target_given = true;
                    let width = value()?
                        .parse()
                        .ok()
                        .and_then(proverb_target::PointerWidth::from_bits)
                        .ok_or("--pointer-width needs 32 or 64")?;
                    result.target = proverb_target::Target::new(width, result.target.endian);
                }
                "--endian" => {
                    result.target_given = true;
                    result.target.endian = match value()? {
                        "little" => proverb_target::Endian::Little,
                        "big" => proverb_target::Endian::Big,
                        _ => return Err("--endian needs little or big".into()),
                    };
                }
                "--profile" => {
                    result.release = match value()? {
                        "dev" => false,
                        "release" => true,
                        s => return Err(format!("unknown profile {s:?}; use dev or release")),
                    }
                }
                "--cache" => cache = Some(true),
                "--no-cache" => cache = Some(false),
                "--jit" => jit = Some(true),
                "--aot" => jit = Some(false),
                "--target-cpu" => result.target_cpu = Some(value()?.parse()?),
                "--backend" => {
                    backend = Some(match value()? {
                        "c" => Backend::C,
                        "cranelift" => Backend::Cranelift,
                        "llvm" => Backend::Llvm,
                        s => {
                            return Err(format!(
                                "unknown backend {s:?}; use c, cranelift, or llvm"
                            ));
                        }
                    })
                }
                "--emit" => {
                    result.emit = match value()? {
                        "exe" => Emit::Exe,
                        "obj" => Emit::Object,
                        "c" => Emit::C,
                        "rust" => Emit::Rust,
                        "header" => Emit::Header,
                        "clif" => Emit::Clif,
                        "llvm-ir" => Emit::LlvmIr,
                        s => {
                            return Err(format!(
                                "unknown artifact {s:?}; use exe, obj, c, rust, header, clif, or llvm-ir"
                            ));
                        }
                    };
                    result.emit_given = true;
                }
                "-o" | "--output" => result.output = Some(value()?.into()),
                "--std" => result.standard = Some(value()?.into()),
                "--manifest-path" => result.manifest = Some(value()?.into()),
                "--toolchain" => {
                    let name = value()?;
                    if name.is_empty() || result.toolchain.replace(name.into()).is_some() {
                        return Err("--toolchain needs one record name".into());
                    }
                }
                "-p" | "--package" => result.packages.push(value()?.into()),
                "--workspace" => result.workspace = true,
                "--lib" => result.lib = true,
                "--bin" => result.bin = Some(value()?.into()),
                "--cfg" => result.cfg.push(value()?.into()),
                "--features" => result.features.extend(
                    value()?
                        .split(|c: char| c == ',' || c.is_whitespace())
                        .filter(|name| !name.is_empty())
                        .map(str::to_owned),
                ),
                "--no-default-features" => result.default_features = false,
                "--threads" => {
                    result.threads = value()?
                        .parse()
                        .map_err(|_| "--threads needs a nonnegative integer")?
                }
                "--timings-json" => result.timings_json = Some(value()?.into()),
                "--trust-report" => result.trust_report = Some(value()?.into()),
                "--core" => result.core = true,
                "--executable" => result.executable_check = true,
                "--types" => result.types = true,
                "--timings" => result.timings = true,
                "--json" => result.json = true,
                "--deny-warnings" => result.deny_warnings = true,
                "--verify-incremental" => result.verify_incremental = true,
                "--" if mode == Mode::Run && !result.paths.is_empty() => {
                    return Err("program arguments after `--` are not supported yet".into());
                }
                "--" => {
                    result.paths.extend(args[i + 1..].iter().map(PathBuf::from));
                    break;
                }
                s if s.starts_with('-') => return Err(format!("unknown option {s:?}")),
                _ => result.paths.push(a.into()),
            }
            i += 1;
        }
        if result.emit == Emit::Rust
            && (mode != Mode::Build
                || backend.is_some()
                || result.core
                || result.standard.is_some()
                || result.toolchain.is_some()
                || result.target_cpu.is_some()
                || result.platform.triple() != proverb_target::Platform::host().triple()
                || result.target != proverb_target::Target::host())
        {
            return Err("--emit rust requires a host library build with the built-in standard library and no --backend, --core or --toolchain".into());
        }
        if result.lib && result.bin.is_some() {
            return Err("select --lib or --bin, not both".into());
        }
        if result.workspace && !result.packages.is_empty() {
            return Err("select packages with --workspace or --package".into());
        }
        if result.manifest.is_some() && !result.paths.is_empty() {
            return Err("--manifest-path cannot be combined with source paths".into());
        }
        if result.toolchain.is_some() {
            if mode == Mode::Check || result.core || result.standard.is_some() {
                return Err("--toolchain requires a manifest build or run with the built-in standard library".into());
            }
            if backend.is_some_and(|backend| backend != Backend::C)
                || matches!(result.emit, Emit::Clif | Emit::LlvmIr)
            {
                return Err("--toolchain currently supports only the C backend".into());
            }
            backend = Some(Backend::C);
        }
        if result.core
            && (result.manifest.is_some()
                || result.locked
                || result.offline
                || result.workspace
                || !result.packages.is_empty()
                || result.lib
                || result.bin.is_some()
                || !result.cfg.is_empty()
                || !result.features.is_empty()
                || !result.default_features)
        {
            return Err("package options cannot be combined with --core".into());
        }
        if result.paths.is_empty() {
            if result.core {
                return Err("--core requires an explicit JSON file path".into());
            }
            result.paths.push(".".into());
            result.default_source_path = true;
        }
        if result.core && result.target_given {
            return Err("core input already carries target assumptions; select the target when compiling source".into());
        }
        if result.core && (result.paths.len() != 1 || result.standard.is_some() || result.types) {
            return Err(
                "--core takes one JSON file and cannot be combined with --std or --types".into(),
            );
        }
        if mode != Mode::Build && (result.emit_given || result.output.is_some()) {
            return Err(
                "--emit and --output belong to build; run always builds an executable".into(),
            );
        }
        if mode != Mode::Check && (result.executable_check || result.types) {
            return Err("--executable and --types belong to check".into());
        }
        result.cache = cache.unwrap_or(!result.release);
        if jit.is_some() && !matches!(mode, Mode::Run | Mode::Test) {
            return Err(
                "--jit and --aot belong to run and test; build always writes a file".into(),
            );
        }
        // Compiling into memory takes the backend that is quickest to compile.
        let possible = cfg!(jit)
            && matches!(mode, Mode::Run | Mode::Test)
            && backend.is_none_or(|backend| backend == Backend::Cranelift);
        result.jit = match jit {
            Some(true) if !cfg!(jit) => {
                return Err("--jit needs Linux on x86-64 or ARM, or macOS on ARM".into());
            }
            Some(true) if !possible => {
                return Err(
                    "--jit compiles with Cranelift; leave out --backend and --toolchain".into(),
                );
            }
            Some(jit) => jit,
            None => possible && !result.release,
        };
        if result.jit {
            backend = Some(Backend::Cranelift);
        }
        result.backend = backend.unwrap_or(match result.emit {
            Emit::C | Emit::Header => Backend::C,
            Emit::Clif => Backend::Cranelift,
            Emit::LlvmIr => Backend::Llvm,
            _ if Convention::host().is_none() => Backend::C,
            _ if result.release => Backend::Llvm,
            _ => Backend::Cranelift,
        });
        if let Some(cpu) = result.target_cpu {
            let llvm = result.emit != Emit::Header && result.backend == Backend::Llvm;
            if mode != Mode::Check && !llvm {
                return Err("--target-cpu applies only when LLVM generates code; use it with --profile release or --backend llvm, or to check the code that such a build selects".into());
            }
            result.platform = result.platform.on_processor(cpu.name())?;
        }
        result.host_only(mode)?;
        if result.emit == Emit::C && result.backend != Backend::C {
            return Err("--emit c requires --backend c".into());
        }
        if result.emit == Emit::Clif && result.backend != Backend::Cranelift {
            return Err("--emit clif requires --backend cranelift".into());
        }
        if result.emit == Emit::LlvmIr && result.backend != Backend::Llvm {
            return Err("--emit llvm-ir requires --backend llvm".into());
        }
        if result.output.as_deref() == Some(std::path::Path::new("-")) {
            return Err("--output expects a file; use emit-c or emit-header for stdout".into());
        }
        Ok(result)
    }

    /// Only this machine can run what is built, and only a C compiler can
    /// build for another.
    fn host_only(&self, mode: Mode) -> Result<(), String> {
        let target = self.platform.triple();
        let host = proverb_target::Platform::host().triple();
        if target == host {
            return Ok(());
        }
        if mode == Mode::Run {
            return Err(format!(
                "a program for `{target}` cannot run here, on `{host}`; check it or build it instead"
            ));
        }
        if matches!(mode, Mode::Check | Mode::Test) || matches!(self.emit, Emit::C | Emit::Header) {
            return Ok(());
        }
        if self.backend != Backend::C {
            return Err(format!(
                "the {} backend makes code only for this machine, `{host}`; for `{target}` use --backend c with CC set to a C compiler for it, or --emit c",
                self.backend.name()
            ));
        }
        if std::env::var_os("CC").is_none() {
            return Err(format!(
                "building for `{target}` needs a C compiler for it: set CC to one, or use --emit c"
            ));
        }
        Ok(())
    }

    pub fn profile(&self) -> &'static str {
        if self.release { "release" } else { "dev" }
    }
    /// How generic functions are compiled: through shared bodies in dev
    /// builds, specialized in release builds (owner default, 2026-12-09).
    pub fn erasure(&self) -> proverb_erase::chapter13::Policy {
        use proverb_erase::chapter13::{Entries, Policy, Specialization};
        Policy {
            specialization: if self.release {
                Specialization::AlwaysSpecialize
            } else {
                Specialization::AlwaysShare
            },
            entries: Entries::Called,
        }
    }
    /// How often a function is checked: once in dev builds, while its proofs
    /// are found, and in release builds again with them written in (owner
    /// decision, 2026-12-26).
    pub fn passes(&self) -> proverb_core::chapter13::check::Passes {
        use proverb_core::chapter13::check::Passes;
        if self.release {
            Passes::Two
        } else {
            Passes::One
        }
    }
    /// Whether nothing of this target is built.
    pub fn only_checks(&self) -> bool {
        matches!(self.mode, Mode::Check | Mode::Test) && !self.test_build
    }
    pub fn needs_entry(&self) -> bool {
        self.mode == Mode::Run
            || (self.mode == Mode::Build && self.emit == Emit::Exe)
            || self.executable_check
    }
    pub fn artifact(&self) -> PathBuf {
        self.output.clone().unwrap_or_else(|| {
            let path = &self.paths[0];
            let name = if path.is_dir() {
                path.file_name()
            } else {
                path.file_stem()
            }
            .and_then(|n| n.to_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("app");
            self.output_root
                .clone()
                .unwrap_or_else(|| PathBuf::from("target"))
                .join(self.profile())
                .join(format!("{name}{}", self.emit.suffix()))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{Mode, Options};
    use proverb_core::chapter13::check::Passes;

    #[test]
    fn only_a_release_build_checks_a_function_again() {
        for (args, passes) in [
            (&[][..], Passes::One),
            (&["--profile", "dev"][..], Passes::One),
            (&["--profile", "release"][..], Passes::Two),
        ] {
            let args: Vec<String> = args.iter().map(|&a| a.into()).collect();
            let options = Options::parse(Mode::Check, &args).unwrap();
            assert_eq!(options.passes(), passes, "{args:?}");
        }
    }
}
