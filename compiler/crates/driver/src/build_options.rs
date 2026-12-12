use std::path::PathBuf;

pub const HELP: &str = "\
usage: proverb build [<path>..] [options]
       proverb check [<path>..] [options]
       proverb run [<path>..] [options]

Aliases: b = build, c = check, r = run.

A <path> to a .prvb file is a single-file package: its manifest is the
file's `---proverb` frontmatter, and its lock and build output are kept in
the per-user cache (PROVERB_CACHE_DIR, or the platform's cache directory).

Results of checking each item are kept in target/ within a size budget:
PROVERB_CACHE_BUDGET (bytes, or with a K, M or G suffix; default 2G).
Over it, the least recently used results are removed.

  --profile dev|release       optimization profile (default: dev)
  --backend cranelift|llvm|c   Linux x86-64: dev uses Cranelift, release LLVM O3;
                              other hosts default to C
  --emit <kind>               exe (default), obj, c, header, clif, or llvm-ir;
                              all except exe are libraries with no host launcher
  -o, --output <path>          output file (default: target/<profile>/<name>[suffix])
  --core                      read core JSON instead of source (explicit file required)
  --loose                     read explicitly selected legacy source directories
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
  --pointer-width 32|64       selected target pointer width (default: host)
  --endian little|big          selected target byte order (default: host)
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
    Header,
    Clif,
    LlvmIr,
}
impl Emit {
    pub fn suffix(self) -> &'static str {
        match self {
            Self::Exe => "",
            Self::Object => ".o",
            Self::C => ".c",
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
            Self::Header => "header",
            Self::Clif => "clif",
            Self::LlvmIr => "llvm-ir",
        }
    }
}
#[derive(Clone)]
pub struct Options {
    pub mode: Mode,
    pub target: proverb_target::Target,
    pub target_given: bool,
    pub paths: Vec<PathBuf>,
    pub default_source_path: bool,
    pub loose: bool,
    pub manifest: Option<PathBuf>,
    pub locked: bool,
    pub offline: bool,
    pub refresh_sources: bool,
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
    pub backend: Backend,
    pub emit: Emit,
    pub emit_given: bool,
    pub output: Option<PathBuf>,
    /// Where default artifacts go; `target` in the working directory when unset.
    pub output_root: Option<PathBuf>,
    pub core: bool,
    /// Compile through the chapter 13 path (typed trees, chapter 13 Core,
    /// its erasure) instead of the old one. A developer flag until that
    /// path covers the corpus.
    pub chapter13: bool,
    /// `run --chapter13 --evaluate`: the compiler runs `main` itself
    /// (`proverb-eval`) in place of building and running an executable.
    pub evaluate: bool,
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
}
impl Options {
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
            target: proverb_target::Target::host(),
            target_given: false,
            paths: vec![],
            default_source_path: false,
            loose: false,
            manifest: None,
            locked: false,
            offline: false,
            refresh_sources: false,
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
            backend: Backend::C,
            emit: Emit::Exe,
            emit_given: false,
            output: None,
            output_root: None,
            core: false,
            chapter13: false,
            evaluate: false,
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
        };
        let mut backend = None;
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

                "--pointer-width" => {
                    result.target_given = true;
                    result.target.pointer_width = value()?
                        .parse()
                        .ok()
                        .and_then(proverb_target::PointerWidth::from_bits)
                        .ok_or("--pointer-width needs 32 or 64")?;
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
                        "header" => Emit::Header,
                        "clif" => Emit::Clif,
                        "llvm-ir" => Emit::LlvmIr,
                        s => {
                            return Err(format!(
                                "unknown artifact {s:?}; use exe, obj, c, header, clif, or llvm-ir"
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
                "--chapter13" => result.chapter13 = true,
                "--evaluate" => result.evaluate = true,
                "--loose" => result.loose = true,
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
        if result.lib && result.bin.is_some() {
            return Err("select --lib or --bin, not both".into());
        }
        if result.workspace && !result.packages.is_empty() {
            return Err("select packages with --workspace or --package".into());
        }
        if result.manifest.is_some() && (!result.paths.is_empty() || result.loose) {
            return Err("--manifest-path cannot be combined with loose source paths".into());
        }
        if result.toolchain.is_some() {
            if mode == Mode::Check || result.core || result.loose || result.standard.is_some() {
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
            && (result.loose
                || result.manifest.is_some()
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
        if result.chapter13 && (result.core || result.types) {
            return Err(
                "--chapter13 compiles source and cannot be combined with --core or --types".into(),
            );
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
        if result.evaluate {
            if mode != Mode::Run || !result.chapter13 {
                return Err("--evaluate belongs to run --chapter13".into());
            }
            if backend.is_some() {
                return Err(
                    "--evaluate runs the program in the compiler and cannot be combined with --backend"
                        .into(),
                );
            }
            if !result.release {
                return Err(
                    "--evaluate runs the program as a release build compiles it; add --profile release"
                        .into(),
                );
            }
        }
        if mode != Mode::Check && (result.executable_check || result.types) {
            return Err("--executable and --types belong to check".into());
        }
        result.backend = backend.unwrap_or(match result.emit {
            Emit::C | Emit::Header => Backend::C,
            Emit::Clif => Backend::Cranelift,
            Emit::LlvmIr => Backend::Llvm,
            _ if result.release && cfg!(all(target_os = "linux", target_arch = "x86_64")) => {
                Backend::Llvm
            }
            _ if !result.release && cfg!(all(target_os = "linux", target_arch = "x86_64")) => {
                Backend::Cranelift
            }
            _ => Backend::C,
        });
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
    pub fn profile(&self) -> &'static str {
        if self.release { "release" } else { "dev" }
    }
    /// How generic functions are compiled: through shared bodies in dev
    /// builds, specialized in release builds (owner default, 2026-12-09).
    pub fn specialization(&self) -> proverb_erase::chapter13::Specialization {
        use proverb_erase::chapter13::Specialization;
        if self.release {
            Specialization::AlwaysSpecialize
        } else {
            Specialization::AlwaysShare
        }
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
