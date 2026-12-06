use crate::{
    build_options::{Backend, Emit, HELP, Mode, Options},
    manifest::Resolution,
    package_graph::PackageGraph,
    pipeline::{self, Failure, Loaded, PackageInput, Result},
    timings::Timings,
    toolchain::Toolchain,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs,
    path::{Component, Path, PathBuf},
    process::{Command, ExitCode},
    sync::atomic::{AtomicUsize, Ordering},
};

pub(crate) fn backend_error(message: String) -> Failure {
    if message.starts_with("invalid runtime IR:") || message.starts_with("compiler bug:") {
        Failure::new(
            900,
            message,
            "This is a compiler bug. Include the input and diagnostic in a report.",
        )
    } else {
        Failure::new(
            901,
            message,
            "Check this backend's supported fragment and runtime bindings; use `proverb explain P0901`.",
        )
    }
}
pub(crate) struct LinkInputs<'a> {
    pub paths: &'a [PathBuf],
    pub emitted: Option<&'a BTreeMap<PathBuf, Vec<u8>>>,
}

impl LinkInputs<'_> {
    fn execute(
        &self,
        command: &mut Command,
        generation: Option<blake3::Hash>,
        mut sections: Option<crate::link_delta::SectionIndex>,
    ) -> std::io::Result<(std::process::Output, u64)> {
        use std::{io::Write, process::Stdio};
        let Some((base, emitted)) = generation.zip(self.emitted) else {
            return command.args(self.paths).output().map(|run| (run, 0));
        };
        let mut child = command
            .arg(if sections.is_some() {
                "--section-delta-v1"
            } else {
                "--object-delta-v1"
            })
            .args(self.paths)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let mut input = child.stdin.take().expect("piped linker input");
        std::thread::scope(|scope| {
            let writer = scope.spawn(move || -> std::io::Result<u64> {
                let mut reused = 0;
                input.write_all(base.as_bytes())?;
                for (i, path) in self.paths.iter().enumerate() {
                    if let Some(bytes) = emitted.get(path) {
                        input.write_all(&(i as u64).to_le_bytes())?;
                        input.write_all(&(bytes.len() as u64).to_le_bytes())?;
                        if let Some(index) = sections.as_mut() {
                            reused += index.write_object(&mut input, bytes)?;
                        } else {
                            input.write_all(bytes)?;
                        }
                    }
                }
                Ok(reused)
            });
            let run = child.wait_with_output();
            // A linker that rejected the optional stream can finish using
            // the original objects or report its own unsupported-input error.
            let reused = match writer.join().expect("linker input writer") {
                Ok(n) => n,
                Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => 0,
                Err(e) => return Err(e),
            };
            run.map(|output| (output, reused))
        })
    }
}

pub(crate) fn dev_linker() -> std::ffi::OsString {
    std::env::var_os("PROVERB_LINK").unwrap_or_else(|| "proverb-link".into())
}

// The optional standalone linker reports unsupported inputs with status 2.
// Keep the normal host command and original objects for the fallback path.
pub(crate) fn try_dev_link(
    entry: Option<&str>,
    inputs: LinkInputs<'_>,
    output: &Path,
    previous: &Path,
    cache: Option<&crate::cache::TargetCache>,
    audit: bool,
    timings: &mut Timings,
) -> Result<bool> {
    let program = dev_linker();
    let mut command = Command::new(&program);
    let apple = cfg!(all(target_os = "macos", target_arch = "aarch64"));
    if apple {
        command.args(["--target", "aarch64-apple-darwin"]);
    }
    let addressed = cache.is_some_and(|c| inputs.paths.iter().all(|p| c.is_module_blob(p)));
    if addressed {
        command.arg("--content-addressed");
    }
    if audit {
        command.arg("--audit");
    }
    if let Some(cache) = cache {
        command.arg("--cache-dir").arg(cache.linked_modules());
    }
    if let Some(entry) = entry {
        command.arg("--entry").arg(entry);
    } else if apple {
        command.args(["--entry", "_main"]);
    } else {
        command.arg("--proverb-main");
    }
    let started = std::time::Instant::now();
    command
        .arg("--previous")
        .arg(previous)
        .arg("-o")
        .arg(output);
    let (generation, sections) = if addressed && inputs.emitted.is_some_and(|e| !e.is_empty()) {
        fs::File::open(previous)
            .ok()
            .and_then(|mut file| {
                let base = blake3::Hasher::new()
                    .update_reader(&mut file)
                    .ok()?
                    .finalize();
                let sections = cache.and_then(|c| {
                    crate::link_delta::SectionIndex::load(c.linked_modules(), &base, file)
                });
                Some((Some(base), sections))
            })
            .unwrap_or_default()
    } else {
        (None, None)
    };
    let input_preparation_ms = started.elapsed().as_secs_f64() * 1000.0;
    let result = inputs.execute(&mut command, generation, sections);
    let reused_bytes = result.as_ref().map_or(0, |(_, n)| *n);
    let result = result.map(|(output, _)| output);
    let elapsed = started.elapsed().as_secs_f64() * 1000.0;
    let fallback = match result {
        Ok(run) if run.status.success() => None,
        Ok(run) if run.status.code() == Some(2) => {
            Some(String::from_utf8_lossy(&run.stderr).trim().to_owned())
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            Some("proverb-link is unavailable".into())
        }
        Err(e) => return Err(Failure::io(Path::new(&program), e)),
        Ok(run) => {
            return Err(backend_error(format!(
                "development linker failed ({}): {}",
                run.status,
                String::from_utf8_lossy(&run.stderr)
            )));
        }
    };
    if let Some(reason) = &fallback {
        eprintln!("dev linker fallback: {reason}");
    }
    let stage = if entry.is_some() {
        "test-native-link"
    } else {
        "dev-link"
    };
    timings
        .stages
        .push(serde_json::json!({"stage": stage, "ms": elapsed,
        "linker": if fallback.is_some() { "system" } else { "proverb" },
        "input_preparation_ms": input_preparation_ms,
        "delta_section_bytes_referenced": reused_bytes,
        "delta_objects_sent": generation.and_then(|_| inputs.emitted.map(|e| e.len())).unwrap_or(0),
        "fallback_reason": fallback}));
    Ok(fallback.is_none())
}

fn normalized(path: &Path) -> PathBuf {
    if let Ok(path) = path.canonicalize() {
        return path;
    }
    let absolute = if path.is_absolute() {
        path.to_owned()
    } else {
        std::env::current_dir().unwrap_or_default().join(path)
    };
    let mut out = PathBuf::new();
    for part in absolute.components() {
        match part {
            Component::ParentDir => {
                out.pop();
            }
            Component::CurDir => (),
            _ => out.push(part.as_os_str()),
        }
    }
    if let (Some(parent), Some(name)) = (out.parent(), out.file_name())
        && let Ok(parent) = parent.canonicalize()
    {
        return parent.join(name);
    }
    out
}
pub(crate) fn protect(path: &Path, inputs: &[PathBuf]) -> Result<()> {
    let target = normalized(path);
    if inputs.iter().any(|p| {
        normalized(p) == target
            || (p.is_dir()
                && target.starts_with(normalized(p))
                && target.extension().is_some_and(|e| e == "prvb"))
    }) {
        return Err(Failure::new(
            903,
            format!("output {} would overwrite an input", path.display()),
            "Choose a different output path.",
        ));
    }
    if path.is_dir() {
        return Err(Failure::new(
            903,
            format!("output {} is a directory", path.display()),
            "Choose an output file.",
        ));
    }
    Ok(())
}
pub(crate) struct Scratch {
    pub(crate) path: PathBuf,
}
impl Scratch {
    pub(crate) fn new(output: &Path) -> Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let parent = output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        fs::create_dir_all(parent).map_err(|e| Failure::io(parent, e))?;
        loop {
            let path = parent.join(format!(
                ".proverb-build-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self { path }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(e) => return Err(Failure::io(&path, e)),
            }
        }
    }
    pub(crate) fn write(&self, name: &str, bytes: impl AsRef<[u8]>) -> Result<PathBuf> {
        let path = self.path.join(name);
        fs::write(&path, bytes).map_err(|e| Failure::io(&path, e))?;
        Ok(path)
    }
}
pub(crate) fn tool(command: &mut Command, stage: &str) -> Result<()> {
    let output = command.output().map_err(|e| {
        Failure::new(
            903,
            format!("cannot start {stage}: {e}"),
            format!("Check the installed toolchain. Command: {command:?}"),
        )
    })?;
    if !output.status.success() {
        return Err(Failure::new(
            903,
            format!("{stage} failed ({})", output.status),
            format!(
                "Command: {command:?}\n{}",
                String::from_utf8_lossy(&output.stderr).trim()
            ),
        ));
    }
    if !output.stderr.is_empty() {
        eprint!("{}", String::from_utf8_lossy(&output.stderr));
    }
    Ok(())
}

fn cranelift_options(
    options: &Options,
    standalone: bool,
) -> proverb_backend_cranelift::NativeOptions {
    proverb_backend_cranelift::NativeOptions {
        skip_verifier: !options.verify_codegen
            && !options.release
            && std::env::var_os("CI").is_none(),
        optimize: options.release,
        runtime: if standalone {
            proverb_backend_cranelift::Runtime::LinuxExecutable
        } else {
            proverb_backend_cranelift::Runtime::Hosted
        },
        retain_ir: options.emit == Emit::Clif,
    }
}

fn link_development_executable(
    cache: Option<&crate::cache::TargetCache>,
    options: &Options,
    inputs: LinkInputs<'_>,
    output: &Path,
    scratch: &Scratch,
    timings: &mut Timings,
) -> Result<PathBuf> {
    let exe = scratch.path.join("program");
    let objects = inputs.paths;
    let supported = cfg!(all(target_os = "linux", target_arch = "x86_64"))
        || (cfg!(all(target_os = "macos", target_arch = "aarch64"))
            && std::env::var_os("MACOSX_DEPLOYMENT_TARGET").is_none());
    if supported
        && options.auto_dev_linker
        && try_dev_link(
            None,
            inputs,
            &exe,
            output,
            cache,
            options.verify_incremental,
            timings,
        )?
    {
        Ok(exe)
    } else {
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        let hosted_objects;
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        let objects = if options.auto_dev_linker {
            let shim = scratch.write(
                "dev-abort.o",
                include_bytes!(concat!(env!("OUT_DIR"), "/dev-abort.o")),
            )?;
            hosted_objects = objects.iter().cloned().chain([shim]).collect::<Vec<_>>();
            &hosted_objects
        } else {
            objects
        };
        crate::testing::artifacts::TestArtifacts::new(cache, false)
            .program(objects, scratch, timings)
    }
}

fn publish_artifact(artifact: &Path, output: &Path, timings: &mut Timings) -> Result<()> {
    // The previous artifact stays intact unless all compilation/linking
    // steps succeed. Both paths are on the destination filesystem.
    timings
        .measure("publish-artifact", || fs::rename(artifact, output))
        .map_err(|e| Failure::io(output, e))
}

fn finish_build(result: Result<()>, scratch: &Scratch, output: PathBuf) -> Result<Option<PathBuf>> {
    if let Err(mut failure) = result {
        failure.help.push_str(&format!(
            "\nBuild artifacts retained at {}",
            scratch.path.display()
        ));
        return Err(failure);
    }
    let _ = fs::remove_dir_all(&scratch.path);
    Ok(Some(output))
}

fn build(
    loaded: &Loaded,
    options: &Options,
    timings: &mut Timings,
    toolchain: Option<&Toolchain>,
) -> Result<Option<PathBuf>> {
    let specialized = if options.release && !loaded.program.generics.is_empty() {
        Some(
            timings
                .measure("generic-specialize", || {
                    proverb_core::generics::specialize::Specialized::new(&loaded.program)
                })
                .map_err(|error| {
                    loaded
                        .report_index_obligation(&error, options.json)
                        .or_else(|| loaded.report_missing_scalar(&error, options.json))
                        .unwrap_or_else(|| backend_error(error))
                })?,
        )
    } else {
        None
    };
    let runtime_source = specialized
        .as_ref()
        .map_or(&loaded.program, |p| p.program());
    let checked = loaded.checked(runtime_source, options.threads, options.verify_incremental, timings).map_err(|e| {
        if e.kind==proverb_erase::ErrorKind::Rejected {
            if let Some(failure) = loaded.report_index_obligation(&e.message, options.json)
                .or_else(|| loaded.report_missing_scalar(&e.message, options.json)) {
                return failure;
            }
            let mut failure = Failure::new(900,e.to_string(),"The checked-core boundary rejected this program. If it came from source, report this compiler bug with the saved core.");
            if !options.core {
                let path = PathBuf::from("target/proverb-bugs").join(format!("core-{}.json",std::process::id()));
                if fs::create_dir_all(path.parent().unwrap()).is_ok()
                    && serde_json::to_vec_pretty(&loaded.program).is_ok_and(|bytes|fs::write(&path,bytes).is_ok()) {
                    failure.help.push_str(&format!(" Saved core: {}",path.display()));
                }
            }
            failure
        } else { backend_error(e.to_string()) }
    })?;
    if let Some(path) = &options.trust_report {
        let program = &loaded.program;
        let admitted = |f: &proverb_core::FnDecl| {
            f.body.is_none() && (f.trusted.is_some() || f.linkage == proverb_core::Linkage::C)
        };
        let mut assumptions: Vec<_> = program
            .fns
            .iter()
            .filter(|f| admitted(f))
            .map(|f| serde_json::json!(f))
            .collect();
        let generic = |f: &proverb_core::GenericFnDecl| {
            let mut entry = serde_json::json!(f.definition);
            entry["type_parameters"] = serde_json::json!(f.parameters);
            entry["bounds"] = serde_json::json!(f.bounds);
            entry["equalities"] = serde_json::json!(f.equalities);
            entry
        };
        assumptions.extend(
            program
                .generics
                .functions
                .iter()
                .filter(|f| admitted(&f.definition))
                .map(generic),
        );
        assumptions.extend(program.generics.impls.iter().flat_map(|owner| {
            owner
                .members
                .iter()
                .filter(|f| admitted(&f.definition))
                .map(|f| {
                    let mut entry = generic(f);
                    entry["implementation"] = serde_json::json!(owner.name);
                    entry["implementation_parameters"] = serde_json::json!(owner.parameters);
                    entry["implementation_bounds"] = serde_json::json!(owner.bounds);
                    entry["trait_application"] = serde_json::json!(owner.application);
                    entry
                })
        }));
        let report = serde_json::json!({ "assumptions": assumptions });
        timings.measure("write-trust-report", || save_report(&report, path))?;
    }
    let entry_source = if options.needs_entry() {
        Some(timings.measure("entry-check", || proverb_codegen::EntrySource::new(&checked))
            .map_err(|e| Failure::new(902, e, "Use a defined, ordinary main returning unit or u32, with no arguments or caller obligations."))?)
    } else {
        None
    };
    let development = options.mode != Mode::Check
        && options.emit == Emit::Exe
        && options.backend == Backend::Cranelift
        && !options.release
        && toolchain.is_none();
    let standalone = development
        && options.auto_dev_linker
        && cfg!(all(target_os = "linux", target_arch = "x86_64"));
    let native = cranelift_options(options, standalone);
    let cached_list = loaded
        .cache
        .as_ref()
        .filter(|_| development)
        .zip(loaded.frontend_key)
        .and_then(|(cache, frontend)| {
            let isa = proverb_backend_cranelift::object_context(&native).ok()?;
            let key = cache.executable_objects_key(frontend, &isa);
            let objects =
                timings.lookup("native-object-list-read", || cache.executable_objects(key));
            Some((cache, key, objects))
        });
    if !options.verify_incremental
        && let Some((cache, _, Some(objects))) = &cached_list
    {
        let output = options.artifact();
        protect(&output, &loaded.inputs)?;
        let scratch = Scratch::new(&output)?;
        timings.reuse("native-object-list", 1, 0);
        timings.reuse("native-object", objects.len(), 0);
        let result = link_development_executable(
            Some(cache),
            options,
            LinkInputs {
                paths: objects,
                emitted: None,
            },
            &output,
            &scratch,
            timings,
        )
        .and_then(|artifact| publish_artifact(&artifact, &output, timings));
        return finish_build(result, &scratch, output);
    }
    let executable;
    let ordinary;
    let erase_stage = if runtime_source.generics.is_empty() {
        "erase"
    } else {
        "generic-dictionary+erase"
    };
    let (ir, entry) = if let Some(source) = entry_source {
        executable = timings
            .measure(erase_stage, || source.erase(options.threads))
            .map_err(backend_error)?;
        (executable.program(), Some(executable.entry()))
    } else {
        ordinary = timings
            .measure(erase_stage, || {
                proverb_erase::erase(&checked, options.threads)
            })
            .map_err(|e| backend_error(e.to_string()))?;
        (&ordinary, None)
    };
    if options.mode == Mode::Check {
        timings
            .measure("backend-prepare", || {
                proverb_codegen::Interface::new(ir, options.threads)
            })
            .map_err(backend_error)?;
        return Ok(None);
    }
    let output = options.artifact();
    protect(&output, &loaded.inputs)?;
    let scratch = Scratch::new(&output)?;
    let result = (|| -> Result<()> {
        let artifact = if options.emit == Emit::Header {
            let interface = timings
                .measure("backend-prepare", || {
                    proverb_codegen::Interface::new(ir, options.threads)
                })
                .map_err(backend_error)?;
            let header = timings
                .measure("emit-header", || {
                    proverb_backend_c::header_prepared(interface)
                })
                .map_err(backend_error)?;
            timings.measure("write-artifact", || scratch.write("program.h", header))?
        } else {
            let mut bindings = proverb_codegen::Options::model_memory();
            bindings.threads = options.threads;
            let prepared = timings
                .measure("backend-prepare", || {
                    proverb_codegen::Prepared::new(ir, &bindings)
                })
                .map_err(backend_error)?;
            let gcc = |flags: &[&str], input: &Path, output: &Path, stage| {
                let paths = if toolchain.is_some() {
                    [input.file_name().unwrap(), output.file_name().unwrap()]
                } else {
                    [input.as_os_str(), output.as_os_str()]
                };
                let args: Vec<_> = flags
                    .iter()
                    .map(OsStr::new)
                    .chain([paths[0], OsStr::new("-o"), paths[1]])
                    .collect();
                match toolchain {
                    Some(pin) => pin.gcc(&scratch.path, &args, stage),
                    None => {
                        let cc = std::env::var_os("CC").unwrap_or_else(|| "cc".into());
                        tool(Command::new(cc).args(args), stage)
                    }
                }
            };
            let pinned_exe = toolchain.is_some() && options.emit == Emit::Exe;
            let mut extra_objects = Vec::new();
            let mut emitted = BTreeMap::new();
            let object = match options.backend {
                Backend::C => {
                    let source = timings
                        .measure("codegen-c", || match entry {
                            Some(entry) => {
                                proverb_backend_c::emit_executable_prepared(&prepared, entry)
                            }
                            None => proverb_backend_c::emit_prepared(&prepared),
                        })
                        .map_err(backend_error)?;
                    let source =
                        timings.measure("write-c", || scratch.write("program.c", source))?;
                    if options.emit == Emit::C {
                        source
                    } else {
                        let optimize = if options.release { "-O2" } else { "-O0" };
                        if pinned_exe {
                            let executable = scratch.path.join("program");
                            timings.measure("c-compile-and-link", || {
                                gcc(
                                    &["-std=c11", optimize, "-fPIC"],
                                    &source,
                                    &executable,
                                    "C compilation and linking",
                                )
                            })?;
                            executable
                        } else {
                            let object = scratch.path.join("program.o");
                            timings.measure("c-compile", || {
                                gcc(
                                    &["-std=c11", optimize, "-fPIC", "-c"],
                                    &source,
                                    &object,
                                    "C compilation",
                                )
                            })?;
                            object
                        }
                    }
                }
                Backend::Llvm => {
                    let native = proverb_backend_llvm::NativeOptions {
                        optimize: options.release,
                        retain_ir: options.emit == Emit::LlvmIr,
                    };
                    let started = std::time::Instant::now();
                    let result = match entry {
                        Some(entry) => proverb_backend_llvm::emit_executable_prepared(
                            &prepared, &native, entry,
                        ),
                        None => proverb_backend_llvm::emit_prepared(&prepared, &native),
                    }
                    .map_err(|error| {
                        timings.add("codegen-llvm", started.elapsed().as_secs_f64() * 1000.0);
                        backend_error(error)
                    })?;
                    timings.add("codegen-llvm", result.lower_ms);
                    timings.add("llvm-verify", result.verify_ms);
                    timings.add("llvm-optimize", result.optimize_ms);
                    timings.add("llvm-object", result.object_ms);
                    timings.add("c-compile", 0.0);
                    timings.measure("write-artifact", || {
                        if options.emit == Emit::LlvmIr {
                            scratch.write("program.ll", result.ir.unwrap().into_bytes())
                        } else {
                            scratch.write("program.o", result.object)
                        }
                    })?
                }
                Backend::Cranelift => {
                    if options.emit == Emit::Exe && loaded.cache.is_some() {
                        let objects = cranelift_objects(
                            &prepared,
                            &native,
                            entry,
                            loaded,
                            &scratch,
                            NativeReplay {
                                verify: options.verify_incremental,
                                keep_emitted: options.auto_dev_linker
                                    && !options.release
                                    && !pinned_exe
                                    && output.is_file(),
                            },
                            timings,
                        )?;
                        if let Some((cache, key, remembered)) = &cached_list {
                            if let Some(paths) = remembered {
                                if paths != &objects.paths {
                                    return Err(backend_error("compiler bug: cached native object list disagrees with fresh code generation".into()));
                                }
                            } else {
                                timings.measure("native-object-list-write", || {
                                    cache.remember_executable_objects(
                                        *key,
                                        &objects.inputs,
                                        &objects.paths,
                                    )
                                });
                            }
                            timings.reuse("native-object-list", 0, 1);
                        }
                        emitted = objects.emitted;
                        let mut objects = objects.paths.into_iter();
                        let first = objects.next().expect("executable has an entry object");
                        extra_objects.extend(objects);
                        first
                    } else {
                        let bytes =
                            cranelift(&prepared, &native, entry, loaded.cache.as_ref(), timings)?;
                        let name = if native.retain_ir {
                            "program.clif"
                        } else {
                            "program.o"
                        };
                        timings.measure("write-artifact", || scratch.write(name, bytes))?
                    }
                }
            };
            if options.emit == Emit::Exe && !pinned_exe {
                let exe = scratch.path.join("program");
                let objects: Vec<_> = std::iter::once(object).chain(extra_objects).collect();
                if development && (standalone || loaded.cache.is_some()) {
                    link_development_executable(
                        loaded.cache.as_ref(),
                        options,
                        LinkInputs {
                            paths: &objects,
                            emitted: Some(&emitted),
                        },
                        &output,
                        &scratch,
                        timings,
                    )?
                } else {
                    timings.measure("link", || {
                        if objects.len() == 1 {
                            gcc(&[], &objects[0], &exe, "linking")
                        } else {
                            let cc = std::env::var_os("CC").unwrap_or_else(|| "cc".into());
                            tool(
                                Command::new(cc).args(&objects).arg("-o").arg(&exe),
                                "linking",
                            )
                        }
                    })?;
                    exe
                }
            } else {
                object
            }
        };
        publish_artifact(&artifact, &output, timings)
    })();
    finish_build(result, &scratch, output)
}
pub(crate) fn cranelift(
    prepared: &proverb_codegen::Prepared<'_>,
    native: &proverb_backend_cranelift::NativeOptions,
    entry: Option<proverb_codegen::Entry<'_>>,
    cache: Option<&crate::cache::TargetCache>,
    timings: &mut Timings,
) -> Result<Vec<u8>> {
    let cached_object = cache.filter(|_| !native.retain_ir).and_then(|cache| {
        let context = proverb_backend_cranelift::object_context(native).ok()?;
        let mut key = blake3::Hasher::new();
        crate::cache::encode(
            &mut key,
            &(context, entry.map(|e| e.function()), prepared.program()),
        );
        Some(cache.object(key.finalize()))
    });
    let previous = cached_object
        .as_ref()
        .and_then(|path| timings.lookup("native-object-cache-read", || crate::cache::read(path)));
    if let Some(bytes) = previous {
        timings.reuse("native-object", 1, 0);
        return Ok(bytes);
    }
    let started = std::time::Instant::now();
    let result = match (cache, entry) {
        (Some(cache), entry) => proverb_backend_cranelift::emit_cached(
            prepared,
            native,
            entry,
            &crate::cache::NativeStencils {
                cache,
                module: crate::cache::ArchiveModule::Local(usize::MAX),
            },
        ),
        (None, Some(entry)) => {
            proverb_backend_cranelift::emit_executable_prepared(prepared, native, entry)
        }
        (None, None) => proverb_backend_cranelift::emit_prepared(prepared, native),
    }
    .map_err(|error| {
        timings.add(
            "codegen-cranelift",
            started.elapsed().as_secs_f64() * 1000.0,
        );
        backend_error(error)
    })?;
    timings.add("codegen-cranelift", result.lower_compile_ms);
    timings.work("native-lower-work", result.lower_work_ms);
    timings.work("native-compile-work", result.compile_work_ms);
    timings.reuse(
        "native-functions",
        result.reused_functions,
        result.compiled_functions,
    );
    timings.add("native-object", result.object_ms);
    timings.add("c-compile", 0.0);
    if let Some(ir) = result.ir {
        return Ok(ir.into_bytes());
    }
    if let Some(path) = cached_object {
        timings.measure("native-object-cache-write", || {
            crate::cache::write(&path, &result.object)
        });
    }
    if let Some(cache) = cache {
        cache.publish_source_artifacts();
    }
    Ok(result.object)
}

pub(crate) struct NativeReplay {
    pub verify: bool,
    pub keep_emitted: bool,
}

pub(crate) struct NativeObjects {
    pub paths: Vec<PathBuf>,
    inputs: Vec<blake3::Hash>,
    pub emitted: BTreeMap<PathBuf, Vec<u8>>,
}

pub(crate) fn cranelift_objects(
    prepared: &proverb_codegen::Prepared<'_>,
    native: &proverb_backend_cranelift::NativeOptions,
    entry: Option<proverb_codegen::Entry<'_>>,
    loaded: &Loaded,
    scratch: &Scratch,
    replay: NativeReplay,
    timings: &mut Timings,
) -> Result<NativeObjects> {
    use crate::cache::{ArchiveModule, NativeStencils};
    use crate::native_inputs::{LayoutInputs, ObjectKey};
    let program = prepared.program();
    let by_name: BTreeMap<_, _> = loaded
        .locations
        .iter()
        .map(|location| (location.name.as_str(), location.file))
        .collect();
    let mut groups = BTreeMap::<usize, BTreeSet<usize>>::new();
    const GENERATED: usize = usize::MAX - 1;
    for (id, f) in program.functions.iter().enumerate() {
        if prepared.emits(id) {
            let module = by_name.get(f.name.as_str()).copied().unwrap_or(GENERATED);
            groups.entry(module).or_default().insert(id);
        }
    }
    let statics: Vec<_> = program
        .statics
        .iter()
        .enumerate()
        .filter(|(i, _)| prepared.emits_static(*i))
        .collect();
    if !statics.is_empty() || groups.is_empty() {
        groups.entry(GENERATED).or_default();
    }
    let backend =
        proverb_backend_cranelift::NativeProgram::new(prepared, native).map_err(backend_error)?;
    let isa = backend.object_context();
    let mut context = ObjectKey::default();
    // Internal symbol IDs and the layouts of imported functions and statics
    // are part of the object ABI. Other modules' bodies are independent.
    context.record(&(
        "module-object",
        isa,
        program.target,
        program
            .statics
            .iter()
            .enumerate()
            .map(|(i, s)| (s.ty, prepared.emits_static(i)))
            .collect::<Vec<_>>(),
    ));
    let layouts = LayoutInputs::new(program, &mut context);
    let mut signature = ObjectKey::default();
    let signatures: Vec<_> = program
        .functions
        .iter()
        .map(|f| {
            signature.record(&(
                &f.name,
                &f.linkage,
                f.result,
                f.body.is_some(),
                f.params
                    .iter()
                    .map(|p| (p.mode, f.locals[p.local.0].ty))
                    .collect::<Vec<_>>(),
            ));
            signature.finalize_reset()
        })
        .collect();
    context.record(&format!("{:?}", prepared.options().bindings));
    use rayon::prelude::*;
    let cache = loaded.cache.as_ref();
    let groups: Vec<_> = groups.into_iter().collect();
    let workers = match prepared.options().threads {
        0 => std::thread::available_parallelism().map_or(1, usize::from),
        n => n,
    }
    .min(program.functions.len().saturating_add(1))
    .max(1);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(workers)
        .build()
        .map_err(|e| backend_error(format!("creating native code generation workers: {e}")))?;
    let emit = |(module, functions): (usize, BTreeSet<usize>)| -> Result<_> {
        let mut timings = Timings::new();
        let module_id = if module == GENERATED {
            Some(*blake3::hash(b"Proverb generated runtime module v1").as_bytes())
        } else {
            loaded.module_ids.get(module).copied()
        };
        let part = proverb_backend_cranelift::ObjectPart {
            module_id,
            functions: &functions,
            defines_statics: module == GENERATED,
        };
        let entry = entry.filter(|e| functions.contains(&e.function()));
        let mut key = context.clone();
        let imports = part.referenced_functions(program);
        layouts.record_part(&mut key, &functions, &imports);
        // Cranelift declares this ordered subset consecutively. Dev objects
        // use stable symbol names, so unrelated global ordinals are invisible.
        // Release and private C wrappers still embed program function IDs.
        let stable = !native.optimize && module_id.is_some();
        let ranks: BTreeMap<_, _> = functions
            .union(&imports)
            .enumerate()
            .map(|(rank, &id)| (id, if stable { rank } else { id }))
            .collect();
        key.record(&(
            module_id,
            (!stable).then_some(module),
            entry.map(|e| ranks[&e.function()]),
        ));
        key.record(&(ranks.len(), functions.len()));
        for id in imports.difference(&functions) {
            key.record(&ranks[id]);
            key.record_digest(signatures[*id]);
        }
        for &id in &functions {
            let body = &program.functions[id];
            let mut normalized;
            let body = if stable && !imports.is_empty() {
                normalized = body.clone();
                normalized.remap_functions(|callee| ranks[&callee]);
                &normalized
            } else {
                body
            };
            let c_wrapper =
                (body.body.is_some() && body.linkage == proverb_erase::Linkage::C).then_some(id);
            key.record(&(
                ranks[&id],
                c_wrapper,
                body,
                body.body.is_none() && prepared.called().contains(&id),
            ));
        }
        if part.defines_statics {
            key.record(&statics);
        }
        let key = key.finalize();
        let check_object = |bytes: &[u8]| -> Result<()> {
            let fresh = backend
                .emit_part(entry, part, None)
                .map_err(backend_error)?;
            if fresh.object != bytes {
                return Err(backend_error(format!(
                    "incremental and fresh native object disagree for module {module}"
                )));
            }
            Ok(())
        };
        if let Some(path) = cache
            .and_then(|cache| timings.lookup("native-object-cache-read", || cache.read_module(key)))
        {
            if replay.verify {
                timings.measure("verify-incremental-object", || {
                    check_object(&fs::read(&path).map_err(|e| Failure::io(&path, e))?)
                })?;
            }
            return Ok((path, key, true, 0, 0, timings, None));
        }
        let stencils = cache.map(|cache| NativeStencils {
            cache,
            module: module_id.map_or(ArchiveModule::Local(module), ArchiveModule::Stable),
        });
        let output = backend
            .emit_part(
                entry,
                part,
                stencils
                    .as_ref()
                    .map(|s| s as &dyn proverb_backend_cranelift::FunctionCache),
            )
            .map_err(backend_error)?;
        timings.add("codegen-cranelift", output.lower_compile_ms);
        timings.work("native-lower-work", output.lower_work_ms);
        timings.work("native-compile-work", output.compile_work_ms);
        timings.add("native-object", output.object_ms);
        if replay.verify && output.reused_functions != 0 {
            timings.measure("verify-incremental-object", || check_object(&output.object))?;
        }
        let cached = cache.and_then(|cache| {
            timings.measure("native-object-cache-write", || {
                cache.store_module(key, &output.object)
            })
        });
        let path = match cached {
            Some(path) => path,
            None => scratch.write(&format!("module-{module}.o"), &output.object)?,
        };
        Ok((
            path,
            key,
            false,
            output.reused_functions,
            output.compiled_functions,
            timings,
            replay.keep_emitted.then_some(output.object),
        ))
    };
    let results: Vec<_> = timings.measure("native-modules", || {
        pool.install(|| groups.into_par_iter().map(emit).collect())
    });
    let mut files = Vec::with_capacity(results.len());
    let mut inputs = Vec::with_capacity(results.len());
    let mut emitted = BTreeMap::new();
    let mut reused = 0;
    let mut reused_functions = 0;
    let mut compiled_functions = 0;
    for result in results {
        let (path, input, hit, functions_hit, functions_built, module, bytes) = result?;
        if let Some(bytes) = bytes {
            emitted.insert(path.clone(), bytes);
        }
        files.push(path);
        inputs.push(input);
        reused += usize::from(hit);
        reused_functions += functions_hit;
        compiled_functions += functions_built;
        for mut stage in module.stages {
            // Wall time is reported by native-modules; module workers overlap.
            if stage["work_ms"].is_null() {
                stage["work_ms"] = stage["ms"].clone();
                stage["ms"] = 0.0.into();
            }
            timings.stages.push(stage);
        }
    }
    let recomputed = files.len() - reused;
    timings.reuse("native-object", reused, recomputed);
    timings.reuse("native-functions", reused_functions, compiled_functions);
    if let Some(cache) = &loaded.cache {
        cache.publish_source_artifacts();
    }
    Ok(NativeObjects {
        paths: files,
        inputs,
        emitted,
    })
}

pub(crate) fn save_report(report: &serde_json::Value, path: &Path) -> Result<()> {
    let scratch = Scratch::new(path)?;
    let file = scratch.write(
        "report.json",
        serde_json::to_vec_pretty(report).expect("report is JSON data"),
    )?;
    fs::rename(&file, path).map_err(|e| Failure::io(path, e))?;
    let _ = fs::remove_dir_all(&scratch.path);
    Ok(())
}
pub fn command(mode: Mode, args: &[String]) -> ExitCode {
    if args.iter().any(|a| a == "--help" || a == "-h") {
        print!("{HELP}");
        return ExitCode::SUCCESS;
    }
    let options = match Options::parse(mode, args) {
        Ok(options) => options,
        Err(e) => {
            eprintln!("error: {e}\n\n{HELP}");
            return ExitCode::from(2);
        }
    };
    let mut timings = Timings::new();
    let fail = |error: Failure| {
        pipeline::render_failure(&error, &options);
        ExitCode::FAILURE
    };
    let resolution = match timings.measure("package-resolution", || Resolution::load(&options)) {
        Ok(Some(resolution)) => resolution,
        Ok(None) => return execute(&options, timings, None),
        Err(error) => return fail(error),
    };
    let mut roots = match resolution.select_packages(&options) {
        Ok(roots) => roots,
        Err(error) => return fail(error),
    };
    if roots.len() > 1
        && (mode == Mode::Run
            || options.output.is_some()
            || options.timings_json.is_some()
            || options.trust_report.is_some())
    {
        return fail(Failure::new(
            903,
            "this command needs a single selected package",
            "Use --package NAME for run, --output, --timings-json, or --trust-report.",
        ));
    }
    let graph = match timings.measure("package-graph", || PackageGraph::load(&roots, &resolution)) {
        Ok(graph) => graph,
        Err(error) => return fail(error),
    };
    let mut outputs = std::collections::BTreeSet::new();
    if mode == Mode::Build {
        for (root, config) in roots.iter_mut().enumerate() {
            if graph.units[root].library && !config.emit_given {
                config.emit = Emit::Object;
            }
            if !outputs.insert(normalized(&config.artifact())) {
                return fail(Failure::new(
                    903,
                    "selected packages would generate the same artifact path",
                    "Build one package at a time with --package NAME and --output PATH.",
                ));
            }
        }
    }
    for (root, config) in roots.iter().enumerate() {
        let package = PackageInput {
            resolution: &resolution,
            graph: &graph,
            root,
        };
        let status = execute(
            config,
            std::mem::replace(&mut timings, Timings::new()),
            Some(package),
        );
        if status != ExitCode::SUCCESS {
            return status;
        }
    }
    ExitCode::SUCCESS
}

fn execute(options: &Options, mut timings: Timings, package: Option<PackageInput<'_>>) -> ExitCode {
    let mode = options.mode;
    let reports = [&options.timings_json, &options.trust_report];
    let artifact = (mode != Mode::Check).then(|| normalized(&options.artifact()));
    let mut outputs = std::collections::BTreeSet::new();
    outputs.extend(artifact);
    if reports
        .into_iter()
        .flatten()
        .any(|report| !outputs.insert(normalized(report)))
    {
        pipeline::render_failure(
            &Failure::new(
                903,
                "reports and build artifacts must have distinct paths",
                "Choose distinct paths for --output, --timings-json, and --trust-report.",
            ),
            options,
        );
        return ExitCode::FAILURE;
    }
    let mut inputs = options.paths.clone();
    let toolchain = package
        .as_ref()
        .and_then(|input| input.resolution.toolchain.as_ref());
    let loaded = pipeline::load(options, &mut timings, &mut inputs, package);
    // Even a failed source check must not replace a source file with its timing
    // report. The loader records inputs before parsing or checking them.
    for path in reports.into_iter().flatten() {
        if let Err(failure) = protect(path, &inputs) {
            pipeline::render_failure(&failure, options);
            return ExitCode::FAILURE;
        }
    }
    let result = match &loaded {
        Ok(loaded) => build(loaded, options, &mut timings, toolchain),
        Err(_) => Err(Failure {
            code: 0,
            message: String::new(),
            help: String::new(),
            file: None,
            reported: true,
        }),
    };
    if let Err(failure) = &loaded {
        pipeline::render_failure(failure, options);
    }
    if let Err(failure) = &result
        && let Ok(loaded) = &loaded
    {
        loaded.render(failure, options);
    }
    let artifact = result.as_ref().ok().and_then(|p| p.as_deref());
    let report = timings.report(options, result.is_ok(), artifact);
    if options.timings {
        Timings::print(&report);
    }
    if let Some(path) = &options.timings_json
        && let Err(failure) = save_report(&report, path)
    {
        pipeline::render_failure(&failure, options);
        return ExitCode::FAILURE;
    }
    let artifact = match result {
        Ok(path) => path,
        Err(_) => return ExitCode::FAILURE,
    };
    if mode == Mode::Check {
        eprintln!(
            "Checked {}",
            options
                .manifest
                .as_ref()
                .unwrap_or(&options.paths[0])
                .display()
        );
        return ExitCode::SUCCESS;
    }
    let artifact = artifact.unwrap();
    eprintln!(
        "Built {} ({} / {})",
        artifact.display(),
        options.backend.name(),
        options.profile()
    );
    if mode != Mode::Run {
        return ExitCode::SUCCESS;
    }
    let path = match artifact.canonicalize() {
        Ok(p) => p,
        Err(e) => {
            pipeline::render_failure(&Failure::io(&artifact, e), options);
            return ExitCode::FAILURE;
        }
    };
    match Command::new(&path).status() {
        Ok(status) => {
            if let Some(code) = status.code() {
                return ExitCode::from(code as u8);
            }
            #[cfg(unix)]
            {
                use std::os::unix::process::ExitStatusExt;
                ExitCode::from((128 + status.signal().unwrap_or(1)) as u8)
            }
            #[cfg(not(unix))]
            {
                ExitCode::FAILURE
            }
        }
        Err(e) => {
            pipeline::render_failure(
                &Failure::new(
                    903,
                    format!("cannot run {}: {e}", path.display()),
                    "Check the executable and host toolchain.",
                ),
                options,
            );
            ExitCode::FAILURE
        }
    }
}
