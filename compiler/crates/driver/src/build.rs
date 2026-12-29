use crate::{
    build_options::{Backend, Emit, HELP, Mode, Options},
    manifest::Resolution,
    package_graph::PackageGraph,
    pipeline::{self, Chapter13, Chapter13Source, Failure, Metadata, PackageInput, Result},
    timings::Timings,
    toolchain::Toolchain,
};
use proverb_core::chapter13 as core13;
use proverb_core::chapter13::lookup::declared;
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs,
    path::{Component, Path, PathBuf},
    process::{Command, ExitCode},
    sync::atomic::{AtomicUsize, Ordering},
};

pub(crate) fn preparation_error(
    error: proverb_codegen::PreparationError,
    loaded: &Metadata,
    options: &Options,
) -> Failure {
    if let proverb_codegen::PreparationError::MissingBinding(instance) = &error {
        let path = declaration_path(instance);
        if let Some((file, span)) = loaded.pending_locations([path].into()).get(path).copied() {
            let name = &loaded.files[file].text[span.start as usize..span.end as usize];
            let diagnostic = proverb_syntax::Diagnostic::new(
                proverb_elab::codes::NOT_YET,
                format!("the standard library function `{name}` has no implementation yet"),
                span,
                "declared with a pending body `{ .. }`",
            )
            .help("use `proverb check` to check the declaration, or avoid this call when building");
            pipeline::report(&loaded.files, [(file, &diagnostic)], options.json);
            return Failure::reported();
        }
    }
    backend_error(error.to_string())
}

// Erasure appends displayed type arguments to a generic path.
fn declaration_path(instance: &str) -> &str {
    instance.split_once('<').map_or(instance, |(path, _)| path)
}

/// A signature is enough for checking. Warn only when the executable
/// would actually require a missing standard library body (mod.std.pending).
fn pending_calls(
    interface: proverb_codegen::Interface<'_>,
    entry: Option<proverb_codegen::Entry<'_>>,
    main: &str,
    program: &core13::Program,
    loaded: &Metadata,
    options: &Options,
) -> Result<()> {
    use proverb_syntax::{Code, Diagnostic};
    let functions = &interface.program().functions;
    if !functions.iter().any(|f| f.body.is_none()) {
        return Ok(());
    }
    let Some(root) = entry
        .map(|e| e.function())
        .or_else(|| functions.iter().position(|f| f.name == main))
    else {
        return Ok(());
    };
    let live = interface
        .reachable_from(root)
        .map_err(|error| backend_error(error.to_string()))?;
    // Report one use per declaration, even for multiple instances.
    let missing = live
        .iter()
        .map(|&id| &functions[id])
        .filter(|f| f.body.is_none())
        .map(|f| declaration_path(&f.name))
        .collect();
    let pending = loaded.pending_locations(missing);
    if pending.is_empty() {
        return Ok(());
    }
    let callers: BTreeSet<_> = live
        .iter()
        .map(|&id| declaration_path(&functions[id].name))
        .collect();
    let mut sites = BTreeMap::new();
    // Check names before materializing any serialized library bodies.
    for (id, owner) in program.bodies.names().enumerate() {
        if !callers.contains(owner) {
            continue;
        }
        let Some(origin) = declared(&loaded.origins, owner) else {
            continue;
        };
        let (_, body) = &program.bodies[id];
        core13::erase::statements(body, |s, path| {
            if let Some(target) = core13::erase::target(s)
                && let core13::Callee::Fn { g } = &target.callee
                && pending.contains_key(g.as_str())
                && let Some(node) = origin.origins.value_at(path)
            {
                let file = origin.file as usize;
                sites
                    .entry(g.as_str())
                    .or_insert((file, loaded.files[file].span_of(node.0)));
            }
        });
    }
    let mut reports = Vec::new();
    for (path, (file, span)) in pending {
        let declaration: &proverb_resolve::File = &loaded.files[file];
        let name = &declaration.text[span.start as usize..span.end as usize];
        let (at, primary) = sites.get(path).copied().unwrap_or((file, span));
        let mut d = Diagnostic::new(
            Code::warning(7),
            format!("the standard library function `{name}` has no implementation yet"),
            primary,
            "building this program requires the function body",
        );
        if sites.contains_key(path) {
            d = d.related(
                &declaration.source(),
                span,
                "declared here with a pending body `{ .. }`",
            );
        }
        reports.push((
            at,
            d.help("use an implemented operation or supply the missing function body"),
        ));
    }
    reports.sort_by_key(|(file, d)| (*file, d.primary.span.start));
    let count = pipeline::report(
        &loaded.files,
        reports.iter().map(|(file, d)| (*file, d)),
        options.json,
    );
    if count > 0 && !options.json {
        eprintln!("{}", crate::warning_count(count));
    }
    if options.deny_warnings && count > 0 {
        eprintln!("{}", crate::denied_warnings(count));
        return Err(Failure::reported());
    }
    Ok(())
}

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
fn protect(path: &Path, inputs: &[PathBuf]) -> Result<()> {
    let target = normalized(path);
    if inputs.iter().any(|p| {
        normalized(p) == target
            || (p.is_dir()
                && target.starts_with(normalized(p))
                && target.extension().is_some_and(|e| e == "prvb"))
    }) {
        let mut failure = Failure::new(
            903,
            format!("output {} would overwrite an input", path.display()),
            "Choose a different output path.",
        );
        failure.file = Some(path.into());
        return Err(failure);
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

/// The reference checks the identical unfilled program in the same term
/// store serially, with no retained judgments, and in two passes also in a
/// dev build.
pub(crate) fn proof_reference(
    source: &Chapter13Source,
    options: &Options,
    timings: &mut Timings,
    st: &mut proverb_store::terms::Store,
    program: &core13::Program,
) -> Option<core13::check::Chk<core13::Program>> {
    (options.verify_incremental && !options.core).then(|| {
        timings.measure("verify-admission", || {
            let mut fresh = program.clone();
            core13::check::check_and_fill(
                st,
                &mut fresh,
                &proverb_elab::from_typed::FactSearch,
                source.library_kernel.as_deref(),
                1,
            )
            .map(|()| fresh)
        })
    })
}

pub(crate) fn compare_proofs(
    actual: std::result::Result<&core13::Program, &core13::error::CoreError>,
    reference: Option<core13::check::Chk<core13::Program>>,
) -> Result<()> {
    let Some(reference) = reference else {
        return Ok(());
    };
    let same = match (actual, reference) {
        (Ok(actual), Ok(expected)) => actual == &expected,
        // CoreError equality covers model fields. The source hint also
        // contributes to the observable diagnostic.
        (Err(actual), Err(expected)) => actual == &expected && actual.cause == expected.cause,
        _ => false,
    };
    if !same {
        return Err(Failure::mismatch("proof result"));
    }
    Ok(())
}

/// Builds and test targets use the same admission, filling, diagnostic and warning path.
pub(crate) fn check_chapter13<'p>(
    source: &Chapter13Source,
    loaded: &Metadata,
    options: &Options,
    timings: &mut Timings,
    st: &'p mut proverb_store::terms::Store,
    joined: &'p mut proverb_core::chapter13::Program,
) -> Result<proverb_erase::chapter13::Checked13<'p>> {
    use proverb_erase::chapter13::Checked13;
    // This checks the program's own bodies and fills the holes elaboration
    // left, by elaboration's search, each proof checked where it stands
    // (`elab.hole`); the library's are checked already
    // (`core.syntax.decls`).
    let reference = proof_reference(source, options, timings, st, joined);
    let profile = options
        .proof_timings
        .then(crate::proof_timings::Profile::default);
    let search: &dyn proverb_core::chapter13::check::Search = match &profile {
        Some(profile) => profile,
        None => &proverb_elab::from_typed::FactSearch,
    };
    let checked = timings.measure("chapter13-check", || {
        if options.core {
            return Checked13::verifying_parallel(
                st,
                joined,
                source.library_kernel.as_deref(),
                options.threads,
            );
        }
        Checked13::filling_parallel(
            st,
            joined,
            search,
            options.passes(),
            source.library_kernel.as_deref(),
            options.threads,
        )
    });
    if let Some(profile) = profile {
        timings.stages.last_mut().unwrap()["bodies"] = profile.report(source, loaded);
    }
    compare_proofs(checked.as_ref().map(|ok| ok.program()), reference)?;
    let checked = checked.map_err(|e| chapter13_rejection(source, loaded, options, &e))?;
    if options.core {
        // loading follows the instances of a source program
        crate::core_io::follow_instances(checked.program(), source.library_kernel.is_some())
            .map_err(|e| chapter13_rejection(source, loaded, options, &e))?;
    }
    finish_chapter13_check(source, loaded, options, &checked, &mut Default::default())?;
    Ok(checked)
}

pub(crate) fn chapter13_rejection(
    source: &Chapter13Source,
    loaded: &Metadata,
    options: &Options,
    e: &proverb_core::chapter13::error::CoreError,
) -> Failure {
    if options.core {
        return Failure::new(
            900,
            format!("core rejected the program: {e}"),
            "Supply complete checked Core, including all proof terms.",
        );
    }
    let result = proverb_elab::diagnostics::rejection(e, &source.origins.to_vec(), |index| {
        loaded.files.get(index as usize).map(|file| file.source())
    });
    match result {
        Ok((file, diagnostic)) => {
            let at = file as usize;
            pipeline::report(&loaded.files, [(at, &diagnostic)], options.json);
            Failure::reported()
        }
        Err(failure) => failure.into(),
    }
}

pub(crate) fn finish_chapter13_check(
    source: &Chapter13Source,
    loaded: &Metadata,
    options: &Options,
    checked: &proverb_erase::chapter13::Checked13<'_>,
    (unused, reports): &mut (proverb_elab::from_typed::Unused, pipeline::Reports),
) -> Result<()> {
    unused.update(
        checked.store(),
        checked.program(),
        checked.functions(),
        &source.origins,
    );
    let warnings = unused.warnings(|file, node| loaded.files[file as usize].span_of(node));
    let warnings = warnings.iter().map(|(file, d)| (*file as usize, d));
    let warnings = reports.print(&loaded.files, warnings, options.json);
    if warnings > 0 && !options.json {
        eprintln!("{}", crate::warning_count(warnings));
    }
    if options.deny_warnings && warnings > 0 {
        eprintln!("{}", crate::denied_warnings(warnings));
        return Err(Failure::reported());
    }
    Ok(())
}

/// Check each import block against its header, with the target's C
/// compiler (`trust.import.check`).
pub fn check_headers(
    source: &Chapter13Source,
    loaded: &Metadata,
    options: &Options,
    timings: &mut Timings,
    toolchain: Option<&Toolchain>,
) -> Result<()> {
    if source.headers.is_empty() {
        return Ok(());
    }
    let errors = timings
        .measure("c-headers", || {
            proverb_c_headers::check(&source.headers, |scratch, dir| match toolchain {
                None => Ok(proverb_c_headers::host_compiler(scratch, dir)),
                Some(pin) => {
                    let mut command = pin.command(scratch, dir).map_err(|f| f.message)?;
                    if dir.is_some() {
                        command.args(["-iquote", crate::toolchain::INCLUDE]);
                    }
                    Ok(command)
                }
            })
        })
        .map_err(|message| Failure::new(903, message, "Check the C compiler."))?;
    if errors.is_empty() {
        return Ok(());
    }
    let errors = errors.iter().map(|(file, d)| (*file, d));
    pipeline::report(&loaded.files, errors, options.json);
    Err(Failure::reported())
}

/// Build from a chapter 13 program: the chapter 13 checker, erasure, then
/// a backend.
fn build(
    input: &mut Chapter13,
    loaded: &Metadata,
    options: &Options,
    timings: &mut Timings,
    toolchain: Option<&Toolchain>,
) -> Result<Option<PathBuf>> {
    use proverb_erase::chapter13::Erasure;
    let adjusted;
    let options = if options.target != input.target {
        adjusted = Options {
            target: input.target,
            ..options.clone()
        };
        &adjusted
    } else {
        options
    };
    let Chapter13 {
        target: _,
        store: st,
        program: joined,
        source,
    } = input;
    let checked = check_chapter13(source, loaded, options, timings, st, joined)?;
    check_headers(source, loaded, options, timings, toolchain)?;
    let policy = options.erasure();
    let unsupported = |e: proverb_erase::Error| {
        let (code, help) = e.refusal().unwrap_or((
            proverb_elab::codes::NOT_YET.0,
            proverb_elab::codes::NOT_YET_HELP,
        ));
        let failure = Failure::new(code, e.message, help);
        loaded.report_chapter13(
            source,
            e.function.as_deref(),
            Some(&e.path),
            failure,
            options.json,
        )
    };
    let executable;
    let ordinary;
    let (ir, entry) = if options.needs_entry() {
        let main = source.main.as_deref().ok_or_else(|| {
            Failure::new(
                902,
                "an executable needs a defined main function at the package root",
                "Define `fn main()` at the package root.",
            )
        })?;
        let entry = timings
            .measure("entry-check", || {
                proverb_codegen::EntrySource13::new(&checked, main)
            })
            .map_err(|e| {
                let failure = Failure::new(902, e, "Use an ordinary main returning unit or u32. List only Abort, Heap or Globals in needs, each once and by value.");
                loaded.report_chapter13(source, Some(main), None, failure, options.json)
            })?;
        executable = timings
            .measure("erase", || {
                entry.erase_foreign(
                    options.target,
                    policy,
                    options.threads,
                    source.library_kernel.as_deref(),
                    &source.foreign,
                )
            })
            .map_err(unsupported)?;
        (executable.program(), Some(executable.entry()))
    } else {
        ordinary = timings
            .measure("erase", || {
                Erasure::new(&checked, options.target, policy)?
                    .beside(source.library_kernel.as_deref())
                    .collect_foreign(options.threads, &source.foreign)
            })
            .map_err(unsupported)?;
        (&ordinary, None)
    };
    let artifact = if options.mode == Mode::Check {
        let interface = timings
            .measure("backend-prepare", || {
                proverb_codegen::Interface::new(ir, options.threads)
            })
            .map_err(backend_error)?;
        if let Some(main) = source.main.as_deref() {
            timings.measure("pending-calls", || {
                pending_calls(interface, entry, main, checked.program(), loaded, options)
            })?;
        }
        None
    } else {
        emit(ir, entry, loaded, options, timings, toolchain)?
    };
    if let Some(path) = &options.trust_report {
        // Write only after the selected artifact passed backend validation.
        // The filled program and its store are the pair used by Checked13.
        timings.measure("write-trust-report", || {
            let entry = source.main.as_deref().filter(|_| options.needs_entry());
            let report = proverb_core::chapter13::terms::with_store(st, || {
                chapter13_report(joined, options, entry, source, loaded)
            });
            save_report(&report, path)
        })?;
    }
    Ok(artifact)
}

/// Report the full checked environment, including library declarations.
/// A bodyless signature is an assumption even if its source attribution
/// is incomplete. Keep these visible separately from prelude rules.
fn chapter13_report(
    program: &proverb_core::chapter13::Program,
    options: &Options,
    entry: Option<&str>,
    source: &Chapter13Source,
    loaded: &Metadata,
) -> serde_json::Value {
    use serde_json::json;
    // Bind this inventory to the exact texts used for resolution. An
    // override can change without changing either a path or a signature.
    let inputs: Vec<_> = loaded
        .files
        .iter()
        .map(|file| {
            json!({
                "path": file.path,
                "blake3": blake3::hash(file.text.as_bytes()).to_hex().as_str(),
            })
        })
        .collect();
    let origins: std::collections::HashMap<_, _> = source
        .origins
        .iter()
        .map(|origin| (origin.name.as_str(), origin))
        .collect();
    let declared_at = |name: &str| {
        let (input, decl) = origins
            .get(name)
            .map(|origin| (origin.file, origin.decl.0))
            .or_else(|| source.trust_origins.get(name).copied())?;
        let file = loaded.files.get(input as usize)?;
        let span = file.span_of(decl);
        Some(json!({
            "input": input,
            "start": span.start,
            "end": span.end,
            "reason": file.trust_reason(decl),
        }))
    };
    let defined: std::collections::HashSet<_> = program
        .bodies
        .iter()
        .map(|(name, _)| name.as_str())
        .collect();
    // The Core term tree can exceed a consumer's default JSON nesting
    // limit even for std. Keep the exact wire signature as a field that
    // can be decoded independently of the assumption inventory.
    let signature = |sig: &proverb_core::chapter13::FnSig| {
        serde_json::to_string(sig).expect("a checked signature serializes in its store")
    };
    // the roots std's `start` grants to the entry, which takes them as
    // ordinary parameters (`fn.entry.roots`): the host entry calls the
    // package's own `main` with them
    let entry = match entry {
        Some(proverb_elab::entry::HOST_ENTRY) => source.granted.as_deref(),
        e => e,
    };
    let mut assumptions = Vec::new();
    let mut grants = Vec::new();
    for (name, sig) in &program.fns {
        if Some(name.as_str()) == entry {
            grants.extend(sig.params.iter().map(|(_, (_, ty))| json!(ty)));
        }
        if !defined.contains(name.as_str()) {
            let kind = if sig.intrinsic.is_some() {
                "intrinsic"
            } else if sig.c_abi {
                "foreign"
            } else {
                "bodyless"
            };
            assumptions.push(json!({"name": name, "kind": kind, "signature_json": signature(sig), "source": declared_at(name)}));
        }
    }
    json!({
        "version": 1,
        "pipeline": "chapter13",
        "target": options.target,
        "scope": "all-declarations",
        "inputs": inputs,
        "entry": entry,
        "grants": grants,
        "assumptions": assumptions,
    })
}

/// The bindings of a build or a test build. An imported function is the
/// C function its header declares, found when linking (`trust.import`).
pub fn bindings(loaded: &Metadata, options: &Options) -> proverb_codegen::Options {
    let mut bindings = proverb_codegen::Options::model_memory();
    bindings.threads = options.threads;
    for (function, symbol) in &loaded.imports {
        bindings.bindings.insert(
            function.clone(),
            proverb_codegen::Binding::External(symbol.clone()),
        );
    }
    bindings
}

/// The backend half of a build: an IR program, and its entry for an
/// executable, to the requested artifact.
fn emit(
    ir: &proverb_erase::Program,
    entry: Option<proverb_codegen::Entry<'_>>,
    loaded: &Metadata,
    options: &Options,
    timings: &mut Timings,
    toolchain: Option<&Toolchain>,
) -> Result<Option<PathBuf>> {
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
            let bindings = bindings(loaded, options);
            let prepared = timings
                .measure("backend-prepare", || {
                    proverb_codegen::Prepared::whole_program(ir, &bindings)
                })
                .map_err(|error| preparation_error(error, loaded, options))?;
            let gcc = |flags: &[&str], input: &Path, output: &Path, libraries: &[String], stage| {
                let paths = if toolchain.is_some() {
                    [input.file_name().unwrap(), output.file_name().unwrap()]
                } else {
                    [input.as_os_str(), output.as_os_str()]
                };
                let args: Vec<_> = flags
                    .iter()
                    .map(OsStr::new)
                    .chain([paths[0], OsStr::new("-o"), paths[1]])
                    // a library follows the code that uses it
                    .chain(libraries.iter().map(OsStr::new))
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
                        let [standard, probes] = proverb_backend_c::COMPILER_FLAGS;
                        if pinned_exe {
                            let executable = scratch.path.join("program");
                            timings.measure("c-compile-and-link", || {
                                gcc(
                                    &[standard, probes, optimize, "-fPIC"],
                                    &source,
                                    &executable,
                                    &loaded.link_arguments,
                                    "C compilation and linking",
                                )
                            })?;
                            executable
                        } else {
                            let object = scratch.path.join("program.o");
                            timings.measure("c-compile", || {
                                gcc(
                                    &[standard, probes, optimize, "-fPIC", "-c"],
                                    &source,
                                    &object,
                                    &[],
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
                        cpu: options.target_cpu.unwrap_or_default(),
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
                    let native = proverb_backend_cranelift::NativeOptions {
                        optimize: options.release,
                        retain_ir: options.emit == Emit::Clif,
                    };
                    if options.emit == Emit::Exe && loaded.cache.is_some() {
                        let objects = cranelift_objects(
                            &prepared, &native, entry, loaded, &scratch, timings,
                        )?;
                        let mut objects = objects.into_iter();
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
                timings.measure("link", || {
                    if extra_objects.is_empty() {
                        gcc(&[], &object, &exe, &loaded.link_arguments, "linking")
                    } else {
                        let cc = std::env::var_os("CC").unwrap_or_else(|| "cc".into());
                        tool(
                            Command::new(cc)
                                .arg(&object)
                                .args(&extra_objects)
                                .arg("-o")
                                .arg(&exe)
                                .args(&loaded.link_arguments),
                            "linking",
                        )
                    }
                })?;
                exe
            } else {
                object
            }
        };
        // The previous artifact stays intact unless all compilation/linking
        // steps succeed. Both paths are on the destination filesystem.
        timings
            .measure("publish-artifact", || fs::rename(&artifact, &output))
            .map_err(|e| Failure::io(&output, e))?;
        Ok(())
    })();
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
        .and_then(|path| timings.measure("native-object-cache-read", || crate::cache::read(path)));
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
                module: usize::MAX,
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

pub(crate) fn cranelift_objects(
    prepared: &proverb_codegen::Prepared<'_>,
    native: &proverb_backend_cranelift::NativeOptions,
    entry: Option<proverb_codegen::Entry<'_>>,
    loaded: &Metadata,
    scratch: &Scratch,
    timings: &mut Timings,
) -> Result<Vec<PathBuf>> {
    use crate::cache::{NativeStencils, encode};
    let program = prepared.program();
    let mut groups = BTreeMap::<usize, BTreeSet<usize>>::new();
    const GENERATED: usize = usize::MAX - 1;
    for (id, f) in program.functions.iter().enumerate() {
        if prepared.emits(id) {
            // Reuse objects by the same files that diagnostics show.
            // Generated functions without origins stay together.
            let origin = declared(&loaded.origins, &f.name);
            let module = origin.map_or(GENERATED, |origin| origin.file as usize);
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
    let isa = proverb_backend_cranelift::object_context(native).map_err(backend_error)?;
    let mut context = blake3::Hasher::new();
    // Internal symbol IDs and the layouts of imported functions and statics
    // are part of the object ABI. Other modules' bodies are independent.
    encode(
        &mut context,
        &(
            "module-object",
            isa,
            program.target,
            &program.types,
            &program.structs,
            &program.enums,
            program.statics.iter().map(|s| s.ty).collect::<Vec<_>>(),
        ),
    );
    for f in &program.functions {
        encode(
            &mut context,
            &(
                &f.name,
                &f.linkage,
                f.result,
                f.body.is_some(),
                f.params
                    .iter()
                    .map(|p| (p.mode, f.locals[p.local.0].ty))
                    .collect::<Vec<_>>(),
            ),
        );
    }
    encode(&mut context, &format!("{:?}", prepared.options().bindings));
    // A module or the generated functions can be most of a program, so no
    // object holds more than some functions.
    const LIMIT: usize = 256;
    let mut pieces = Vec::new();
    for (module, functions) in groups {
        let mut functions = functions.into_iter().peekable();
        for piece in 0.. {
            let part: BTreeSet<_> = functions.by_ref().take(LIMIT).collect();
            pieces.push((module, piece, part));
            if functions.peek().is_none() {
                break;
            }
        }
    }
    let parts = proverb_backend_cranelift::ObjectParts::new(prepared, native, entry)
        .map_err(backend_error)?;
    struct Object {
        bytes: Vec<u8>,
        output: Option<proverb_backend_cranelift::Output>,
        cache_ms: [f64; 2],
    }
    let threads = proverb_work::workers(prepared.options().threads);
    let emit = |at: usize| -> Result<Object> {
        let (module, piece, functions) = &pieces[at];
        let part = proverb_backend_cranelift::ObjectPart {
            functions,
            defines_statics: (*module, *piece) == (GENERATED, 0),
        };
        let mut key = context.clone();
        let entry = entry.map(|e| e.function());
        let entry = entry.filter(|entry| functions.contains(entry));
        encode(&mut key, &(module, piece, entry));
        for &id in functions {
            encode(&mut key, &(id, &program.functions[id]));
        }
        if part.defines_statics {
            encode(&mut key, &statics);
        }
        let path = (loaded.cache.as_ref()).map(|cache| cache.object(key.finalize()));
        let clock = std::time::Instant::now();
        let ms = |since: std::time::Instant| since.elapsed().as_secs_f64() * 1000.0;
        let cached = path.as_ref().and_then(|path| crate::cache::read(path));
        let read = ms(clock);
        if let Some(bytes) = cached {
            return Ok(Object {
                bytes,
                output: None,
                cache_ms: [read, 0.0],
            });
        }
        let module = *module;
        let stencils = (loaded.cache.as_ref()).map(|cache| NativeStencils { cache, module });
        let stencils =
            (stencils.as_ref()).map(|s| s as &dyn proverb_backend_cranelift::FunctionCache);
        let mut output = parts
            .emit(part, stencils, threads.div_ceil(pieces.len()))
            .map_err(backend_error)?;
        let clock = std::time::Instant::now();
        if let Some(path) = path {
            crate::cache::write(&path, &output.object);
        }
        Ok(Object {
            bytes: std::mem::take(&mut output.object),
            output: Some(output),
            cache_ms: [read, ms(clock)],
        })
    };
    let objects = timings.measure("codegen-cranelift", || {
        proverb_erase::map_items(pieces.len(), threads, emit)
    });
    let (mut reused, mut recomputed) = (0, 0);
    let (mut reused_functions, mut compiled_functions) = (0, 0);
    let mut files = Vec::new();
    for ((module, piece, _), object) in pieces.iter().zip(objects) {
        let object = object?;
        let [read, write] = object.cache_ms;
        timings.work("native-object-cache-read", read);
        timings.work("native-object-cache-write", write);
        match object.output {
            None => reused += 1,
            Some(output) => {
                recomputed += 1;
                timings.work("native-lower-work", output.lower_work_ms);
                timings.work("native-compile-work", output.compile_work_ms);
                timings.work("native-object", output.object_ms);
                reused_functions += output.reused_functions;
                compiled_functions += output.compiled_functions;
            }
        }
        files.push(scratch.write(&format!("module-{module}-{piece}.o"), object.bytes)?);
    }
    timings.reuse("native-object", reused, recomputed);
    timings.reuse("native-functions", reused_functions, compiled_functions);
    if let Some(cache) = &loaded.cache {
        cache.publish_source_artifacts();
    }
    Ok(files)
}

fn save_report(report: &serde_json::Value, path: &Path) -> Result<()> {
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
    let consumer = if mode == Mode::Check && !options.executable_check {
        pipeline::Consumer::Check
    } else {
        pipeline::Consumer::Complete
    };
    let mut loaded = pipeline::load(options, &mut timings, &mut inputs, package, consumer);
    // Even a failed source check must not replace a source file with its timing
    // report. The loader records inputs before parsing or checking them.
    for path in reports.into_iter().flatten() {
        if let Err(failure) = protect(path, &inputs) {
            pipeline::render_failure(&failure, options);
            return ExitCode::FAILURE;
        }
    }
    let result = match &mut loaded {
        Ok(loaded) => build(
            &mut loaded.core,
            &loaded.metadata,
            options,
            &mut timings,
            toolchain,
        ),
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
        loaded.metadata.render(failure, options);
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
        if let Ok(loaded) = &loaded
            && let Some(cache) = &loaded.metadata.cache
        {
            cache.publish_components();
        }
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
