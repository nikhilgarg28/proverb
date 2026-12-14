use crate::{
    build_options::{Backend, Emit, HELP, Mode, Options},
    manifest::Resolution,
    package_graph::PackageGraph,
    pipeline::{self, Chapter13, Core, Failure, Loaded, PackageInput, Result},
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
fn build(
    loaded: &Loaded,
    options: &Options,
    timings: &mut Timings,
    toolchain: Option<&Toolchain>,
) -> Result<Option<PathBuf>> {
    let program = match &loaded.core {
        Core::Legacy(program) => &**program,
        Core::Chapter13(source) => {
            return build_chapter13(source, loaded, options, timings, toolchain);
        }
    };
    let specialized = if options.release && !program.generics.is_empty() {
        Some(
            timings
                .measure("generic-specialize", || {
                    proverb_core::generics::specialize::Specialized::new(program)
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
    let runtime_source = specialized.as_ref().map_or(program, |p| p.program());
    let check_result = match specialized.as_ref() {
        Some(specialized) if specialized.retains_charter_proofs() => timings
            .measure("erase-prepare-specialized", || {
                proverb_erase::Checked::from_specialized(specialized)
            }),
        _ => loaded.checked(runtime_source, options.threads, timings),
    };
    let checked = check_result.map_err(|e| {
        if e.kind==proverb_erase::ErrorKind::Rejected {
            if let Some(failure) = loaded.report_index_obligation(&e.message, options.json)
                .or_else(|| loaded.report_missing_scalar(&e.message, options.json)) {
                return failure;
            }
            let mut failure = Failure::new(900,e.to_string(),"The checked-core boundary rejected this program. If it came from source, report this compiler bug with the saved core.");
            if !options.core {
                let path = PathBuf::from("target/proverb-bugs").join(format!("core-{}.json",std::process::id()));
                if fs::create_dir_all(path.parent().unwrap()).is_ok()
                    && serde_json::to_vec_pretty(program).is_ok_and(|bytes|fs::write(&path,bytes).is_ok()) {
                    failure.help.push_str(&format!(" Saved core: {}",path.display()));
                }
            }
            failure
        } else { backend_error(e.to_string()) }
    })?;
    if let Some(path) = &options.trust_report {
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
    let executable;
    let ordinary;
    let erase_stage = if runtime_source.generics.is_empty() {
        "erase"
    } else {
        "generic-dictionary+erase"
    };
    let (ir, entry) = if options.needs_entry() {
        let source = timings.measure("entry-check",||proverb_codegen::EntrySource::new(&checked))
            .map_err(|e|Failure::new(902,e,"Use a defined, ordinary main returning unit or u32, with no arguments or caller obligations."))?;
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
    emit(ir, entry, loaded, options, timings, toolchain)
}

enum PermissionProof<'a> {
    Child(&'a str),
    Field(&'a str),
    Argument,
    Frame,
    Distinct,
}

/// Resolve a failed proof at the call. Generated record constructors
/// also have ordinary data arguments, which are not proof obligations.
fn permission_proof<'a>(
    source: &Chapter13,
    error: &'a proverb_core::chapter13::error::CoreError,
) -> Option<PermissionProof<'a>> {
    use proverb_core::chapter13::{Callee, LogicalTy, RVal, Stmt, error::Rule};
    if error.rule != Rule::CheckCall {
        return None;
    }
    let field = error
        .detail
        .strip_prefix("the term for ")?
        .strip_suffix(" does not check")?;
    let [position] = error.path.as_slice() else {
        return None;
    };
    let (_, body) = source
        .program
        .bodies
        .iter()
        .find(|(name, _)| *name == error.decl)?;
    let mut stmt = body;
    // Erased steps consist of a straight chain of bindings and calls.
    for _ in 0..*position {
        stmt = match stmt {
            Stmt::Var { rest, .. } | Stmt::Assign { rest, .. } | Stmt::LetE { rest, .. } => rest,
            _ => return None,
        };
    }
    let Stmt::Assign {
        r: RVal::Call { f, .. },
        ..
    } = stmt
    else {
        return None;
    };
    let Callee::Fn { g } = &f.callee else {
        return None;
    };
    if let Some(record) = g.strip_suffix("::new")
        && let Some(definition) = source.program.records.iter().find(|r| r.name == record)
    {
        // A child permission transfers its saved snapshot before its
        // authority. Changing an index can already fail at that snapshot.
        if let Some(child) = field.strip_prefix("$snapshot:")
            && definition.values.iter().any(|(name, _)| name == field)
            && definition.fields.iter().any(|(name, _)| name == child)
        {
            return Some(PermissionProof::Child(child));
        }
        return definition
            .fields
            .iter()
            .any(|(name, ty)| name == field && matches!(ty, LogicalTy::Ty { .. }))
            .then(|| PermissionProof::Field(field.strip_prefix("$evidence:").unwrap_or(field)));
    }
    // These are proof parameters of bound deed rules. Distinguish
    // them from ordinary functions with similarly named arguments.
    if source.program.trusted.iter().any(|(name, _)| name == g) {
        return match (g.as_str(), field) {
            ("Deed::update", "frame") => Some(PermissionProof::Frame),
            ("Deed::validate_two", "ne") => Some(PermissionProof::Distinct),
            _ => None,
        };
    }
    // The ordinary logical parameters of a source step are in its
    // generic arguments. Its non-permission needs are proofs, as are
    // the corresponding needs of a runtime source function.
    let (_, sig) = source.program.fns.iter().find(|(name, _)| name == g)?;
    (sig.needs.iter().any(|q| q.perm) && sig.needs.iter().any(|q| !q.perm && q.name == field))
        .then_some(PermissionProof::Argument)
}

/// Build from a chapter 13 program: the chapter 13 checker, erasure, then
/// the same backends as the old path.
fn build_chapter13(
    source: &Chapter13,
    loaded: &Loaded,
    options: &Options,
    timings: &mut Timings,
    toolchain: Option<&Toolchain>,
) -> Result<Option<PathBuf>> {
    use proverb_erase::chapter13::{Checked13, erase_with};
    // The program follows the toolchain's checked standard library and the
    // prelude already.
    let mut joined = source.program.clone();
    let mut st = proverb_store::terms::Store::over_sealed(source.store.clone());
    // One pass checks the program's own bodies and fills the holes
    // elaboration left, by elaboration's search, each proof checked where
    // it stands (`elab.hole`); the library's are checked already
    // (`core.syntax.decls`).
    let checked = timings
        .measure("chapter13-check", || {
            Checked13::filling_after(
                &mut st,
                &mut joined,
                &proverb_elab::from_typed::FactSearch,
                source.library_kernel.as_deref(),
            )
        })
        .map_err(|e| {
            let error = proverb_erase::Error {
                kind: proverb_erase::ErrorKind::Rejected,
                function: (!e.decl.is_empty()).then(|| e.decl.clone()),
                message: e.to_string(),
                path: e.path.clone(),
            };
            let failure = if e.rule == proverb_core::chapter13::error::Rule::ElabHole {
                Failure::new(
                    312,
                    "no fact in scope proves what this needs",
                    "Establish the fact before this point with `needs` or an `assert`, or pass its proof.",
                )
            } else if e.rule == proverb_core::chapter13::error::Rule::SyntaxTerms
                && e.detail.ends_with(" is not whole where its value is read")
            {
                Failure::new(
                    proverb_elab::codes::USED_OPEN.0,
                    "reading the model or snapshot requires the whole value",
                    "Save it before moving or destructuring the value, or restore the missing fields first.",
                )
            } else if matches!(e.rule, proverb_core::chapter13::error::Rule::CheckCall
                | proverb_core::chapter13::error::Rule::CheckJoin)
                && e.detail.ends_with(" is not whole")
            {
                Failure::new(
                    proverb_elab::codes::USED_OPEN.0,
                    "the value must be whole at this point",
                    "Restore missing fields and update their dependent proofs before passing the whole value or leaving this path.",
                )
            } else if matches!(e.rule, proverb_core::chapter13::error::Rule::CheckCallPart
                | proverb_core::chapter13::error::Rule::CheckConstruct)
            {
                Failure::new(
                    proverb_elab::codes::STALE_FIELD.0,
                    "this change would leave a dependent field stale",
                    "Supply each affected proof after the write, or rebuild the enclosing value with its new proofs.",
                )
            } else if matches!(e.rule, proverb_core::chapter13::error::Rule::CheckHold | proverb_core::chapter13::error::Rule::CheckApart) {
                Failure::new(307, e.detail.clone(), "Use the alias, or end its block before accessing an overlapping place.")
            } else if let Some(proof) = permission_proof(source, &e) {
                match proof {
                    PermissionProof::Child(field) => Failure::new(
                        proverb_elab::codes::PERMISSION_NOT_IN_SCOPE.0,
                        format!("the permission for `{field}` does not match the record's indices"),
                        "Check the indices of this field against those of the record you are constructing.",
                    ),
                    PermissionProof::Field(field) => Failure::new(
                        proverb_elab::codes::PROOF_NOT_FOUND.0,
                        format!("the proof for `{field}` does not match the permission's state"),
                        "Provide a proof about the permission being transferred and its current state.",
                    ),
                    PermissionProof::Frame => Failure::new(
                        proverb_elab::codes::PROOF_NOT_FOUND.0,
                        "this proof does not justify the change to the deed's stake",
                        "Show that every other stake compatible with the old stake remains compatible with the new one.",
                    ),
                    PermissionProof::Distinct => Failure::new(
                        proverb_elab::codes::PROOF_NOT_FOUND.0,
                        "this proof does not show that the two borrowed stakes differ",
                        "Prove inequality for the exact stakes described by the two deeds.",
                    ),
                    PermissionProof::Argument => Failure::new(
                        proverb_elab::codes::PROOF_NOT_FOUND.0,
                        "this proof does not establish the permission requirement at this call",
                        "Pass a proof about the same permission and its current state.",
                    ),
                }
            } else if e.rule == proverb_core::chapter13::error::Rule::SyntaxTerms
                && let Some(binding) = e.detail.strip_prefix("the term bound to ")
                    .and_then(|s| s.strip_suffix(" does not check"))
                && source.program.fns.iter().any(|(name, sig)| *name == e.decl && sig.erased)
            {
                // Of a permission step's lets, only named proofs use
                // LetE. Logical values are substituted at their uses.
                Failure::new(
                    proverb_elab::codes::PROOF_NOT_FOUND.0,
                    format!("the proof bound to `{binding}` does not match the lemma's arguments"),
                    "Check that each proof is about the same values as the arguments to the lemma.",
                )
            } else if e.rule == proverb_core::chapter13::error::Rule::CheckJoin
                && e.detail.starts_with("the proof for ") && e.detail.ends_with(" does not check")
                && source.program.fns.iter().any(|(name, sig)| *name == e.decl && sig.erased)
            {
                Failure::new(
                    proverb_elab::codes::PROOF_NOT_FOUND.0,
                    "this proof does not establish the permission step's promised result",
                    "Return a proof about the state of the permission you are returning.",
                )
            } else if e.rule == proverb_core::chapter13::error::Rule::CheckPack
                && e.detail == "a field's type is not its declared type at the fields' values"
            {
                Failure::new(
                    proverb_elab::codes::PERMISSION_NOT_IN_SCOPE.0,
                    "a field's indices do not match the other fields",
                    "Use a field with the indices declared for the values stored in this struct.",
                )
            } else if e.rule == proverb_core::chapter13::error::Rule::CheckCall
                && e.detail.starts_with("the permission ")
                && e.detail.ends_with(" has another type")
            {
                Failure::new(
                    proverb_elab::codes::PERMISSION_NOT_IN_SCOPE.0,
                    "this permission does not match the required type or state",
                    "Pass a permission with the required type and matching logical indices. When constructing a record, use the deed for that state.",
                )
            } else if e.rule == proverb_core::chapter13::error::Rule::CheckCall
                && e.detail.starts_with("the permission ")
                && e.detail.ends_with(" is borrowed and is not passed by value")
            {
                Failure::new(
                    proverb_elab::codes::PERMISSION_NOT_IN_SCOPE.0,
                    "this step needs ownership of a borrowed permission",
                    "Pass the permission by value to consume it, or borrow it for an operation that only inspects its state.",
                )
            } else if e.rule == proverb_core::chapter13::error::Rule::CheckReturn && e.detail.starts_with("a linear permission is left in L") {
                Failure::new(
                    proverb_elab::codes::UNCONSUMED_LINEAR.0,
                    "a linear permission still needs to be consumed",
                    "Pass the permission to its consumer or return it to the caller before leaving this scope.",
                )
            } else if matches!(e.rule,
                proverb_core::chapter13::error::Rule::CheckClear
                | proverb_core::chapter13::error::Rule::CheckEnd
                | proverb_core::chapter13::error::Rule::CheckReturn)
                && e.detail.contains("neither moved-out nor plain")
                || e.rule == proverb_core::chapter13::error::Rule::CtxDrop && e.detail == "no drop exists for the type"
            {
                Failure::new(
                    proverb_elab::codes::UNCONSUMED_LINEAR.0,
                    "a value still needs to be consumed or cleaned up",
                    "Consume the remaining payloads before leaving the scope or overwriting this place.",
                )
            } else if e.rule == proverb_core::chapter13::error::Rule::CheckTrait
                && e.detail.contains("required Copy or Discard evidence")
            {
                Failure::new(
                    225,
                    "a type argument does not satisfy the required Copy or Discard bound",
                    "Supply a type that meets the bound. For a possibly linear value, declare the parameter with ?Discard and consume the value explicitly.",
                )
            } else if e.rule == proverb_core::chapter13::error::Rule::CheckTrait
                && e.detail.contains("does not have the signature of")
            {
                // Types match by then (`gen.trait.contract`), so what
                // differs is the contract, which only the checker compares.
                Failure::new(
                    200,
                    "this method's `needs` and `gives` are not the contract its trait declares",
                    "State the trait's contract, or the same with its logic fns unfolded. A different guarantee belongs in a separate method.",
                )
            } else {
                Failure::new(
                    900,
                    format!(
                        "the chapter 13 checker rejected this program: {}",
                        e.detail
                    ),
                    "Report this compiler bug. Build without --chapter13 meanwhile.",
                )
            };
            loaded.report_chapter13(&error, failure, options.json)
        })?;
    // the `needs` entries and proof names that no proof, written or found,
    // uses (RFC 0050 U2): the filled program shows every proof
    let warnings = proverb_elab::from_typed::unused_entries(
        checked.store(),
        checked.program(),
        &source.origins,
        &|file, node| loaded.files[file as usize].span_of(node),
    );
    for (file, d) in &warnings {
        crate::pipeline::diagnostic(&loaded.files[*file as usize], d, options.json);
    }
    if !warnings.is_empty() && !options.json {
        eprintln!("{}", crate::warning_count(warnings.len()));
    }
    if options.deny_warnings && !warnings.is_empty() {
        eprintln!("{}", crate::denied_warnings(warnings.len()));
        return Err(Failure::reported());
    }
    let policy = options.specialization();
    let unsupported = |e: proverb_erase::Error| {
        let failure = Failure::new(
            900,
            format!(
                "the chapter 13 path cannot compile this program yet: {}",
                e.message
            ),
            "Build without --chapter13.",
        );
        loaded.report_chapter13(&e, failure, options.json)
    };
    let executable;
    let mut ordinary;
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
            .map_err(|e| Failure::new(902, e, "Use a defined, ordinary main returning unit or u32, with no arguments or caller obligations."))?;
        executable = timings
            .measure("chapter13-erase", || {
                entry.erase(options.target, policy, options.threads)
            })
            .map_err(unsupported)?;
        (executable.program(), Some(executable.entry()))
    } else {
        ordinary = timings
            .measure("chapter13-erase", || {
                erase_with(&checked, options.target, policy, options.threads)
            })
            .map_err(unsupported)?;
        // Only publish checked definitions. Backend preparation still
        // validates the C interface, including duplicate and reserved names.
        for f in &mut ordinary.functions {
            if f.linkage == proverb_erase::Linkage::C
                && f.body.is_some()
                && let Some(name) = source.exports.get(&f.name)
            {
                f.linkage = proverb_erase::Linkage::Export(name.clone());
            }
        }
        (&ordinary, None)
    };
    let artifact = emit(ir, entry, loaded, options, timings, toolchain)?;
    if let Some(path) = &options.trust_report {
        // Write only after the selected artifact passed backend validation.
        // The filled program and its store are the pair used by Checked13.
        timings.measure("write-trust-report", || {
            let entry = source.main.as_deref().filter(|_| options.needs_entry());
            let report = proverb_core::chapter13::terms::with_store(&mut st, || {
                chapter13_report(&joined, options, entry, source, loaded)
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
    source: &Chapter13,
    loaded: &Loaded,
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
        let origin = origins.get(name)?;
        let file = loaded.files.get(origin.file as usize)?;
        let span = file.span_of(origin.decl.0);
        Some(json!({
            "input": origin.file,
            "start": span.start,
            "end": span.end,
            "reason": file.trust_reason(origin.decl.0),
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
    let mut assumptions = Vec::new();
    for (name, sig) in &program.trusted {
        assumptions
            .push(json!({"name": name, "kind": "trusted", "signature_json": signature(sig), "source": declared_at(name)}));
    }
    let mut grants = Vec::new();
    for (name, sig) in &program.fns {
        if Some(name.as_str()) == entry {
            grants.extend(sig.needs.iter().map(|n| json!(n.ty)));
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

/// The backend half of a build: an IR program, and its entry for an
/// executable, to the requested artifact.
fn emit(
    ir: &proverb_erase::Program,
    entry: Option<proverb_codegen::Entry<'_>>,
    loaded: &Loaded,
    options: &Options,
    timings: &mut Timings,
    toolchain: Option<&Toolchain>,
) -> Result<Option<PathBuf>> {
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
                    let result = proverb_backend_llvm::emit_for_cpu(
                        &prepared,
                        &native,
                        entry,
                        options.target_cpu.unwrap_or_default(),
                    )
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
                        gcc(&[], &object, &exe, "linking")
                    } else {
                        let cc = std::env::var_os("CC").unwrap_or_else(|| "cc".into());
                        tool(
                            Command::new(cc)
                                .arg(&object)
                                .args(&extra_objects)
                                .arg("-o")
                                .arg(&exe),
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
    loaded: &Loaded,
    scratch: &Scratch,
    timings: &mut Timings,
) -> Result<Vec<PathBuf>> {
    use crate::cache::{NativeStencils, encode};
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
    let (mut reused, mut recomputed) = (0, 0);
    let (mut reused_functions, mut compiled_functions) = (0, 0);
    let mut files = Vec::new();
    for (module, functions) in groups {
        let part = proverb_backend_cranelift::ObjectPart {
            functions: &functions,
            defines_statics: module == GENERATED,
        };
        let entry = entry.filter(|e| functions.contains(&e.function()));
        let mut key = context.clone();
        encode(&mut key, &(module, entry.map(|e| e.function())));
        for &id in &functions {
            encode(&mut key, &(id, &program.functions[id]));
        }
        if part.defines_statics {
            encode(&mut key, &statics);
        }
        let path = loaded
            .cache
            .as_ref()
            .map(|cache| cache.object(key.finalize()));
        let cached = path.as_ref().and_then(|path| {
            timings.measure("native-object-cache-read", || crate::cache::read(path))
        });
        let bytes = if let Some(bytes) = cached {
            reused += 1;
            bytes
        } else {
            recomputed += 1;
            let stencils = loaded
                .cache
                .as_ref()
                .map(|cache| NativeStencils { cache, module });
            let output = proverb_backend_cranelift::emit_part(
                prepared,
                native,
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
            reused_functions += output.reused_functions;
            compiled_functions += output.compiled_functions;
            if let Some(path) = path {
                timings.measure("native-object-cache-write", || {
                    crate::cache::write(&path, &output.object)
                });
            }
            output.object
        };
        files.push(scratch.write(&format!("module-{module}.o"), bytes)?);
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
