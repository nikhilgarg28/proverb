//! Type checking of runtime code: what type each expression has, and
//! whether the program uses each value as its type allows.
//!
//! The input is what name resolution made. Signatures are read first, once,
//! and are then only read: no body's check depends on another's, so bodies
//! are checked in parallel. What this stage does and leaves to later
//! stages is written out in `TYPES.md`.

mod associated;
mod check;
pub mod codes;
mod coherence;
mod foreign;
pub mod items;
mod queries;
pub mod replay;
pub mod ty;

pub use check::{Body, BodyCall, BodyLocal, Lending};
pub use items::{
    AdtKind, AdtSig, AssociatedSig, FnId, FnSig, Generic, GenericKind, ImplId, ImplSig, Mode, Sigs,
};
pub use queries::{
    class_evidence, class_evidence_in_body, implementation_dependencies, unsupported_supertrait,
};
pub use ty::{IntTy, Kind, List, Std, Ty, View};

use items::Reader;
use proverb_resolve::{FileId, Resolved, in_parallel};
use proverb_syntax::{Diagnostic, Source, Span};
use replay::SourceKey;

/// What type checking found in one file.
#[derive(Default)]
pub struct FileTypes {
    /// the file's type errors, in the order of the text
    pub diags: Vec<Diagnostic>,
    /// each local of a checked body, with where it is declared and its
    /// type as found; kept only by `check_with_locals`
    pub locals: Vec<(Span, String, String)>,
}

pub struct Checked {
    /// one per file of the resolved world
    pub files: Vec<FileTypes>,
    /// the signatures every body was checked against
    pub sigs: Sigs,
    /// one per function of `sigs`: the types found in its body, if they
    /// were kept and it has a body that was checked
    pub bodies: Vec<Option<Body>>,
    /// Present for bodies checked with source artifact reuse.
    revisions: Vec<Option<replay::BodyRevisions>>,
    revision_inputs: Option<replay::Revisions>,
    /// Per-module archive buckets for typed and lowered bodies.
    pub replay_slots: Vec<usize>,
}

impl Checked {
    pub fn scalar_revision(&self, id: FnId) -> Option<replay::Revision> {
        self.revisions.get(id.0 as usize).copied().flatten()?.scalar
    }

    /// Scalar hits do not need the graph-specific revision. Build it on
    /// demand if a downstream stage needs the full checking context.
    pub fn exact_revision(&self, resolved: &Resolved, id: FnId) -> Option<replay::Revision> {
        let keys = self.revisions.get(id.0 as usize).copied().flatten()?;
        keys.exact.or_else(|| {
            let inputs = self.revision_inputs.as_ref()?;
            Some(inputs.body(resolved, &self.sigs.fns[id.0 as usize], id))
        })
    }
}

/// Check the bodies of every function of the packages on `threads` threads
/// (0: as many as the machine has).
pub fn check(resolved: &Resolved, threads: usize) -> Checked {
    run(
        resolved,
        threads,
        false,
        proverb_target::Target::host(),
        None,
    )
    .0
}

/// `check`, keeping the type found for each expression and local: for
/// `Checked::dump` and for elaboration.
pub fn check_with_locals(resolved: &Resolved, threads: usize) -> Checked {
    run(
        resolved,
        threads,
        true,
        proverb_target::Target::host(),
        None,
    )
    .0
}

/// Check with explicit target assumptions; the result retains them for elaboration.
pub fn check_for_target(
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
) -> Checked {
    run(resolved, threads, locals, target, None).0
}

/// Reuse clean declaration shards and body checks. Diagnostics are always
/// computed for dirty items using their current source locations.
pub fn check_with_cache(
    resolved: &Resolved,
    threads: usize,
    target: proverb_target::Target,
    cache: &dyn replay::SourceCache,
) -> (Checked, SourceReuse) {
    run(resolved, threads, true, target, Some(cache))
}

#[derive(Default)]
pub struct SourceReuse {
    pub signatures: replay::Reuse,
    pub bodies: replay::Reuse,
}

fn run(
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
    cache: Option<&dyn replay::SourceCache>,
) -> (Checked, SourceReuse) {
    let revision_inputs = cache.map(|_| replay::Revisions::new(resolved, target));
    let incremental = cache.zip(revision_inputs.as_ref());
    let (mut sigs, signatures) = if incremental.is_some() {
        items::collect_with_cache(resolved, threads, incremental)
    } else {
        (items::collect(resolved, threads), replay::Reuse::default())
    };
    sigs.target = target;
    let reader = Reader { resolved };
    let (cycle_errors, rejected) = associated::cycles(&reader, &sigs);
    sigs.diags.extend(cycle_errors);
    sigs.invalid_associated_traits = rejected;
    let foreign = foreign::Values::new(&sigs);
    let reference = |name| {
        sigs.adts.iter().find_map(|(&id, declaration)| {
            if resolved.world.is_std_item(id, "lifetime", name) {
                declaration
                    .generics
                    .first()?
                    .opaque_index
                    .map(|key| (id, key))
            } else {
                None
            }
        })
    };
    let cx = check::Cx {
        foreign: &foreign,
        reader,
        sigs: &sigs,
        shared_reference: reference("Ref"),
        mutable_reference: reference("RefMut"),
        locals,
    };
    let slots = cache
        .map(|_| replay::function_slots(&sigs))
        .unwrap_or_default();
    let results = in_parallel(sigs.fns.len(), threads, |i| {
        let id = FnId(i as u32);
        let Some((cache, revisions)) = incremental else {
            return (check::check_fn(&cx, id), None);
        };
        let signature = &sigs.fns[i];
        let file = resolved.world.file(signature.file);
        let decl = file.parsed.tree.node(signature.node);
        if decl.child(proverb_syntax::Kind::Block).is_none() {
            return (check::check_fn(&cx, id), None);
        }
        let started = std::time::Instant::now();
        let portable = replay::ScalarReplay::new(resolved, &sigs, signature);
        let read = |key, portable| {
            let wire = cache.read("typed-body", signature.file.0 as usize, slots[i], key)?;
            replay::decode_body(&sigs, decl, &wire, portable)
        };
        if let Some(portable) = &portable
            && let Some(body) = read(SourceKey::Scalar(portable.revision), Some(portable))
        {
            let keys = replay::BodyRevisions {
                exact: None,
                scalar: Some(portable.revision),
            };
            return (body, Some((keys, Some(Some(started.elapsed())))));
        }
        let exact = revisions.body(resolved, signature, id);
        let mut keys = replay::BodyRevisions {
            exact: Some(exact),
            scalar: None,
        };
        if signature.logic {
            return (check::check_fn(&cx, id), Some((keys, None)));
        }
        let key = SourceKey::Graph(exact);
        if let Some(body) = read(key, None) {
            return (body, Some((keys, Some(Some(started.elapsed())))));
        }
        let body = check::check_fn(&cx, id);
        let counted = body.body.is_some() || !body.diags.is_empty();
        if let Some(portable) = &portable
            && let Some(wire) = replay::encode_body(&sigs, decl, &body, Some(portable))
        {
            keys.scalar = Some(portable.revision);
            cache.write(
                "typed-body",
                signature.file.0 as usize,
                slots[i],
                SourceKey::Scalar(portable.revision),
                wire,
            );
        } else if let Some(wire) = replay::encode_body(&sigs, decl, &body, None) {
            cache.write("typed-body", signature.file.0 as usize, slots[i], key, wire);
        }
        (body, counted.then_some((keys, Some(None))))
    });
    let mut files: Vec<FileTypes> = resolved
        .world
        .files
        .iter()
        .map(|_| FileTypes::default())
        .collect();
    for (file, d) in &sigs.diags {
        files[file.0 as usize].diags.push(d.clone());
    }
    for (file, d) in classes(&cx.reader, &sigs)
        .into_iter()
        .chain(own_clashes(&cx.reader, &sigs))
        .chain(coherence::check(&cx.reader, &sigs))
        .chain(foreign::types(&cx.reader, &foreign))
    {
        files[file.0 as usize].diags.push(d);
    }
    let mut bodies = Vec::with_capacity(results.len());
    let mut body_reuse = replay::Reuse::default();
    let mut revisions = if incremental.is_some() {
        Vec::with_capacity(results.len())
    } else {
        vec![]
    };
    for (f, (r, status)) in sigs.fns.iter().zip(results) {
        if let Some((_, Some(hit))) = status {
            body_reuse.record(hit);
        }
        if incremental.is_some() {
            revisions.push(status.map(|(key, _)| key));
        }
        for (file, d) in r.diags {
            files[file.0 as usize].diags.push(d);
        }
        files[f.file.0 as usize].locals.extend(r.locals);
        bodies.push(r.body);
    }
    for f in &mut files {
        f.diags.sort_by_key(|d| d.primary.span.start);
        // a declaration's error is found at each use that expands it
        f.diags.dedup();
        f.locals.sort_by_key(|(s, _, _)| s.start);
    }
    (
        Checked {
            files,
            sigs,
            bodies,
            revisions,
            revision_inputs,
            replay_slots: slots,
        },
        SourceReuse {
            signatures,
            bodies: body_reuse,
        },
    )
}

impl Checked {
    /// Every error, as text, in the order of the files.
    pub fn render(&self, resolved: &Resolved) -> String {
        let mut out = String::new();
        for (types, file) in self.files.iter().zip(&resolved.world.files) {
            let source = Source::new(&file.path, &file.text);
            for d in &types.diags {
                out.push_str(&proverb_syntax::render_text(&source, d));
                out.push('\n');
            }
        }
        out
    }

    pub fn errors(&self) -> usize {
        self.files.iter().map(|f| f.diags.len()).sum()
    }

    /// Each local and its type, one to a line: for tests and for
    /// `proverb check --types`.
    pub fn dump(&self, resolved: &Resolved) -> String {
        let mut out = String::new();
        for (types, file) in self.files.iter().zip(&resolved.world.files) {
            if types.locals.is_empty() {
                continue;
            }
            let source = Source::new(&file.path, &file.text);
            out.push_str(&format!("{}:\n", file.path));
            for (span, name, ty) in &types.locals {
                let (line, col) = source.line_col(span.start);
                out.push_str(&format!("  {line}:{col} {name}: {ty}\n"));
            }
        }
        out
    }
}

/// Whether values of a type may be used by value any number of times.
/// `None`: not known here.
fn copy(sigs: &Sigs, adt: &AdtSig, t: Ty) -> Option<bool> {
    let i = &sigs.interner;
    match i.global_kind(t) {
        Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char => Some(true),
        Kind::Std(Std::Ptr, _) => Some(true),
        Kind::Tuple(l) => i
            .global_list(l)
            .iter()
            .map(|t| copy(sigs, adt, *t))
            .try_fold(true, |all, c| c.map(|c| all && c)),
        Kind::Array(e, _) => copy(sigs, adt, e),
        Kind::Adt(id, _) => sigs.adts.get(&id).map(|a| a.copy),
        Kind::Param(p) => adt.generics.get(p as usize).map(|g| g.copy),
        _ => None,
    }
}

/// Whether values of a type must be used exactly once
/// (`types.class.discard`). `None`: not known here.
fn linear(sigs: &Sigs, t: Ty) -> Option<bool> {
    let i = &sigs.interner;
    match i.global_kind(t) {
        Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char | Kind::Str => Some(false),
        Kind::Std(Std::Ptr, _) => Some(false),
        // a tuple or an array is linear when a part is
        Kind::Tuple(l) => {
            let mut any = Some(false);
            for t in i.global_list(l) {
                match linear(sigs, *t) {
                    Some(true) => return Some(true),
                    None => any = None,
                    Some(false) => {}
                }
            }
            any
        }
        Kind::Array(e, _) | Kind::Slice(e) => linear(sigs, e),
        // linear when declared so, or when a `?Discard` parameter is given a
        // linear type (`types.class.discard.param`)
        Kind::Adt(id, l) => {
            let a = sigs.adts.get(&id)?;
            if a.not_discard {
                return Some(true);
            }
            let mut any = Some(false);
            for (g, t) in a.generics.iter().zip(i.global_list(l)) {
                if !g.maybe_linear {
                    continue;
                }
                match linear(sigs, *t) {
                    Some(true) => return Some(true),
                    None => any = None,
                    Some(false) => {}
                }
            }
            any
        }
        // a `?Discard` parameter does not count (`types.class.discard.param`)
        Kind::Param(_) => Some(false),
        _ => None,
    }
}

/// What the class a struct or enum declares requires of its fields
/// (`types.class.copy`, `types.class.discard.fields`).
fn classes(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    let mut adts: Vec<&AdtSig> = sigs.adts.values().collect();
    adts.sort_by_key(|a| a.item.0);
    for adt in adts {
        if adt.logical || adt.kind == AdtKind::Union {
            continue;
        }
        let parts: Vec<(&str, Span, Ty, bool)> = adt
            .fields
            .iter()
            .map(|f| (f.name.as_str(), f.span, f.ty, f.logical && !f.proof))
            .chain(adt.variants.iter().flat_map(|v| {
                v.payload
                    .iter()
                    .map(move |t| (v.name.as_str(), v.span, *t, false))
            }))
            .collect();
        let shown = |t: Ty| show(reader, sigs, adt, t);
        if adt.copy {
            for (name, span, ty, logical) in &parts {
                let bad = if *logical {
                    Some("holds a non-copyable logical value or permission".to_string())
                } else if copy(sigs, adt, *ty) == Some(false) {
                    Some(format!("is `{}`, which is not `Copy`", shown(*ty)))
                } else {
                    None
                };
                if let Some(why) = bad {
                    let what = if adt.kind == AdtKind::Enum {
                        "variant"
                    } else {
                        "field"
                    };
                    out.push((
                        adt.file,
                        Diagnostic::new(
                            codes::COPY_FIELD,
                            format!("`{}` is declared `Copy`, and its {what} `{name}` {why}", adt.name),
                            *span,
                            format!("this {what} is not `Copy`"),
                        )
                        .also(adt.class_span, "declared `Copy` here")
                        .note("a `Copy` type is used by value any number of times, so each of its parts must be"),
                    ));
                }
            }
        }
        let linear_parts: Vec<&(&str, Span, Ty, bool)> = parts
            .iter()
            .filter(|(_, _, ty, logical)| !logical && linear(sigs, *ty) == Some(true))
            .collect();
        let drops =
            sigs.impls_of.get(&adt.item).into_iter().flatten().find(
                |i| matches!(&sigs.impls[i.0 as usize].interface, Some((_, n)) if n == "Drop"),
            );
        match (linear_parts.first(), adt.not_discard, drops) {
            (Some((name, span, ty, _)), false, None) => {
                let what = if adt.kind == AdtKind::Enum {
                    "variant"
                } else {
                    "field"
                };
                let d = Diagnostic::new(
                    codes::LINEAR_FIELD,
                    if adt.kind == AdtKind::Enum {
                        format!(
                            "`{}` holds a linear value in its {what} `{name}`, and neither declares `!Discard` nor implements `Drop`",
                            adt.name
                        )
                    } else {
                        format!(
                            "`{}` has a linear {what} `{name}`, and neither declares `!Discard` nor implements `Drop`",
                            adt.name
                        )
                    },
                    *span,
                    format!("`{}` must be used exactly once", shown(*ty)),
                )
                .note("a value of a linear type cannot be dropped, so neither can one that holds it unless its `Drop` consumes it; linearity is not inferred from fields");
                // with no class written, the change is mechanical
                let d = if adt.class_span == name_span(reader, adt) {
                    d.fix(
                        format!("declare `{}` linear too", adt.name),
                        Span::at(adt_name_end(reader, adt)),
                        ": !Discard",
                    )
                } else {
                    d.help(format!(
                        "declare `{}` linear too, with `!Discard` in its class",
                        adt.name
                    ))
                };
                let d = d.help(format!(
                    "or implement `Drop` for `{}` and consume `{name}` there",
                    adt.name
                ));
                out.push((adt.file, d));
            }
            (_, true, Some(i)) => {
                let imp = &sigs.impls[i.0 as usize];
                let at = reader.tree(imp.file).node(imp.node).span();
                let d = Diagnostic::new(
                    codes::LINEAR_FIELD,
                    format!("`{}` is declared `!Discard` and also implements `Drop`", adt.name),
                    adt.class_span,
                    "declared `!Discard` here",
                )
                .note("a value of a type declared `!Discard` never goes out of scope implicitly, so its `drop` would never run (`values.drop.discharges`)");
                let d = if imp.file == adt.file {
                    d.also(at, "and `Drop` is implemented here")
                } else {
                    let f = reader.resolved.world.file(imp.file);
                    d.related(
                        &Source::new(&f.path, &f.text),
                        at,
                        "and `Drop` is implemented here",
                    )
                };
                out.push((adt.file, d));
            }
            _ => {}
        }
    }
    out
}

/// Two own methods of a type with one name: an error at the later
/// (`mod.method.clash`). A type's own methods are those of its `impl`
/// blocks in the module that declares it, traits' included.
fn own_clashes(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let world = &reader.resolved.world;
    let mut out = Vec::new();
    let mut adts: Vec<(&proverb_resolve::ItemId, &Vec<items::ImplId>)> =
        sigs.impls_of.iter().collect();
    adts.sort_by_key(|(id, _)| id.0);
    for (adt, impls) in adts {
        let module = world.item(*adt).module;
        let mut seen: Vec<&items::FnSig> = Vec::new();
        for imp in impls {
            let imp = &sigs.impls[imp.0 as usize];
            if imp.interface.is_some()
                || (!world.organized_modules.contains_key(&module)
                    && world.file(imp.file).module != module)
            {
                continue;
            }
            for f in &imp.methods {
                let f = &sigs.fns[f.0 as usize];
                match seen.iter().find(|g| g.name == f.name) {
                    Some(first) => {
                        let mut d = Diagnostic::new(
                            codes::METHOD_CLASH,
                            format!(
                                "`{}` already has a method named `{}`",
                                world.item(*adt).name,
                                f.name
                            ),
                            f.name_span,
                            "a second method of this name",
                        );
                        d = if first.file == f.file {
                            d.also(first.name_span, "the first")
                        } else {
                            let other = world.file(first.file);
                            d.related(
                                &Source::new(&other.path, &other.text),
                                first.name_span,
                                "the first",
                            )
                        };
                        d = d
                            .note("ordinary methods in the type's own module must have distinct names; trait members retain their trait application identity")
                            .help("rename one of them");
                        out.push((f.file, d));
                    }
                    None => seen.push(f),
                }
            }
        }
    }
    out
}

fn name_span(reader: &Reader<'_>, adt: &AdtSig) -> Span {
    reader.resolved.world.item(adt.item).name_span
}

/// Where a class would be written: after the name and its generics.
fn adt_name_end(reader: &Reader<'_>, adt: &AdtSig) -> u32 {
    let item = reader.resolved.world.item(adt.item);
    let decl = reader.tree(item.file).node(item.node);
    decl.child(proverb_syntax::Kind::Generics)
        .map_or(item.name_span.end, |g| g.span().end)
}

fn show(reader: &Reader<'_>, sigs: &Sigs, adt: &AdtSig, t: Ty) -> String {
    let i = &sigs.interner;
    let list = |l| -> Vec<String> {
        i.global_list(l)
            .iter()
            .map(|t| show(reader, sigs, adt, *t))
            .collect()
    };
    match i.global_kind(t) {
        Kind::Int(n) => n.name().to_string(),
        Kind::Float(w) => format!("f{w}"),
        Kind::Bool => "bool".to_string(),
        Kind::Char => "char".to_string(),
        Kind::Str => "str".to_string(),
        Kind::Tuple(l) => format!("({})", list(l).join(", ")),
        Kind::Array(e, Some(n)) => format!("[{}; {n}]", show(reader, sigs, adt, e)),
        Kind::Array(e, None) => format!("[{}; _]", show(reader, sigs, adt, e)),
        Kind::Slice(e) => format!("[{}]", show(reader, sigs, adt, e)),
        Kind::Adt(id, l) => {
            let name = &reader.resolved.world.item(id).name;
            let args = list(l);
            if args.is_empty() {
                name.clone()
            } else {
                format!("{name}<{}>", args.join(", "))
            }
        }
        Kind::Std(s, l) => format!("{}<{}>", s.name(), list(l).join(", ")),
        Kind::Param(p) => adt
            .generics
            .get(p as usize)
            .map_or_else(|| "_".to_string(), |g| g.name.clone()),
        _ => "_".to_string(),
    }
}
