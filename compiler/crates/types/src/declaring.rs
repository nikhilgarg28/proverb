//! Uses of declaring macros (RFC 0016, `macro.fn.tier`,
//! `macro.use.attribute`): `#[derive(m)]` on a struct or enum, where `m` is
//! a macro, and the *declaring closure*, the code those uses run, which is
//! checked before the rest of the package.

use crate::codes;
use crate::items::{AdtKind, FnId, Reader, Sigs, last_segment};
use crate::ty::Kind;
use crate::ty::Store as _;
use proverb_resolve::{Def, FileId, ItemId, Resolved};
use proverb_syntax::{Diagnostic, Kind as K};

/// A use of a declaring macro: `#[derive(m)]` on `subject`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeriveUse {
    /// where the attribute is written, and the node of `m` in it
    pub file: FileId,
    pub node: u32,
    /// the struct or enum it is written on
    pub subject: ItemId,
    /// the macro
    pub r#macro: FnId,
}

/// The subject kind a declaring macro's first parameter takes, by its
/// language item, and the word for it.
const SUBJECTS: [(&str, AdtKind, &str); 1] = [("macros.struct", AdtKind::Struct, "struct")];

/// The declaration results of a declaring macro, by language item.
const DECLARING: [&str; 3] = ["macros.items", "macros.impl", "macros.struct"];

/// The derive macro of each trait that has one, from the declarations
/// `derive X using m;` (`macro.derive`), and why each that cannot be one
/// is rejected: `X` is not a trait, or is declared in another package, or
/// has one already; `m` is not a macro whose result is `Impl<S: X>`.
pub(crate) fn derive_macros(
    reader: &Reader<'_>,
    sigs: &Sigs,
) -> (crate::ty::FastMap<ItemId, FnId>, Vec<(FileId, Diagnostic)>) {
    let world = &reader.resolved().world;
    let mut found: crate::ty::FastMap<ItemId, FnId> = crate::ty::FastMap::default();
    // where each trait's was declared, for a second one's report
    let mut at: crate::ty::FastMap<ItemId, proverb_syntax::Span> = crate::ty::FastMap::default();
    let mut diags = Vec::new();
    for i in 0..world.files.len() {
        let file = FileId(i as u32);
        let root = reader.node(file, 0);
        for d in root.children().filter(|c| c.kind() == K::DeriveItem) {
            let paths: Vec<_> = d.children().filter(|c| c.kind() == K::PathType).collect();
            let [interface, r#macro] = paths.as_slice() else {
                continue;
            };
            let def = |p: proverb_syntax::Node<'_>| {
                last_segment(p).and_then(|n| reader.def(file, n.index()))
            };
            let reject = |what: String, at: proverb_syntax::Span, label: &str| {
                (
                    file,
                    Diagnostic::new(codes::MACRO_DERIVE_DECLARATION, what, at, label.to_string())
                        .note("`derive X using m;` makes the macro `m`, whose result is `Impl<S: X>`, the derive macro of the trait `X`, in the package that declares `X`"),
                )
            };
            let trait_name = interface.text(reader.text(file)).to_string();
            let macro_name = r#macro.text(reader.text(file)).to_string();
            let t = match def(*interface) {
                Some(Def::Item(t))
                    if world.item(t).kind == proverb_resolve::ItemKind::Interface =>
                {
                    t
                }
                Some(Def::Unresolved) | None => continue,
                Some(_) => {
                    diags.push(reject(
                        format!("`{trait_name}` is not a trait"),
                        interface.span(),
                        "not a trait",
                    ));
                    continue;
                }
            };
            let package = |f: FileId| world.module(world.file(f).module).package;
            if package(world.item(t).file) != package(file) {
                diags.push(reject(
                    format!(
                        "the derive macro of `{trait_name}` is declared where `{trait_name}` is"
                    ),
                    d.span(),
                    "another package than the trait's",
                ));
                continue;
            }
            let m = match def(*r#macro) {
                Some(Def::Item(id)) => sigs
                    .fn_of_item
                    .get(&id)
                    .copied()
                    .filter(|f| sigs.fns[f.0 as usize].is_macro),
                Some(Def::Unresolved) | None => continue,
                Some(_) => None,
            };
            let Some(m) = m else {
                diags.push(reject(
                    format!("`{macro_name}` is not a macro"),
                    r#macro.span(),
                    "not a macro",
                ));
                continue;
            };
            if sigs.fns[m.0 as usize]
                .declares
                .as_ref()
                .map(|a| a.interface)
                != Some(t)
            {
                diags.push(reject(
                    format!("the result of `{macro_name}` is not `Impl<S: {trait_name}>`"),
                    r#macro.span(),
                    "does not implement the trait",
                ));
                continue;
            }
            if let Some(&first) = at.get(&t) {
                diags.push((
                    file,
                    Diagnostic::new(
                        codes::MACRO_DERIVE_DECLARATION,
                        format!("`{trait_name}` has a derive macro already"),
                        d.span(),
                        "a second derive macro",
                    )
                    .also(first, "the first")
                    .note("a trait has at most one derive macro"),
                ));
                continue;
            }
            at.insert(t, d.span());
            found.insert(t, m);
        }
    }
    (found, diags)
}

/// Every `#[derive(m)]` of a macro, in the order of the items, and why
/// each that cannot be one is rejected (`macro.use.attribute`).
pub(crate) fn uses(
    reader: &Reader<'_>,
    sigs: &Sigs,
) -> (Vec<DeriveUse>, Vec<(FileId, Diagnostic)>) {
    let world = &reader.resolved().world;
    let mut subjects: Vec<ItemId> = sigs.adts.keys().copied().collect();
    subjects.sort_by_key(|id| id.0);
    let mut found = Vec::new();
    let (derivers, mut diags) = derive_macros(reader, sigs);
    for subject in subjects {
        let adt = &sigs.adts[&subject];
        let (file, node) = world.attributed(subject);
        let Some(list) = reader.node(file, node).child(K::Bounds) else {
            continue;
        };
        let text = reader.text(file);
        for bound in list.children().filter(|b| b.kind() == K::Bound) {
            let Some(path) = bound.child(K::PathType) else {
                continue;
            };
            let Some(last) = last_segment(path) else {
                continue;
            };
            let Some(Def::Item(id)) = reader.def(file, last.index()) else {
                continue;
            };
            // a trait is derived by its derive macro (`macro.derive`); the
            // compiler derives `Model`
            let f = if world.item(id).kind == proverb_resolve::ItemKind::Interface {
                if world.is_std_item(id, "logical", "Model") {
                    continue;
                }
                match derivers.get(&id) {
                    Some(&f) => f,
                    None => {
                        let name = last.text(reader.text(file));
                        diags.push((
                            file,
                            Diagnostic::new(
                                codes::NO_DERIVE_MACRO,
                                format!("`{name}` has no derive macro"),
                                path.span(),
                                "cannot be derived",
                            )
                            .note("a trait is derived by the macro its package names with `derive X using m;`")
                            .help(format!("write `impl {name} for {}`", adt.name)),
                        ));
                        continue;
                    }
                }
            } else {
                let Some(&f) = sigs.fn_of_item.get(&id) else {
                    continue;
                };
                f
            };
            let m = &sigs.fns[f.0 as usize];
            if !m.is_macro {
                continue;
            }
            let name = last.text(text);
            let reject = |what: String, label: &str, help: String| {
                let d = Diagnostic::new(
                    codes::MACRO_DERIVE_SUBJECT,
                    what,
                    path.span(),
                    label.to_string(),
                );
                // the macro's declaration, where it is in this file
                if m.file == file {
                    d.also(m.name_span, "the macro is declared here")
                } else {
                    d
                }
                .help(help)
            };
            let Some((params, result)) = &m.written else {
                continue;
            };
            let lang = |t| match sigs.interner.global_kind(t) {
                Kind::Adt(id, args) => Some((id, sigs.interner.global_list(args).to_vec())),
                _ => None,
            };
            let declaring = lang(*result)
                .is_some_and(|(id, _)| DECLARING.iter().any(|n| world.lang_item(n) == Some(id)));
            if !declaring {
                diags.push((
                    file,
                    reject(
                        format!("`{name}` is not a macro that declares"),
                        "a macro whose result is code",
                        format!(
                            "a derive uses a macro whose result is declarations, such as `Impl<S>`; use `{name}!(..)` where its code goes"
                        ),
                    ),
                ));
                continue;
            }
            let takes = params.first().and_then(|&p| lang(p)).and_then(|(id, args)| {
                let (_, kind, word) = SUBJECTS
                    .iter()
                    .find(|(n, _, _)| world.lang_item(n) == Some(id))?;
                matches!(args.as_slice(), [a] if matches!(sigs.interner.global_kind(*a), Kind::Param(_)))
                    .then_some((*kind, *word))
            });
            let Some((kind, word)) = takes else {
                diags.push((
                    file,
                    reject(
                        format!("`{name}` takes no declaration to derive from"),
                        "a macro with no subject",
                        "a derive's macro takes the item as its first parameter: `s: Struct<S>`"
                            .to_string(),
                    ),
                ));
                continue;
            };
            if kind != adt.kind {
                let is = match adt.kind {
                    AdtKind::Struct => "a struct",
                    AdtKind::Enum => "an enum",
                    AdtKind::Union => "a union",
                };
                diags.push((
                    file,
                    reject(
                        format!("`{name}` derives from a {word}, and `{}` is {is}", adt.name),
                        "not this kind of item",
                        format!("use `{name}` on a {word}"),
                    ),
                ));
                continue;
            }
            found.push(DeriveUse {
                file,
                node: path.index(),
                subject,
                r#macro: f,
            });
        }
    }
    (found, diags)
}

/// The declaring closure of `uses` (`macro.fn.tier`): the macros they use
/// and every function of the package those reach, found by checking each
/// body as it is reached, in rounds, on `threads` threads. Each function
/// with what its check found.
pub(crate) fn closure(
    cx: &crate::check::Cx<'_>,
    uses: &[DeriveUse],
    threads: usize,
) -> (Vec<FnId>, Vec<(FnId, crate::check::FnResult)>) {
    let sigs = cx.sigs;
    let world = &cx.reader.resolved().world;
    let mut seen = vec![false; sigs.fns.len()];
    let mut order = Vec::new();
    let mut found = Vec::new();
    // the standard library is checked with the compiler: its functions
    // are reached, never checked here
    let take = |f: FnId, seen: &mut Vec<bool>, next: &mut Vec<FnId>| {
        let i = f.0 as usize;
        if !std::mem::replace(&mut seen[i], true) && !world.beside_std(sigs.fns[i].file) {
            next.push(f);
        }
    };
    let mut round = Vec::new();
    for u in uses {
        take(u.r#macro, &mut seen, &mut round);
    }
    while !round.is_empty() {
        let results = proverb_resolve::in_parallel(round.len(), threads, |k| {
            crate::check::check_fn(cx, round[k])
        });
        let mut next = Vec::new();
        for (&f, r) in round.iter().zip(results) {
            for &(_, callee) in &r.callees {
                take(callee, &mut seen, &mut next);
            }
            if let Some(body) = &r.body {
                for call in body.calls.values() {
                    take(call.function, &mut seen, &mut next);
                }
                // an implementation a call selects: its members may run
                for imp in &body.implementations {
                    for &m in &sigs.impls[imp.0 as usize].methods {
                        take(m, &mut seen, &mut next);
                    }
                }
            }
            order.push(f);
            found.push((f, r));
        }
        round = next;
    }
    (order, found)
}

/// What a run of a use of a declaring macro gave: the template of its
/// macro it yields, by the order the macro's templates are written, with
/// the macro's own type parameters for the types it was given.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Run {
    /// the use, by its place in [`crate::Declaring::uses`]
    pub use_index: u32,
    pub template: u32,
    /// what it placed at each of the template's own splices, in order
    pub parts: Vec<Placed>,
    /// the requirements it stated (`macro.require`)
    pub requires: Vec<Required>,
}

/// A requirement a run stated (`macro.require`): the `call`th `require`
/// call of `owner`'s body, in the order written, was given the subject's
/// field `field`, whose type must meet the bound the call's target states.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Required {
    pub owner: FnId,
    pub call: u32,
    pub field: u32,
}

/// Whether each field a run required meets what is required of it, against
/// the implementations written and generated (`macro.require`): each that
/// does not is reported at the field, naming the macro.
pub(crate) fn requirements<'b>(
    reader: &Reader<'_>,
    sigs: &Sigs,
    uses: &[DeriveUse],
    runs: &[Run],
    body: &dyn Fn(FnId) -> Option<&'b crate::check::Body>,
) -> Vec<(FileId, Diagnostic)> {
    let world = &reader.resolved().world;
    let mut out = Vec::new();
    for run in runs {
        let Some(u) = uses.get(run.use_index as usize) else {
            continue;
        };
        let Some(adt) = sigs.adts.get(&u.subject) else {
            continue;
        };
        for r in &run.requires {
            let (Some(field), Some(b)) = (adt.fields.get(r.field as usize), body(r.owner)) else {
                continue;
            };
            let Some(&(_, some, binder)) = b.requires.get(r.call as usize) else {
                continue;
            };
            let mut tys = crate::ty::Types::with_local(&sigs.interner, b.local.clone());
            let Kind::Some(binders, _) = tys.kind(some) else {
                continue;
            };
            let Kind::Hidden(entries, _) = tys.kind(tys.at(binders, binder as usize)) else {
                continue;
            };
            let count = tys.len(binders);
            let witnesses = vec![field.ty; count];
            let entries: Vec<crate::ty::Ty> = tys.list(entries).to_vec();
            for e in entries {
                let Kind::Trait(interface, args) = tys.kind(e) else {
                    continue;
                };
                let arguments = tys
                    .list(args)
                    .to_vec()
                    .into_iter()
                    .map(|t| crate::items::instantiate(&mut tys, t, &witnesses, 0))
                    .collect();
                let wanted = crate::items::TraitApplication {
                    interface,
                    receiver: field.ty,
                    arguments,
                };
                let owner = &sigs.fns[r.owner.0 as usize];
                let met = crate::queries::parameter_requirements(
                    reader,
                    sigs,
                    &tys,
                    owner,
                    (owner.file, &[]),
                    &[],
                    std::slice::from_ref(&wanted),
                );
                if !matches!(met, Ok(crate::queries::CallEvidence::Missing(_))) {
                    continue;
                }
                let subject = world.item(u.subject);
                let shown = crate::show_in(reader, &tys, &[], field.ty);
                let name = &world.item(interface).name;
                let m = &sigs.fns[u.r#macro.0 as usize].name;
                let site = reader.node(u.file, u.node).span();
                let d = Diagnostic::new(
                    codes::MACRO_REQUIREMENT,
                    format!(
                        "`{}` of `{}` is a `{shown}`, which does not implement `{name}`",
                        field.name, subject.name
                    ),
                    field.span,
                    format!("`{m}` requires this field's type to implement `{name}`"),
                );
                let d = if u.file == subject.file {
                    d.also(site, format!("required by this use of `{m}`"))
                } else {
                    let other = world.file(u.file);
                    d.related(
                        &proverb_syntax::Source::new(&other.path, &other.text),
                        site,
                        format!("required by this use of `{m}`"),
                    )
                };
                out.push((
                    subject.file,
                    d.note(format!(
                        "`{m}` gives the fields it is given to code that uses `{name}` of them"
                    ))
                    .help(format!(
                        "implement `{name}` for `{shown}`, or do not derive `{m}` for `{}`",
                        subject.name
                    )),
                ));
            }
        }
    }
    out
}

/// What a run placed at a splice of a template of declarations
/// (`macro.value.decl`): a field of the subject, by its place, or its
/// type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Placed {
    FieldType(u32),
    Field(u32),
}

/// Enter what each run generates into `sigs` (`macro.fn.tier`, step 4):
/// an implementation of the subject with the template's methods, their
/// signatures read from the template with the macro's type parameter
/// standing for the subject. Their bodies are the template's, checked
/// with the macro. What cannot be generated yet is reported at the use.
pub(crate) fn inject(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    uses: &[DeriveUse],
    runs: &[Run],
) -> Vec<(FileId, Diagnostic)> {
    let mut diags = Vec::new();
    let from = sigs.impls.len();
    let aliases = std::mem::take(&mut sigs.aliases);
    for run in runs {
        let Some(u) = uses.get(run.use_index as usize) else {
            continue;
        };
        let at = reader.node(u.file, u.node).span();
        let not_built = |what: &str| {
            (
                u.file,
                Diagnostic::new(
                    codes::MACRO_NOT_BUILT,
                    what.to_string(),
                    at,
                    "not built yet",
                ),
            )
        };
        let m = sigs.fns[u.r#macro.0 as usize].clone();
        let adt = &sigs.adts[&u.subject];
        if !adt.generics.is_empty() {
            diags.push(not_built("a derive on a generic type is not built yet"));
            continue;
        }
        let subject_args = sigs.interner.mk_list(&[]);
        let subject = sigs.interner.mk(Kind::Adt(u.subject, subject_args));
        let decl = reader.node(m.file, m.node);
        let mut templates = Vec::new();
        if let Some(block) = decl.child(K::Block) {
            crate::typed_out::templates_in(block, &mut templates);
        }
        let Some(template) = templates.get(run.template as usize) else {
            continue;
        };
        // what the run placed at each of the template's own splices: in a
        // type, the type of the subject's field (`macro.value.decl`)
        let (splices, _) = crate::typed_out::own_parts(*template);
        let mut spliced = crate::ty::FastMap::default();
        for (splice, part) in splices.iter().zip(&run.parts) {
            if let Placed::FieldType(k) | Placed::Field(k) = *part
                && let Some(field) = adt.fields.get(k as usize)
            {
                spliced.insert(splice.index(), field.ty);
            }
        }
        let generated = crate::items::Generated {
            use_index: run.use_index,
            site: (u.file, u.node),
            r#macro: u.r#macro,
            subject: u.subject,
            template: run.template,
            identity: None,
        };
        let known_by = |sigs: &Sigs, node: u32| crate::items::Generated {
            identity: sigs
                .identities
                .generated(u.subject, (m.file, m.node), (m.file, node)),
            ..generated
        };
        // the macro's type parameters: the subject for the one its first
        // parameter takes (`s: Struct<S>`)
        let taken = subject_param(sigs, &m);
        let args: Vec<_> = (0..m.generics.len())
            .map(|i| {
                if Some(i) == taken {
                    subject
                } else {
                    sigs.interner.mk(Kind::Unknown)
                }
            })
            .collect();
        // the trait of `Impl<S: X>`, with the subject in place
        // (`macro.value.impl`)
        let declares = m.declares.as_ref().map(|d| crate::items::TraitApplication {
            interface: d.interface,
            receiver: subject,
            arguments: d
                .arguments
                .iter()
                .map(|&t| sigs.interner.subst(t, &args))
                .collect(),
        });
        for item in template.children().filter(|c| !c.is_token()) {
            let implements = item.child(K::For).is_some();
            if item.kind() != K::ImplItem
                || item.child(K::Generics).is_some()
                || implements != declares.is_some()
            {
                diags.push(not_built(
                    "a template that declares other than the implementation its macro's result names is not built yet",
                ));
                continue;
            }
            let interface = declares.as_ref().map(|d| {
                let written = item
                    .children()
                    .find(|c| crate::items::is_type_node(c.kind()))
                    .map_or_else(String::new, |p| p.text(reader.text(m.file)).to_string());
                (Def::Item(d.interface), written)
            });
            let id = crate::items::ImplId(sigs.impls.len() as u32);
            sigs.impls.push(crate::items::ImplSig {
                file: m.file,
                node: item.index(),
                self_ty: subject,
                interface,
                interface_args: declares.as_ref().map(|d| d.arguments.clone()),
                interface_indices: Vec::new(),
                generics: Vec::new(),
                bounds: Vec::new(),
                equalities: Vec::new(),
                methods: Vec::new(),
                associated: Vec::new(),
                generated: Some(known_by(sigs, item.index())),
            });
            let Some(list) = item.child(K::ItemList) else {
                continue;
            };
            for f in list.children().filter(|c| c.kind() == K::FnItem) {
                let fid = crate::items::function_spliced(
                    reader,
                    sigs,
                    &aliases,
                    m.file,
                    f,
                    &m.generics,
                    Some(subject),
                    Some(id),
                    declares.clone(),
                    Some(&spliced),
                );
                let known = known_by(sigs, f.index());
                let interner = &mut sigs.interner;
                let g = &mut sigs.fns[fid.0 as usize];
                for p in &mut g.params {
                    p.ty = interner.subst(p.ty, &args);
                }
                g.ret = interner.subst(g.ret, &args);
                g.written_receiver = g.written_receiver.map(|t| interner.subst(t, &args));
                g.generics.clear();
                g.generated = Some(known);
                g.visibility_file = u.file;
                sigs.impls[id.0 as usize].methods.push(fid);
            }
        }
    }
    sigs.aliases = aliases;
    crate::items::index_impls_from(sigs, from);
    diags
}

/// The type parameter of a declaring macro that its subject is: the `S`
/// of its first parameter, `s: Struct<S>`.
pub(crate) fn subject_param(sigs: &Sigs, m: &crate::items::FnSig) -> Option<usize> {
    let (params, _) = m.written.as_ref()?;
    let Kind::Adt(_, l) = sigs.interner.global_kind(*params.first()?) else {
        return None;
    };
    match sigs.interner.global_list(l) {
        [a] => match sigs.interner.global_kind(*a) {
            Kind::Param(i) => Some(i as usize),
            _ => None,
        },
        _ => None,
    }
}

/// Runs recorded by hand, for tests and the reference comparison, which
/// run no macro code: each line of `text` is `Subject macro template
/// part..`, the use of `macro` on the item named `Subject` yielding the
/// macro's template at that place among its templates, with what it
/// placed at each splice: `type:k`, the type of the subject's field `k`,
/// or `field:k`, that field. A line naming no use of `checked` is left
/// out.
pub fn recorded_runs(resolved: &Resolved, checked: &crate::Checked, text: &str) -> Vec<Run> {
    let Some(declaring) = &checked.declaring else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for line in text.lines() {
        let words: Vec<&str> = line.split_whitespace().collect();
        let [subject, m, template, ref parts @ ..] = words[..] else {
            continue;
        };
        let Ok(template) = template.parse() else {
            continue;
        };
        // `require:j:k`: the macro's `j`th `require` call was given the
        // field `k`
        let (requires, parts): (Vec<&str>, Vec<&str>) =
            parts.iter().partition(|p| p.starts_with("require:"));
        let parts: Option<Vec<Placed>> = parts
            .iter()
            .map(|p| match p.split_once(':')? {
                ("type", k) => Some(Placed::FieldType(k.parse().ok()?)),
                ("field", k) => Some(Placed::Field(k.parse().ok()?)),
                _ => None,
            })
            .collect();
        let Some(parts) = parts else {
            continue;
        };
        let found = declaring.uses.iter().position(|u| {
            resolved.world.item(u.subject).name == subject
                && checked.sigs.fns[u.r#macro.0 as usize].name == m
        });
        if let Some(i) = found {
            let owner = declaring.uses[i].r#macro;
            let requires = requires
                .iter()
                .filter_map(|p| {
                    let (call, field) = p.strip_prefix("require:")?.split_once(':')?;
                    Some(Required {
                        owner,
                        call: call.parse().ok()?,
                        field: field.parse().ok()?,
                    })
                })
                .collect();
            out.push(Run {
                use_index: i as u32,
                template,
                parts,
                requires,
            });
        }
    }
    out
}

/// The runs of the uses whose macro yields one template known without
/// running it (`Macro::fixed`): where nothing runs macro code, as in the
/// examples of the diagnostic pages, what those uses generate is still
/// known. A use of a macro that must run is left out.
pub fn fixed_runs(resolved: &Resolved, checked: &crate::Checked) -> Vec<Run> {
    let Some(declaring) = &checked.declaring else {
        return Vec::new();
    };
    let macros = crate::typed_out::macros(resolved, checked);
    let mut out = Vec::new();
    for (i, u) in declaring.uses.iter().enumerate() {
        let path = crate::typed_out::fn_path(resolved, &checked.sigs, u.r#macro);
        let Some(Ok(m)) = macros.get(&path) else {
            continue;
        };
        let Some(proverb_typed::Made::Template { template, .. }) = &m.fixed else {
            continue;
        };
        let k = template
            .strip_prefix(&format!("{path}::template#"))
            .and_then(|k| k.parse().ok());
        if let Some(template) = k {
            out.push(Run {
                use_index: i as u32,
                template,
                parts: Vec::new(),
                requires: Vec::new(),
            });
        }
    }
    out
}
