//! The defaults of generic parameters, checked where they are declared
//! (`gen.param.default.check`): a type default against its parameter's
//! class and bounds, with the other parameters abstract under theirs; a
//! const default against its parameter's type. A trait's default that
//! mentions `Self` is checked where it is taken, where `Self` is known.

use crate::check::int_value;
use crate::codes;
use crate::items::{
    Generic, GenericKind, Lower, Reader, Sigs, SomeAt, TraitApplication, last_segment, self_generic,
};
use crate::queries::{RequirementFailure, default_requirements};
use crate::revise::Row;
use crate::ty::{IntTy, Kind, Store, Ty, Types};
use proverb_resolve::{Def, FileId};
use proverb_syntax::{Diagnostic, Kind as K, Node};

/// One declaration's parameters, as its signature records them.
struct Declaration<'s> {
    row: Row,
    file: FileId,
    /// the parameters in scope; for a trait, `Self` first
    generics: Vec<Generic>,
    /// the first of them this declaration declares
    own: usize,
    bounds: &'s [TraitApplication],
    trait_scope: bool,
    self_ty: Option<Ty>,
    trait_context: Option<TraitApplication>,
}

/// The parameters of each declaration with a default that the passes over
/// every declaration still have to go through.
fn declarations<'s>(reader: &Reader<'_>, sigs: &'s Sigs, self_param: Ty) -> Vec<Declaration<'s>> {
    let defaults = |generics: &[Generic]| generics.iter().any(|g| g.default.is_some());
    let mut declarations = Vec::new();
    for adt in sigs.pending_adts().iter().map(|id| &sigs.adts[id]) {
        if !defaults(&adt.generics) {
            continue;
        }
        declarations.push(Declaration {
            row: Row::Adt(adt.item),
            file: adt.file,
            generics: adt.generics.clone(),
            own: 0,
            bounds: &adt.bounds,
            trait_scope: false,
            self_ty: None,
            trait_context: None,
        });
    }
    for id in sigs.pending_traits() {
        let tr = &sigs.traits[&id];
        if !defaults(&tr.generics) {
            continue;
        }
        let mut generics = vec![self_generic(tr.local)];
        generics.extend(tr.generics.iter().cloned());
        declarations.push(Declaration {
            row: Row::Trait(id),
            file: tr.file,
            generics,
            own: 1,
            bounds: &tr.bounds,
            trait_scope: true,
            self_ty: Some(self_param),
            trait_context: None,
        });
    }
    for i in sigs.pending_ids() {
        let f = &sigs.fns[i];
        if !defaults(&f.generics) {
            continue;
        }
        let declared = reader
            .node(f.file, f.node)
            .child(K::Generics)
            .map_or(0, |g| {
                g.children().filter(|p| p.child(K::Ident).is_some()).count()
            });
        declarations.push(Declaration {
            row: Row::Function(i),
            file: f.file,
            generics: f.generics.clone(),
            own: f.generics.len().saturating_sub(declared),
            bounds: &f.bounds,
            trait_scope: f.trait_owner.is_some(),
            self_ty: f.self_ty,
            trait_context: f
                .trait_owner
                .and_then(|id| f.bounds.iter().find(|b| b.interface == id).cloned())
                .or_else(|| {
                    f.owner
                        .and_then(|id| sigs.impls[id.0 as usize].application())
                }),
        });
    }
    // the same order at any number of threads
    declarations.sort_by_key(|d| (d.file.0, d.generics.get(d.own).map_or(0, |g| g.decl)));
    declarations
}

/// Lower the default of every type parameter in its declaration's scope,
/// into `sigs.defaults`.
pub(crate) fn lower(reader: &Reader<'_>, sigs: &mut Sigs) {
    let self_param = sigs.interner.mk(Kind::Param(0));
    let mut work = Vec::new();
    for d in declarations(reader, sigs, self_param) {
        for g in &d.generics[d.own..] {
            if let Some(node) = g.default
                && (g.kind == GenericKind::Type || g.counts)
            {
                work.push((
                    d.file,
                    d.generics.clone(),
                    d.self_ty,
                    d.trait_context.clone(),
                    g.decl,
                    node,
                    g.kind,
                ));
            }
        }
    }
    let Sigs {
        target,
        interner,
        short_heads,
        aliases,
        defaults,
        ..
    } = sigs;
    for (file, generics, self_ty, trait_context, decl, node, kind) in work {
        let mut scratch = Vec::new();
        let mut lower = Lower {
            heads: short_heads,
            reader,
            target: *target,
            interner: &mut *interner,
            file,
            generics: &generics,
            scoped_indices: None,
            value_params: Vec::new(),
            body_locals: false,
            field_params: Vec::new(),
            components: Vec::new(),
            own_indices: Vec::new(),
            keep_own_indices: false,
            self_ty,
            diags: &mut scratch,
            aliases,
            expanding: Vec::new(),
            binders: Vec::new(),
            extra_bounds: &[],
            trait_context,
            short_queries: vec![],
            filled: None,
            equalities: Vec::new(),
            some: SomeAt::No,
        };
        let node = reader.node(file, node);
        let ty = if kind == GenericKind::Const {
            lower.const_argument(node)
        } else {
            lower.ty(node)
        };
        defaults.insert((file, decl), ty);
    }
}

pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    let mut types = Types::new(&sigs.interner);
    let self_param = types.mk(Kind::Param(0));
    for d in &declarations(reader, sigs, self_param) {
        for index in d.own..d.generics.len() {
            let _row = sigs.report_reads.note(d.row);
            if let Some(diagnostic) = default_error(reader, sigs, &mut types, d, index) {
                out.push((d.file, diagnostic));
            }
        }
    }
    out
}

fn default_error(
    reader: &Reader<'_>,
    sigs: &Sigs,
    types: &mut Types<'_>,
    d: &Declaration<'_>,
    index: usize,
) -> Option<Diagnostic> {
    let p = &d.generics[index];
    let tree = reader.tree(d.file);
    let default = tree.node(p.default?);
    let text = reader.text(d.file);
    let written = default.text(text);
    match p.kind {
        GenericKind::Const if p.counts => {
            let earlier = &d.generics[..index];
            match crate::count::read(reader, sigs.target, earlier, d.file, default) {
                Err(crate::count::NoCount::Wrong(d)) => Some(*d),
                _ => None,
            }
        }
        GenericKind::Const => {
            let declared = tree.node(p.decl);
            const_default_error(reader, sigs, d.file, declared, default, written)
        }
        GenericKind::Logical => None,
        GenericKind::Type => {
            if let Some(error) = p.logical_argument_error(reader, d.file, default) {
                return Some(error);
            }
            let ty = *sigs.defaults.get(&(d.file, p.decl))?;
            // `Self` is known where the default is taken, and the default is
            // checked there (`gen.param.default.check`)
            if d.trait_scope && mentions(types, ty, 0) {
                return None;
            }
            // the parameter's bounds, with the default in its place
            let own = Kind::Param(index as u32);
            let mut place: Vec<Ty> = (0..d.generics.len())
                .map(|i| types.mk(Kind::Param(i as u32)))
                .collect();
            place[index] = ty;
            let (required, assumed): (Vec<_>, Vec<_>) = d
                .bounds
                .iter()
                .cloned()
                .partition(|b| types.kind(b.receiver) == own);
            let goals: Vec<TraitApplication> = required
                .iter()
                .map(|b| TraitApplication {
                    interface: b.interface,
                    receiver: ty,
                    arguments: b
                        .arguments
                        .iter()
                        .map(|&t| types.subst(t, &place))
                        .collect(),
                })
                .collect();
            let failure = default_requirements(
                reader,
                sigs,
                &*types,
                (d.file, &d.generics, &assumed),
                d.trait_scope,
                index,
                ty,
                &goals,
            )
            .ok()??;
            let requirement = match failure {
                RequirementFailure::Copy(_) => "Copy".to_string(),
                RequirementFailure::Discard(_) => "Discard".to_string(),
                RequirementFailure::Send(_) => "Send".to_string(),
                RequirementFailure::Endless(i) => {
                    let name = &reader.resolved().world.item(goals[i].interface).name;
                    let written = format!("`{written}: {name}`");
                    return Some(crate::founded::endless(&written, default.span()));
                }
                RequirementFailure::Bound(i) => {
                    let name = &reader.resolved().world.item(goals[i].interface).name;
                    bound_text(reader, d.file, p, goals[i].interface).unwrap_or(name.clone())
                }
                RequirementFailure::TypeArgument(_) => {
                    return Some(
                        Diagnostic::new(
                            codes::GENERIC_REQUIREMENT,
                            format!("`{written}`, the default of `{}`, is not a valid type here", p.name),
                            default.span(),
                            "its own requirements are not met",
                        )
                        .help("satisfy the bounds of the type, with the parameters before it abstract"),
                    );
                }
            };
            Some(
                Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    format!(
                        "`{written}`, the default of `{}`, does not satisfy `{requirement}`",
                        p.name
                    ),
                    default.span(),
                    format!("not known to satisfy `{requirement}`"),
                )
                .also(tree.node(p.decl).span(), format!("`{}` requires `{requirement}`", p.name))
                .help("a default is checked with the parameters before it abstract under their bounds; choose a default that meets the bound"),
            )
        }
    }
}

/// Whether a type mentions the generic parameter `i`.
pub(crate) fn mentions(types: &Types<'_>, t: Ty, i: u32) -> bool {
    match types.kind(t) {
        Kind::Param(j) => j == i,
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => {
            types.list(l).iter().any(|&t| mentions(types, t, i))
        }
        Kind::Associated(_, _, l, own) => types
            .list(l)
            .iter()
            .chain(types.list(own))
            .any(|&t| mentions(types, t, i)),
        Kind::Slice(e) | Kind::Lent(e, _) | Kind::Entry(e, _) => mentions(types, e, i),
        Kind::Array(a, b) | Kind::Arrow(a, b) => mentions(types, a, i) || mentions(types, b, i),
        Kind::FnPtr(l, r, _) => {
            types.list(l).iter().any(|&t| mentions(types, t, i)) || mentions(types, r, i)
        }
        _ => false,
    }
}

/// The bound as written on the parameter, if it names `interface`.
fn bound_text(
    reader: &Reader<'_>,
    file: FileId,
    p: &Generic,
    interface: proverb_resolve::ItemId,
) -> Option<String> {
    let tree = reader.tree(file);
    p.bound_nodes.iter().find_map(|&b| {
        let path = tree.node(b).child(K::PathType)?;
        let last = last_segment(path)?;
        (reader.def(file, last.index()) == Some(Def::Item(interface)))
            .then(|| path.text(reader.text(file)).to_string())
    })
}

/// A const default is a value of its parameter's type.
fn const_default_error(
    reader: &Reader<'_>,
    sigs: &Sigs,
    file: FileId,
    name: Node<'_>,
    default: Node<'_>,
    written: &str,
) -> Option<Diagnostic> {
    // `const N: T = default`: the type follows the name
    let declared = {
        let tree = reader.tree(file);
        // the parameter node is the name's parent; find the type after `:`
        let param = tree.all().find(|n| {
            n.kind() == K::ConstParam && n.child(K::Ident).map(|i| i.index()) == Some(name.index())
        })?;
        param.child(K::PathType)?
    };
    let ty = IntTy::from_name(last_segment(declared)?.text(reader.text(file)))?;
    let (negative, literal) = match default.kind() {
        K::Lit => (false, default),
        K::PrefixExpr if default.child(K::Minus).is_some() => {
            (true, default.children().find(|c| c.kind() == K::Lit)?)
        }
        _ => return None,
    };
    let (value, _) = int_value(literal.child(K::Int)?.text(reader.text(file)))?;
    if ty.fits_literal(value, negative, sigs.target) {
        return None;
    }
    Some(
        Diagnostic::new(
            codes::LITERAL_RANGE,
            format!("`{written}` is not a value of `{}`", ty.name()),
            default.span(),
            format!("out of the range of `{}`", ty.name()),
        )
        .note(format!(
            "the values of `{}` are {} to {}",
            ty.name(),
            ty.min(sigs.target),
            ty.max(sigs.target)
        )),
    )
}
