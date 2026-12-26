//! The pointers of places in logical code (`asm.mem.address`): how they are
//! named, and the entries of a signature for those it names
//! (`core.place.ptr.param`).

use super::t;
use proverb_core::chapter13 as c;
use proverb_store::terms::Store;
use std::collections::BTreeSet;

/// What is known of the address of a named pointer is a fact whose name
/// starts so. No name in source has a `$`.
pub(super) const ADDRESS: &str = "address";

/// Whether the fact `h` is what is known of an address.
pub(super) fn is_address(h: &str) -> bool {
    h.strip_prefix('$').is_some_and(|h| h.starts_with(ADDRESS))
}

/// The name of the pointer of `root.way`, for all of a body. No name in
/// source has a parenthesis.
fn written<'a>(root: &str, way: impl Iterator<Item = &'a str>) -> String {
    let mut name = root.to_owned();
    for f in way {
        name.push('.');
        name.push_str(f);
    }
    name.push_str(".ptr()");
    name
}

/// The name of the pointer of `p`, where the variable and the way to the part
/// say which place it is. An element has none: its index may change.
pub(super) fn name(p: &c::Place) -> Option<String> {
    let (mut p, mut way) = (p, vec![]);
    loop {
        match p {
            c::Place::Loc { x } => return Some(written(x, way.into_iter().rev())),
            c::Place::Field { p: base, f } => {
                way.push(f.as_str());
                p = base;
            }
            _ => return None,
        }
    }
}

/// The same for a place of the typed tree.
pub(super) fn name_of(place: &t::Expr, names: &[String]) -> Option<String> {
    let (mut e, mut way) = (place, vec![]);
    loop {
        match &e.kind {
            t::ExprKind::Local(x) => {
                return Some(written(&names[x.0 as usize], way.into_iter().rev()));
            }
            t::ExprKind::Field { base, field } => {
                way.push(field.as_str());
                e = base;
            }
            _ => return None,
        }
    }
}

/// The parameters of `f` whose pointers its signature names, by their
/// positions among those that are no proofs.
pub(super) fn named(d: &t::TypedDecl, f: &t::FnDecl) -> Vec<(usize, Vec<String>)> {
    let params = f.params.iter().filter(|p| !t::is_evidence(&d.tys, p.ty));
    let params: Vec<t::LocalId> = params.map(|p| p.local).collect();
    let position = |x: &t::LocalId| params.iter().position(|y| y == x);
    let pointers = f.pointers.iter();
    pointers
        .filter_map(|(x, way)| Some((position(x)?, way.clone())))
        .collect()
}

/// The parameters of the instruction `f` whose form its signature names, as
/// [`named`] gives those of the pointers, each with the type `Operand`.
pub(super) fn formed(d: &t::TypedDecl, f: &t::FnDecl) -> Vec<(usize, String)> {
    let params = f.params.iter().filter(|p| !t::is_evidence(&d.tys, p.ty));
    let params: Vec<t::LocalId> = params.map(|p| p.local).collect();
    let operand = |ty: &t::TyId| match &d.tys[ty.0 as usize] {
        t::Ty::Adt { path, .. } => Some(d.path_of(*path).to_owned()),
        _ => None,
    };
    let forms = f.forms.iter();
    forms
        .filter_map(|(x, ty)| Some((params.iter().position(|y| y == x)?, operand(ty)?)))
        .collect()
}

/// The name of the form of the parameter `x` in a signature.
pub(super) fn form_name(x: &str) -> String {
    format!("operand!({x})")
}

/// The `needs` entry for the form of the parameter `x` (`core.asm.form`).
pub(super) fn form_entry(x: &str, ty: c::LogicalTy) -> c::NeedsParam {
    c::NeedsParam {
        name: form_name(x),
        ty,
        place: None,
        form: Some(x.to_owned()),
    }
}

/// `q.addr()` as a number, for the name `q` of a pointer.
pub(super) fn address_number(q: &str) -> c::TmTree {
    let at = c::tree::app(
        c::tree::c("Ptr.virtual", &[]),
        c::TmTree::Var { x: q.to_owned() },
    );
    c::tree::int_model_of(64, false, at)
}

/// The `needs` entries for the pointers that the signature of `f` names.
pub(super) fn entries(st: &mut Store, f: &t::FnDecl, names: &[String]) -> Vec<c::NeedsParam> {
    let pointer = c::tree::id(st, &c::tree::c("Ptr", &[]));
    let entry = |(x, way): &(t::LocalId, Vec<String>)| {
        let x = &names[x.0 as usize];
        c::NeedsParam {
            name: written(x, way.iter().map(String::as_str)),
            ty: c::LogicalTy::Ty { r#type: pointer },
            place: Some((x.clone(), way.clone())),
            form: None,
        }
    };
    f.pointers.iter().map(entry).collect()
}

/// The pointers that a body starts with.
pub(super) fn of_signature(sig: &c::FnSig) -> BTreeSet<String> {
    let entries = sig.needs.iter().filter(|q| q.place.is_some());
    entries.map(|q| q.name.clone()).collect()
}
