//! The owned subset has no observable allocator or capacity. A value
//! stays in Rust storage for its whole life, even while C holds the handle.
use crate::host::Records;
use proverb_typed::{DeclKind, Ty, TyId, TypedDecl};

fn named(d: &TypedDecl, t: TyId, expected: &str) -> bool {
    matches!(d.ty(t), Ty::Adt {path, args, indices} if d.path_of(*path) == expected && indices.is_empty() && args.is_empty())
}

fn container(d: &TypedDecl, t: TyId, expected: &str) -> Option<TyId> {
    let Ty::Adt {
        path,
        args,
        indices,
    } = d.ty(t)
    else {
        return None;
    };
    let [element, allocator] = args.as_slice() else {
        return None;
    };
    (d.path_of(*path) == expected
        && indices.is_empty()
        && named(d, *allocator, "std::alloc::Malloc"))
    .then_some(*element)
}

// Only elements with no destructor or other observable storage behavior.
// Parameters occur only in private helpers called with mapped vectors.
pub fn vector(d: &TypedDecl, t: TyId, records: &Records<'_>) -> Option<TyId> {
    container(d, t, "std::vec::Vec").filter(|v| match d.ty(*v) {
        Ty::Int(_) | Ty::Param(_) => true,
        Ty::Adt {
            path,
            args,
            indices,
        } if args.is_empty() && indices.is_empty() => records
            .get(d.path_of(*path))
            .is_some_and(|decl| plain(decl)),
        _ => false,
    })
}

pub fn plain(d: &TypedDecl) -> bool {
    matches!(&d.kind, DeclKind::Struct(s) if
        !s.linear && !s.drops && !s.logical && !s.tuple && !s.c_abi && !s.foreign_object &&
        s.type_params.is_empty() && s.indices.is_empty() && s.fields.iter().all(|f| !f.public && matches!(d.ty(f.ty), Ty::Int(_) | Ty::Bool)))
}

pub fn host_only(d: &TypedDecl, f: &proverb_typed::FnDecl, records: &Records<'_>) -> bool {
    restricted(d, f.ret, records) || f.params.iter().any(|p| restricted(d, p.ty, records))
}

fn restricted(d: &TypedDecl, t: TyId, records: &Records<'_>) -> bool {
    match d.ty(t) {
        Ty::Adt { path, args, .. } => {
            records.get(d.path_of(*path)).is_some_and(
                |decl| matches!(&decl.kind, DeclKind::Struct(s) if s.linear || s.foreign_object),
            ) || args.iter().any(|a| restricted(d, *a, records))
        }
        Ty::Tuple(ts) => ts.iter().any(|a| restricted(d, *a, records)),
        _ => false,
    }
}

pub fn owned_record(d: &TypedDecl, records: &Records<'_>) -> bool {
    let DeclKind::Struct(s) = &d.kind else {
        return false;
    };
    ((s.derived_drop && !s.linear) || (s.linear && !s.drops))
        && !s.copy
        && !s.c_abi
        && !s.logical
        && !s.tuple
        && !s.foreign_object
        && s.type_params.is_empty()
        && s.indices.is_empty()
        && s.fields.iter().any(|f| vector(d, f.ty, records).is_some())
        && s.fields.iter().all(|f| {
            !f.public
                && (matches!(d.ty(f.ty), Ty::Int(_) | Ty::Bool)
                    || vector(d, f.ty, records).is_some()
                    || s.linear && crate::host::handle(d, f.ty, records).is_some())
        })
}

pub fn owned<'a>(d: &'a TypedDecl, t: TyId, records: &Records<'_>) -> Option<&'a str> {
    let Ty::Adt {
        path,
        args,
        indices,
    } = d.ty(t)
    else {
        return None;
    };
    let path = d.path_of(*path);
    (args.is_empty() && indices.is_empty() && owned_record(records.get(path)?, records))
        .then_some(path)
}

pub fn boxed(d: &TypedDecl, t: TyId, records: &Records<'_>) -> Option<TyId> {
    container(d, t, "std::boxed::Box").filter(|v| owned(d, *v, records).is_some())
}

fn permissions(d: &TypedDecl, t: TyId, mutable: bool) -> bool {
    match d.ty(t) {
        Ty::Tuple(ts) => ts.iter().all(|t| permissions(d, *t, mutable)),
        Ty::Adt {
            path,
            args,
            indices,
        } if indices.is_empty() && d.path_of(*path) == "foundation::perm::Merged" => {
            args.iter().all(|t| permissions(d, *t, mutable))
        }
        _ => mutable && named(d, t, "std::alloc::Malloc"),
    }
}

// The result of try_box owns either the allocation or the original
// value. Proverb derives Drop for Result, so both sides must pass the
// same check even when or_abort immediately consumes it.
fn mapped_drop(d: &TypedDecl, t: TyId, records: &Records<'_>) -> bool {
    match d.ty(t) {
        Ty::Int(_) | Ty::Bool => true,
        Ty::Tuple(ts) => ts.iter().all(|v| mapped_drop(d, *v, records)),
        Ty::Adt {
            path,
            args,
            indices,
        } if d.path_of(*path) == "foundation::result::Result"
            && indices.is_empty()
            && args.len() == 2 =>
        {
            args.iter().all(|v| mapped_drop(d, *v, records))
        }
        _ => {
            crate::host::handle(d, t, records).is_some()
                || owned(d, t, records).is_some()
                || vector(d, t, records).is_some()
                || boxed(d, t, records).is_some()
        }
    }
}

pub fn drops(d: &TypedDecl, records: &Records<'_>) -> crate::Result<()> {
    for ty in &d.undropped {
        if !restricted(d, *ty, records) || !mapped_drop(d, *ty, records) {
            return Err("unsupported linear value".into());
        }
    }
    for drop in &d.drops {
        if !mapped_drop(d, drop.ty, records) {
            return Err(
                "only integer buffers and records with derived Drop can own storage here".into(),
            );
        }
        if !permissions(d, drop.needs, false) || !permissions(d, drop.needs_mut, true) {
            return Err(
                "dropping this value requires a permission other than ambient Malloc".into(),
            );
        }
        if !matches!(d.ty(drop.gives), Ty::Tuple(ts) if ts.is_empty()) {
            return Err("dropping this value gives a permission that Rust cannot return".into());
        }
    }
    Ok(())
}
