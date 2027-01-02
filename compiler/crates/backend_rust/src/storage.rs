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

pub fn vector(d: &TypedDecl, t: TyId) -> Option<TyId> {
    container(d, t, "std::vec::Vec").filter(|v| matches!(d.ty(*v), Ty::Int(_)))
}

pub fn owned_record(d: &TypedDecl) -> bool {
    let DeclKind::Struct(s) = &d.kind else {
        return false;
    };
    s.derived_drop
        && !s.linear
        && !s.copy
        && !s.c_abi
        && !s.logical
        && !s.tuple
        && !s.foreign_object
        && s.type_params.is_empty()
        && s.indices.is_empty()
        && s.fields.iter().any(|f| vector(d, f.ty).is_some())
        && s.fields.iter().all(|f| {
            !f.public && (matches!(d.ty(f.ty), Ty::Int(_) | Ty::Bool) || vector(d, f.ty).is_some())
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
    (args.is_empty() && indices.is_empty() && owned_record(records.get(path)?)).then_some(path)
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

pub fn drops(d: &TypedDecl, records: &Records<'_>) -> bool {
    d.drops.iter().all(|drop| {
        (owned(d, drop.ty, records).is_some()
            || vector(d, drop.ty).is_some()
            || boxed(d, drop.ty, records).is_some())
            && permissions(d, drop.needs, false)
            && permissions(d, drop.needs_mut, true)
            && matches!(d.ty(drop.gives),Ty::Tuple(ts) if ts.is_empty())
    })
}
