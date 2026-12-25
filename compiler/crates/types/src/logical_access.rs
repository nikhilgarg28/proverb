//! Body authority after resolving an ordinary call (logic.unfold.context).
//! The receiver comparison is about the outer constructor, independent of
//! its arguments. Keep constructor kinds disjoint without numeric tags.
use crate::{Checked, IntTy, Kind, Std, Ty};
use proverb_resolve::{ModuleId, World};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constructor {
    Declaration(u32),
    /// the structural model of a struct, tuple-struct or enum, a nominal
    /// logical type of its own (`types.logical.model`, RFC 0044 T6)
    StructuralModel(u32),
    Tuple(usize),
    Integer(IntTy),
    Float(u8),
    Bool,
    Char,
    Str,
    Array,
    Slice,
    Std(Std),
    Nat,
    LogicInt,
    Prop,
    FnPtr(bool),
}

impl Constructor {
    pub(crate) fn of(
        sigs: &crate::items::Sigs,
        store: &impl crate::ty::Store,
        t: Ty,
    ) -> Option<Self> {
        // Structural models have their own nominal identity. Opening
        // their members does not grant access to the carrier's members.
        if let Some(ty) = crate::projection::structural_source(sigs, store, t)
            && let Kind::Adt(id, _) = store.kind(ty)
        {
            return Some(Self::StructuralModel(id.0));
        }
        Some(match store.kind(t) {
            Kind::Adt(id, _) => Self::Declaration(id.0),
            Kind::Tuple(list) => Self::Tuple(store.len(list)),
            Kind::Int(ty) => Self::Integer(ty),
            Kind::Float(w) => Self::Float(w),
            Kind::Bool => Self::Bool,
            Kind::Char => Self::Char,
            Kind::Str => Self::Str,
            Kind::Array(..) => Self::Array,
            Kind::Slice(_) => Self::Slice,
            Kind::Std(s, _) => Self::Std(s),
            Kind::Nat => Self::Nat,
            Kind::LogicInt => Self::LogicInt,
            Kind::Prop => Self::Prop,
            Kind::FnPtr(_, _, ext) => Self::FnPtr(ext),
            _ => return None,
        })
    }
}

pub fn constructor(checked: &Checked, ty: Ty) -> Option<Constructor> {
    let interner = &checked.sigs.interner;
    Constructor::of(&checked.sigs, interner, ty)
}

#[derive(Clone, Copy)]
pub struct Context {
    pub module: ModuleId,
    pub receiver: Option<Constructor>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Denied {
    Receiver,
    Module,
}

pub fn access(world: &World, caller: Context, owner: Context) -> Result<(), Denied> {
    if owner.receiver.is_some_and(|r| caller.receiver != Some(r)) {
        Err(Denied::Receiver)
    } else if !world.is_descendant(owner.module, caller.module) {
        Err(Denied::Module)
    } else {
        Ok(())
    }
}
