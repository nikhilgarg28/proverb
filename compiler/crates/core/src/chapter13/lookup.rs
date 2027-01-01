//! Declarations found by name, and implementations also by trait and receiver,
//! without a search through the program.

use super::snaps::SnapDecl;
use super::{
    ConstDecl, ConstValue, EnumDecl, Impl, Program, StaticDecl, StructDecl, TraitDecl, Ty,
};
use crate::intern::FxHasher;
use crate::layered::{Keyed, LayeredVec};
use crate::proof_kernel::{Definition, Inductive};
use std::hash::{Hash, Hasher};

fn key(parts: impl Hash) -> u64 {
    let mut hasher = FxHasher::default();
    parts.hash(&mut hasher);
    // its high bits are the well mixed ones
    hasher.finish().rotate_left(26)
}

/// The key of a row that is found by this name.
pub fn name_key(name: &str) -> u64 {
    key(name)
}

/// A declaration that programs refer to by name.
pub trait Named: Keyed + Clone {
    fn name(&self) -> &str;
}

macro_rules! named {
    ($($declaration:ty),*) => {$(
        impl Keyed for $declaration {
            fn key(&self) -> u64 {
                key(self.name.as_str())
            }
        }
        impl Named for $declaration {
            fn name(&self) -> &str {
                &self.name
            }
        }
    )*};
}
named!(
    StructDecl, EnumDecl, SnapDecl, TraitDecl, StaticDecl, ConstDecl
);

impl Keyed for ConstValue {
    fn key(&self) -> u64 {
        key(self.r#const.name.as_str())
    }
}

impl Keyed for Inductive {
    fn key(&self) -> u64 {
        key(self.name.as_str())
    }
    fn other_keys(&self) -> impl Iterator<Item = u64> {
        self.ctors.iter().map(|ctor| key(ctor.name.as_str()))
    }
}
impl Keyed for Definition {
    fn key(&self) -> u64 {
        key(self.name.as_str())
    }
}
impl Named for Inductive {
    fn name(&self) -> &str {
        &self.name
    }
}

/// The inductive type with the constructor of this name, and which of its
/// constructors that is.
pub(super) fn constructor<'a>(
    rows: &'a LayeredVec<Inductive>,
    name: &str,
) -> Option<(&'a Inductive, usize)> {
    rows.with_key(key(name))
        .find_map(|i| Some((i, i.ctors.iter().position(|ctor| ctor.name == name)?)))
}

/// The first declaration of this name.
pub fn declared<'a, T: Named>(rows: &'a LayeredVec<T>, name: &str) -> Option<&'a T> {
    rows.with_key(key(name)).find(|d| d.name() == name)
}

/// Where the first declaration of this name stands.
pub fn position<T: Named>(rows: &LayeredVec<T>, name: &str) -> Option<usize> {
    let mut named = rows.positions_with_key(key(name));
    named.find(|&i| rows[i].name() == name)
}

/// The struct or enum a type is of. Every other type has none: a parameter,
/// which can be any type, and the built-in ones, of which there are few.
fn nominal(t: &Ty) -> Option<&str> {
    match t {
        Ty::Named { name, .. } => Some(name),
        _ => None,
    }
}

impl Keyed for Impl {
    fn key(&self) -> u64 {
        key((self.r#trait.as_str(), nominal(&self.ty)))
    }
    fn other_keys(&self) -> impl Iterator<Item = u64> {
        [key(self.r#trait.as_str()), key(self.name.as_str())].into_iter()
    }
}
impl Named for Impl {
    fn name(&self) -> &str {
        &self.name
    }
}

impl Program {
    /// The values that the table has for the constant `name`.
    pub(super) fn values_of<'a, 'b>(
        &'a self,
        name: &'b str,
    ) -> impl Iterator<Item = &'a ConstValue> + use<'a, 'b> {
        (self.const_values.with_key(key(name))).filter(move |v| v.r#const.name == *name)
    }

    /// Where the static of this name stands.
    pub(super) fn static_position(&self, name: &str) -> Option<usize> {
        (self.statics.positions_with_key(key(name))).find(|&i| self.statics[i].name == name)
    }

    /// The implementations of the trait `i` whose receiver could match
    /// `receiver`: a pattern that is a struct or enum matches only that
    /// struct or enum, and any other pattern is among these.
    pub fn implementations<'a, 'b>(
        &'a self,
        i: &'b str,
        receiver: &Ty,
    ) -> impl Iterator<Item = &'a Impl> + use<'a, 'b> {
        let nominal = nominal(receiver);
        let named = nominal.map(|name| self.impls.with_key(key((i, Some(name)))));
        let others = self.impls.with_key(key((i, None::<&str>)));
        named
            .into_iter()
            .flatten()
            .chain(others)
            .filter(move |m| m.r#trait == i)
    }
    /// The implementations of the trait `i`.
    pub(super) fn implementations_of<'a, 'b>(
        &'a self,
        i: &'b str,
    ) -> impl Iterator<Item = &'a Impl> + use<'a, 'b> {
        let of = self.impls.with_key(key(i));
        of.filter(move |m| m.r#trait == i)
    }
    /// The implementations that could apply to one type with `new`, itself
    /// among them.
    pub(super) fn overlap_candidates<'a>(
        &'a self,
        new: &'a Impl,
    ) -> Box<dyn Iterator<Item = &'a Impl> + 'a> {
        match new.ty {
            // for a parameter, those of every type
            Ty::Param { .. } => Box::new(self.implementations_of(&new.r#trait)),
            _ => Box::new(self.implementations(&new.r#trait, &new.ty)),
        }
    }
}
