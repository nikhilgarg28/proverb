//! The source solver sees type heads, their fields and trait obligations.
//! Index equality is structural. Only binders and lexical scope keys enter
//! the solver, never terms that require evaluating a proof or a body.
use proverb_resolve::ItemId;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    Var(String),
    Scope(u32, ItemId),
    /// Part `j` of a tuple key, as the compiler's tuple scope reads its
    /// components' keys (`gen.scope.tuple`).
    Part(usize, Box<Term>),
    /// a named logical constant
    Constant(ItemId),
    Number(u64),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    Val,
    Shr,
    Mut,
}

/// What a type in a function pointer type's list is there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Slot {
    Param(Mode),
    Needs(Mode),
    Gives(Mode),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Param(String),
    Apply(String, Vec<Ty>, Vec<Term>),
    Assoc(String, Box<Ty>, Vec<Ty>, Vec<Term>, String, Vec<Term>),
    Bool,
    Unit,
    Named(String),
    Ptr(Box<Ty>),
    Static(Box<Ty>),
    /// its length stands as a type argument does
    Array(Box<Ty>, Box<Ty>),
    /// a const argument
    Number(u64),
    Slice(Box<Ty>),
    FnPtr(Vec<(Slot, Ty)>, Box<Ty>),
    ExternFn(Vec<Ty>, Box<Ty>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeParameter {
    pub name: String,
    pub asked: Asked,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TraitApplication {
    pub name: String,
    pub receiver: Ty,
    pub types: Vec<Ty>,
    pub indices: Vec<Term>,
}


/// A class a type is asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    Copy,
    Discard,
    Literal,
}

impl Class {
    pub fn name(self) -> &'static str {
        match self {
            Class::Copy => "Copy",
            Class::Discard => "Discard",
            Class::Literal => "Literal",
        }
    }
}

/// The classes a parameter or an associated type asks for.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Asked {
    pub copy: bool,
    pub discard: bool,
    pub literal: bool,
}

impl Asked {
    /// The first of them that a type of the classes `has` lacks.
    pub fn missing(self, has: super::environment::Classes) -> Option<Class> {
        [
            (Class::Copy, self.copy && !has.copy),
            (Class::Discard, self.discard && !has.discard),
            (Class::Literal, self.literal && !has.literal),
        ]
        .into_iter()
        .find_map(|(class, missing)| missing.then_some(class))
    }
}

pub struct AssociatedDecl {
    pub name: String,
    pub indices: Vec<String>,
    pub asked: Asked,
    pub bounds: Vec<TraitApplication>,
}
pub struct AssociatedDefinition {
    pub name: String,
    pub indices: Vec<String>,
    pub value: Ty,
}
pub struct TraitDecl {
    pub fungible: bool,
    pub name: String,
    pub parameters: Vec<TypeParameter>,
    pub indices: Vec<String>,
    pub bounds: Vec<TraitApplication>,
    pub associated: Vec<AssociatedDecl>,
    /// `Typed` (`logic.typeid`): met by a type's structure, not by
    /// implementations.
    pub typed: bool,
}
pub struct ImplDecl {
    /// The source implementation it encodes; none for one the compiler
    /// provides (`gen.scope.tuple`, `perm.fungible.builtin`).
    pub source: Option<crate::ImplId>,
    pub name: String,
    pub parameters: Vec<TypeParameter>,
    pub indices: Vec<String>,
    pub bounds: Vec<TraitApplication>,
    pub application: TraitApplication,
    pub associated: Vec<AssociatedDefinition>,
    /// the positions of the projected bounds in `bounds`
    /// (`core.check.impl.founded`): almost always none
    pub projected: Vec<usize>,
    /// the parameters that only a binding fixes, in the order they are
    /// fixed, each with the associated type it stands for
    pub fixed: Vec<(String, Ty)>,
}
pub struct StructDecl {
    pub name: String,
    pub fields: Vec<(String, Ty)>,
    pub copy: bool,
    pub linear: bool,
    /// Declared `Literal`, which each of its fields must be too
    /// (`types.class.literal`).
    pub literal: bool,
    /// Implements `Drop`: `Discard` whatever its fields are
    /// (`values.drop.discharges`).
    pub drops: bool,
    /// No tag says which field it holds (`types.union`), so it is `Discard`
    /// only where each has no cleanup (`values.drop.union`).
    pub union: bool,
}
pub struct GenericStructDecl {
    pub parameters: Vec<TypeParameter>,
    pub indices: Vec<String>,
    pub bounds: Vec<TraitApplication>,
    pub definition: StructDecl,
}
pub struct GenericPermissionDecl {
    pub name: String,
    pub parameters: Vec<TypeParameter>,
    pub indices: Vec<String>,
    pub bounds: Vec<TraitApplication>,
    pub discard: bool,
}
#[derive(Default)]
pub struct Declarations {
    pub(super) base: Option<std::sync::Arc<super::Shared>>,
    pub atoms: Vec<StructDecl>,
    pub structs: Vec<GenericStructDecl>,
    pub traits: Vec<TraitDecl>,
    pub impls: Vec<ImplDecl>,
    pub permissions: Vec<GenericPermissionDecl>,
}
impl Declarations {
    pub fn atom(&self, name: &str) -> Option<&StructDecl> {
        self.atoms
            .iter()
            .find(|a| a.name == name)
            .or_else(|| self.base.as_ref()?.program.atom(name))
    }
    pub fn structure(&self, name: &str) -> Option<&GenericStructDecl> {
        self.structs
            .iter()
            .find(|d| d.definition.name == name)
            .or_else(|| {
                let b = self.base.as_ref()?;
                Some(&b.program.structs[*b.structs.get(name)?])
            })
    }
    pub fn interfaces(&self) -> impl Iterator<Item = &TraitDecl> {
        self.traits
            .iter()
            .chain(self.base.iter().flat_map(|b| &b.program.traits))
    }
    pub fn candidates<'a>(&'a self, a: &TraitApplication) -> impl Iterator<Item = &'a ImplDecl> {
        let mut indexed = None;
        let mut other = &[][..];
        if let Some(b) = &self.base {
            if !b.by_receiver.is_empty()
                && let Ty::Apply(name, ..) = &a.receiver
            {
                indexed = b
                    .by_receiver
                    .get(name)
                    .map(|ids| ids.iter().map(|i| &b.program.impls[*i]));
            } else {
                other = &b.program.impls;
            }
        }
        self.impls
            .iter()
            .chain(other)
            .chain(indexed.into_iter().flatten())
    }
}
