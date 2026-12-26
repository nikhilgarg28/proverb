//! The source solver sees type heads, their fields and trait obligations.
//! Index equality is structural. Only binders and lexical scope keys enter
//! the solver, never terms that require evaluating a proof or a body.
use crate::ty::Kind;
use proverb_resolve::ItemId;

/// A type or index parameter of the declaration that is asked about.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Param {
    /// a trait's `Self`
    Own,
    /// by position among the declared ones
    At(u32),
    /// a logical parameter that an associated type has of its own, by its
    /// declaring token
    Member(u32),
    /// The key of the `using` block at a node, when that key is of a
    /// logical type that is not opaque.
    Key(u32),
    /// an index argument that is no term here, which is only itself
    Unnamed(crate::ty::Ty),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    Var(Param),
    /// A lending scope's key, of an opaque logical type.
    Scope(u32, ItemId),
    /// A component of a tuple's key, what the scope at that component is
    /// entered at (`gen.scope.tuple`).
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

/// What a type is applied from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Data {
    Item(ItemId),
    Tuple,
    /// the logical arrow `A -> B`
    Arrow,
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
    Param(Param),
    Apply(Data, Vec<Ty>, Vec<Term>),
    /// a trait's associated type, by its member token, with the terms its
    /// own logical parameters stand for
    Assoc(ItemId, Box<Ty>, Vec<Ty>, Vec<Term>, u32, Vec<Term>),
    /// a primitive type, or a const argument: a kind that holds no other type
    Atom(Kind),
    Ptr(Box<Ty>),
    /// its length stands as a type argument does
    Array(Box<Ty>, Box<Ty>),
    Slice(Box<Ty>),
    FnPtr(Vec<(Slot, Ty)>, Box<Ty>),
    ExternFn(Vec<Ty>, Box<Ty>),
}

/// The outermost constructor of a type, what a trait's implementations are
/// found by.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Head {
    Data(Data, usize),
    Atom(Kind),
    Ptr,
    Array,
    Slice,
    FnPtr(usize),
    ExternFn(usize),
}

impl Ty {
    /// None for a parameter or a projection, which can be any type.
    pub fn head(&self) -> Option<Head> {
        Some(match self {
            Ty::Param(_) | Ty::Assoc(..) => return None,
            Ty::Apply(data, args, _) => Head::Data(*data, args.len()),
            Ty::Atom(kind) => Head::Atom(*kind),
            Ty::Ptr(_) => Head::Ptr,
            Ty::Array(..) => Head::Array,
            Ty::Slice(_) => Head::Slice,
            Ty::FnPtr(params, _) => Head::FnPtr(params.len()),
            Ty::ExternFn(params, _) => Head::ExternFn(params.len()),
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeParameter {
    pub name: Param,
    pub copy: bool,
    pub discard: bool,
    /// not marked `?Send`
    pub send: bool,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TraitApplication {
    pub interface: ItemId,
    pub receiver: Ty,
    pub types: Vec<Ty>,
    pub indices: Vec<Term>,
}

/// An associated type that a trait declares, with its own logical
/// parameters.
pub struct AssociatedDecl {
    pub token: u32,
    pub indices: Vec<Param>,
    pub copy: bool,
    pub discard: bool,
    /// not marked `?Send`
    pub send: bool,
    pub bounds: Vec<TraitApplication>,
}
pub struct TraitDecl {
    pub id: ItemId,
    /// `Self` is not marked `?Send`
    pub send: bool,
    pub fungible: bool,
    pub scope: bool,
    pub parameters: Vec<TypeParameter>,
    pub indices: Vec<Param>,
    pub bounds: Vec<TraitApplication>,
    pub associated: Vec<AssociatedDecl>,
    /// `Typed` (`logic.typeid`): met by a type's structure, not by
    /// implementations.
    pub typed: bool,
}
impl TraitDecl {
    /// Whether the compiler implements it for a tuple of two or more types
    /// that each meet it, its associated types component by component
    /// (`gen.scope.tuple`, `perm.fungible.builtin`).
    pub fn componentwise(&self) -> bool {
        self.fungible || self.scope
    }
    pub fn associated(&self, token: u32) -> Option<&AssociatedDecl> {
        self.associated.iter().find(|a| a.token == token)
    }
}
/// What an implementation gives an associated type, by the trait's member
/// token.
pub struct AssociatedDefinition {
    pub token: u32,
    pub indices: Vec<Param>,
    pub value: Ty,
}
pub struct ImplDecl {
    pub source: crate::ImplId,
    pub parameters: Vec<TypeParameter>,
    pub indices: Vec<Param>,
    pub bounds: Vec<TraitApplication>,
    pub application: TraitApplication,
    pub associated: Vec<AssociatedDefinition>,
    /// the positions of the projected bounds in `bounds`
    /// (`core.check.impl.founded`): almost always none
    pub projected: Vec<usize>,
    /// the parameters that only a binding fixes, in the order they are
    /// fixed, each with the associated type it stands for
    pub fixed: Vec<(Param, Ty)>,
}
/// A struct or enum: what every value of it can hold.
pub struct DataDecl {
    pub parameters: Vec<TypeParameter>,
    pub indices: Vec<Param>,
    pub bounds: Vec<TraitApplication>,
    pub fields: Vec<Ty>,
    pub copy: bool,
    pub discard: bool,
    /// It reaches `OneThread` in every instance (`types.class.send`).
    pub one_thread: bool,
    /// Those of its parameters, and the associated types of what it is
    /// given, that it reaches.
    pub reached: Vec<Ty>,
    /// Implements `Drop`: `Discard` whatever its fields are
    /// (`values.drop.discharges`).
    pub drops: bool,
    /// No tag says which field it holds (`types.union`), so it is `Discard`
    /// only where each has no cleanup (`values.drop.union`).
    pub union: bool,
}
