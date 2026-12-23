//! The source solver sees type heads, their fields and trait obligations.
//! Index equality is structural. Only binders and lexical scope keys enter
//! the solver, never terms that require evaluating a proof or a body.
use crate::ty::Kind;
use proverb_resolve::ItemId;

/// A type or index parameter of the declaration that is asked about.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Param {
    /// a trait's `Self`
    Own,
    /// by position among the declared ones
    At(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Term {
    Var(Param),
    /// A lending scope's key, of an opaque logical type.
    Scope(u32, ItemId),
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Param(Param),
    Apply(Data, Vec<Ty>, Vec<Term>),
    /// a trait's associated type, by its member token
    Assoc(ItemId, Box<Ty>, Vec<Ty>, Vec<Term>, u32),
    /// a primitive type: a kind that holds no other type
    Atom(Kind),
    Ptr(Box<Ty>),
    Array(Box<Ty>, u64),
    Slice(Box<Ty>),
    FnPtr(Vec<(Mode, Ty)>, Box<Ty>),
    ExternFn(Vec<Ty>, Box<Ty>),
}

/// The outermost constructor of a type, what a trait's implementations are
/// found by.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Head {
    Data(Data, usize),
    Atom(Kind),
    Ptr,
    Array(u64),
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
            Ty::Array(_, n) => Head::Array(*n),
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
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraitApplication {
    pub interface: ItemId,
    pub receiver: Ty,
    pub types: Vec<Ty>,
    pub indices: Vec<Term>,
}

/// An associated type that a trait declares. One with parameters of its own
/// is not represented.
pub struct AssociatedDecl {
    pub token: u32,
    pub copy: bool,
    pub discard: bool,
    pub bounds: Vec<TraitApplication>,
}
pub struct TraitDecl {
    pub id: ItemId,
    pub fungible: bool,
    pub parameters: Vec<TypeParameter>,
    pub indices: Vec<Param>,
    pub bounds: Vec<TraitApplication>,
    pub associated: Vec<AssociatedDecl>,
}
impl TraitDecl {
    pub fn associated(&self, token: u32) -> Option<&AssociatedDecl> {
        self.associated.iter().find(|a| a.token == token)
    }
}
pub struct ImplDecl {
    pub source: crate::ImplId,
    pub parameters: Vec<TypeParameter>,
    pub indices: Vec<Param>,
    pub bounds: Vec<TraitApplication>,
    pub application: TraitApplication,
    /// the trait's associated types here, by member token
    pub associated: Vec<(u32, Ty)>,
}
/// A struct or enum: what every value of it can hold.
pub struct DataDecl {
    pub parameters: Vec<TypeParameter>,
    pub indices: Vec<Param>,
    pub bounds: Vec<TraitApplication>,
    pub fields: Vec<Ty>,
    pub copy: bool,
    pub discard: bool,
    /// Implements `Drop`: `Discard` whatever its fields are
    /// (`values.drop.discharges`).
    pub drops: bool,
}
