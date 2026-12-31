//! The source solver sees type heads, their fields and trait obligations.
//! Index equality is structural. Only binders and lexical scope keys enter
//! the solver, never terms that require evaluating a proof or a body.
use crate::ty::Kind;
use proverb_layered::List;
use proverb_resolve::ItemId;
use std::sync::Arc;

/// A type or index parameter of the declaration that is asked about.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Param {
    /// a trait's `Self`
    Own,
    /// The identity of a Some result at the arguments of one call.
    Opaque(crate::ty::Ty),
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
    /// Keep the complete binder identity for matching. The sole argument
    /// is the payload, used to compute its structural classes.
    Any(Kind),
    Bound(u32, u32, u8),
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

/// Copies of a type share its parts.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Param(Param),
    Apply(Data, List<Ty>, List<Term>),
    /// a trait's associated type, by its member token, with the terms its
    /// own logical parameters stand for
    Assoc(ItemId, Arc<Ty>, List<Ty>, List<Term>, u32, List<Term>),
    /// a primitive type, or a const argument: a kind that holds no other type
    Atom(Kind),
    Ptr(Arc<Ty>),
    Static(Arc<Ty>),
    /// its length stands as a type argument does
    Array(Arc<Ty>, Arc<Ty>),
    Slice(Arc<Ty>),
    FnPtr(List<(Slot, Ty)>, Arc<Ty>),
    ExternFn(List<(Slot, Ty)>, Arc<Ty>),
}

/// The outermost constructor of a type, what a trait's implementations are
/// found by.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Head {
    Data(Data, usize),
    Atom(Kind),
    Ptr,
    Static,
    Array,
    Slice,
    FnPtr(usize),
    ExternFn(usize),
}

/// `f` of each item, or None if it changes none of them.
fn changed<T: Clone, E>(
    items: &[T],
    mut f: impl FnMut(&T) -> Result<Option<T>, E>,
) -> Result<Option<List<T>>, E> {
    for (i, item) in items.iter().enumerate() {
        let Some(new) = f(item)? else {
            continue;
        };
        let mut all = Vec::with_capacity(items.len());
        all.extend_from_slice(&items[..i]);
        all.push(new);
        for item in &items[i + 1..] {
            all.push(f(item)?.unwrap_or_else(|| item.clone()));
        }
        return Ok(Some(all.into()));
    }
    Ok(None)
}

/// How to change the parts of a type. None leaves a part as it is.
pub trait Change {
    type Error;
    fn ty(&mut self, t: &Ty) -> Result<Option<Ty>, Self::Error>;
    fn term(&mut self, _: &Term) -> Option<Term> {
        None
    }
    fn types(&mut self, ts: &[Ty]) -> Result<Option<List<Ty>>, Self::Error> {
        changed(ts, |t| self.ty(t))
    }
    fn terms(&mut self, ts: &[Term]) -> Option<List<Term>> {
        let all = changed(ts, |t| Ok::<_, std::convert::Infallible>(self.term(t)));
        let Ok(all) = all;
        all
    }
    /// `t` with its immediate parts changed, or None if none of them is.
    fn parts(&mut self, t: &Ty) -> Result<Option<Ty>, Self::Error> {
        let or = |new: Option<Ty>, old: &Arc<Ty>| new.map_or_else(|| old.clone(), Arc::new);
        Ok(match t {
            Ty::Param(_) | Ty::Atom(_) => None,
            Ty::Apply(data, ts, is) => match (self.types(ts)?, self.terms(is)) {
                (None, None) => None,
                (us, js) => Some(Ty::Apply(
                    *data,
                    us.unwrap_or_else(|| ts.clone()),
                    js.unwrap_or_else(|| is.clone()),
                )),
            },
            Ty::Assoc(id, s, ts, is, member, own) => {
                match (
                    self.ty(s)?,
                    self.types(ts)?,
                    self.terms(is),
                    self.terms(own),
                ) {
                    (None, None, None, None) => None,
                    (r, us, js, ks) => Some(Ty::Assoc(
                        *id,
                        or(r, s),
                        us.unwrap_or_else(|| ts.clone()),
                        js.unwrap_or_else(|| is.clone()),
                        *member,
                        ks.unwrap_or_else(|| own.clone()),
                    )),
                }
            }
            Ty::Ptr(u) => self.ty(u)?.map(|u| Ty::Ptr(Arc::new(u))),
            Ty::Static(u) => self.ty(u)?.map(|u| Ty::Static(Arc::new(u))),
            Ty::Slice(u) => self.ty(u)?.map(|u| Ty::Slice(Arc::new(u))),
            Ty::Array(u, n) => match (self.ty(u)?, self.ty(n)?) {
                (None, None) => None,
                (v, m) => Some(Ty::Array(or(v, u), or(m, n))),
            },
            Ty::FnPtr(ps, r) => {
                let qs = changed(ps, |(m, t)| Ok(self.ty(t)?.map(|t| (*m, t))))?;
                match (qs, self.ty(r)?) {
                    (None, None) => None,
                    (qs, s) => Some(Ty::FnPtr(qs.unwrap_or_else(|| ps.clone()), or(s, r))),
                }
            }
            Ty::ExternFn(ps, r) => {
                let qs = changed(ps, |(m, t)| Ok(self.ty(t)?.map(|t| (*m, t))))?;
                match (qs, self.ty(r)?) {
                    (None, None) => None,
                    (qs, s) => Some(Ty::ExternFn(qs.unwrap_or_else(|| ps.clone()), or(s, r))),
                }
            }
        })
    }
}

impl Ty {
    /// None for a parameter or a projection, which can be any type.
    pub fn head(&self) -> Option<Head> {
        Some(match self {
            Ty::Param(_) | Ty::Assoc(..) => return None,
            Ty::Apply(data, args, _) => Head::Data(*data, args.len()),
            Ty::Atom(kind) => Head::Atom(*kind),
            Ty::Ptr(_) => Head::Ptr,
            Ty::Static(_) => Head::Static,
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
    pub asked: Asked,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TraitApplication {
    pub interface: ItemId,
    pub receiver: Ty,
    pub types: List<Ty>,
    pub indices: List<Term>,
}

/// A class a type is asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    Copy,
    Discard,
    Send,
    Literal,
    Phantom,
}
impl Class {
    pub fn name(self) -> &'static str {
        match self {
            Class::Copy => "Copy",
            Class::Discard => "Discard",
            Class::Send => "Send",
            Class::Literal => "Literal",
            Class::Phantom => "Phantom",
        }
    }
}

/// The classes a parameter or an associated type asks for.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Asked {
    pub copy: bool,
    pub discard: bool,
    /// not marked `?Send`
    pub send: bool,
    pub literal: bool,
    /// no runtime representation (`types.class.phantom`)
    pub phantom: bool,
    /// It stands for a logical type, which has none either. What asks for
    /// that is checked where the type is written, so it is only known here.
    pub logical: bool,
}

/// An associated type that a trait declares, with its own logical
/// parameters.
pub struct AssociatedDecl {
    pub token: u32,
    pub indices: Vec<Param>,
    pub asked: Asked,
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
    /// `Model` (`types.logical.model`): every type meets it, and an
    /// implementation only says which model.
    pub model: bool,
    /// `Drop`: a type that is `Discard` and has no `drop` of its own meets
    /// it too (`values.drop.discard`).
    pub drop: bool,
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
/// What a type's implementation of `Drop` says, at the type's own
/// parameters. The type is `Discard` where it asks nothing
/// (`values.drop.discard`).
pub struct OwnDrop {
    /// its bounds beyond those of the type (`values.drop.param`)
    pub bounds: Vec<TraitApplication>,
    /// `Needs`, `NeedsMut` and `Gives`
    pub contract: Vec<Ty>,
}
/// A struct or enum: what every value of it can hold.
pub struct DataDecl {
    pub parameters: Vec<TypeParameter>,
    pub indices: Vec<Param>,
    pub bounds: Vec<TraitApplication>,
    pub fields: Vec<Ty>,
    pub copy: bool,
    pub discard: bool,
    /// Declared `Literal`, which each of its fields must be too
    /// (`types.class.literal`).
    pub literal: bool,
    /// Declared `Phantom`, or logical: no runtime representation, which its
    /// declaration is checked for (`types.class.phantom`).
    pub phantom: bool,
    /// It reaches `OneThread` in every instance (`types.class.send`).
    pub one_thread: bool,
    /// Those of its parameters, and the associated types of what it is
    /// given, that it reaches.
    pub reached: Vec<Ty>,
    /// Its implementation of `Drop`, which its own `drop` is.
    pub drops: Option<OwnDrop>,
    /// `Merged` (`perm.merged`)
    pub merged: bool,
    /// No tag says which field it holds (`types.union`), so it is `Discard`
    /// only where each has no cleanup (`values.drop.union`).
    pub union: bool,
}
