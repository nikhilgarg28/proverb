//! Private generic queries over source identity. The source solver only
//! consumes declaration metadata. Chapter 13 checks emitted evidence independently.
mod declarations;
mod environment;
mod matching;
mod model;
mod substitute;
use crate::items::{
    AdtKind, FnSig, Generic, GenericKind, ImplId, Reader, Sigs, TraitApplication, last_segment,
    std_name,
};
use crate::ty::{IntTy, Kind, Std, Store, Ty};
use environment::{Environment, Evidence, Scope};
use proverb_resolve::{Def, FileId, ItemId, ItemKind};
use proverb_syntax::hash::{FastHasher, FastMap};
use proverb_syntax::{Kind as K, Node};
use std::sync::Arc;

type FastSet<T> = std::collections::HashSet<T, std::hash::BuildHasherDefault<FastHasher>>;
type Result<T> = std::result::Result<T, String>;
trait ReadTypes {
    fn read_kind(&self, t: Ty) -> Kind;
    fn read_len(&self, l: crate::ty::List) -> usize;
    fn read_at(&self, l: crate::ty::List, i: usize) -> Ty;
}
impl<T: Store> ReadTypes for T {
    fn read_kind(&self, t: Ty) -> Kind {
        self.kind(t)
    }
    fn read_len(&self, l: crate::ty::List) -> usize {
        self.len(l)
    }
    fn read_at(&self, l: crate::ty::List, i: usize) -> Ty {
        self.at(l, i)
    }
}
impl ReadTypes for crate::ty::View<'_> {
    fn read_kind(&self, t: Ty) -> Kind {
        self.kind(t)
    }
    fn read_len(&self, l: crate::ty::List) -> usize {
        self.list(l).len()
    }
    fn read_at(&self, l: crate::ty::List, i: usize) -> Ty {
        self.list(l)[i]
    }
}
// Solver symbols are short, repeated and always owned. Reserve space
// for the decimal suffix once instead of estimating formatted capacity.
fn numbered(prefix: &str, index: u32) -> String {
    use std::fmt::Write;
    let mut name = String::with_capacity(prefix.len() + 10);
    name.push_str(prefix);
    write!(name, "{index}").expect("writing to a string");
    name
}

fn trait_name(id: ItemId) -> String {
    numbered("source trait ", id.0)
}
fn data_name(id: ItemId) -> String {
    numbered("source data ", id.0)
}
/// The trait solver's name for the logical arrow `A -> B`.
pub(crate) const ARROW: &str = "source arrow";
/// A lending scope's key `k`, of the opaque logical type `id`, as an index.
fn scope_term(scope: u32, id: ItemId) -> model::Term {
    model::Term::Scope(scope, id)
}

/// An associated type member's own logical parameter, by its declaring
/// token, as a variable of the member's definition (`gen.assoc`).
fn own_index_name(decl: u32) -> String {
    format!("source own {decl}")
}

/// The atom a logical type is to the trait solver: a logical value is
/// copied and dropped freely, as a primitive is.
fn logical_atom(kind: Kind) -> &'static str {
    match kind {
        Kind::Nat => "Nat",
        Kind::LogicInt => "Int",
        Kind::Prop => "Prop",
        _ => "@",
    }
}

fn atom_name(name: &str) -> String {
    ["source primitive ", name].concat()
}
fn parameter(trait_scope: bool, n: u32) -> String {
    if trait_scope && n == 0 {
        "Self".into()
    } else {
        numbered("p", if trait_scope { n - 1 } else { n })
    }
}
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Dependency {
    Trait(ItemId),
    Data(ItemId),
    Tuple(usize),
    Atom(String),
    Arrow,
}
impl Dependency {
    /// A total order, for a canonical list of a program's declarations.
    fn rank(&self) -> (u8, u64, &str) {
        match self {
            Dependency::Trait(id) => (0, id.0.into(), ""),
            Dependency::Data(id) => (1, id.0.into(), ""),
            Dependency::Tuple(n) => (2, *n as u64, ""),
            Dependency::Atom(n) => (3, 0, n),
            Dependency::Arrow => (5, 0, ""),
        }
    }
}

/// The trait solver's programs that a package's queries have found
/// coherent and well formed, each by the declarations it holds. A program
/// is made of those declarations alone, so the verdict is the same for
/// every query that builds it: checked once, not at every call. Only a
/// success is kept, so a failure is reported the same way whichever query
/// meets it first. Termination needs no check here: the form of each
/// implementation makes every search end (`core.check.impl.founded`).
///
/// Within a program, an implementation's own check and each trait's
/// coherence depend on that implementation, or that trait's
/// implementations, and what they reach, which every program that holds
/// them holds as well: each is checked once, in the first program that
/// holds it, and its verdict kept by name for the rest. This relies on an
/// implementation's name, which encoding gives by its path, being unique
/// across the whole package, not only within one program.
#[derive(Default)]
pub(crate) struct CheckedPrograms(
    std::sync::Mutex<FastSet<Vec<Dependency>>>,
    std::sync::Mutex<CheckedParts>,
);

/// The verdicts [`CheckedPrograms`] keeps by name.
#[derive(Clone, Default)]
pub(crate) struct CheckedParts {
    /// The same complete candidate set can be needed by many different
    /// callers. Only declaration metadata belongs here, never their evidence.
    large: FastMap<ItemId, Arc<CheckedTrait>>,
    /// each implementation's own check, by its name
    impls: FastMap<String, std::result::Result<(), String>>,
    /// the traits whose implementations, these names, do not overlap
    coherent: FastSet<(String, Vec<String>)>,
}

impl Clone for CheckedPrograms {
    fn clone(&self) -> Self {
        let seen = self.0.lock().unwrap_or_else(|p| p.into_inner()).clone();
        let parts = self.1.lock().unwrap_or_else(|p| p.into_inner()).clone();
        CheckedPrograms(std::sync::Mutex::new(seen), std::sync::Mutex::new(parts))
    }
}

/// Each trait of `impls` with the names of its implementations there.
fn impls_by_trait(impls: &[model::ImplDecl]) -> Vec<(String, Vec<String>)> {
    let mut out: Vec<(String, Vec<String>)> = vec![];
    for d in impls {
        let t = &d.application.name;
        match out.iter_mut().find(|(n, _)| n == t) {
            Some((_, names)) => names.push(d.name.clone()),
            None => out.push((t.clone(), vec![d.name.clone()])),
        }
    }
    out
}

/// A trait, every implementation and their transitive declarations. The
/// enclosing Sigs owns this cache and drops it when extending a package.
/// An unsupported declaration is a property of that same input too.
struct CheckedTrait {
    result: Result<Arc<Shared>>,
    reads: Vec<crate::record::Dep>,
}

struct Shared {
    program: model::Declarations,
    closure: FastSet<Dependency>,
    structs: FastMap<String, usize>,
    by_receiver: FastMap<String, Vec<usize>>,
}

// Amortize recording and indexing only for high fan-out queries.
const SHARE_AT: usize = 8;

struct Builder<'a, 'r, S> {
    reader: &'a Reader<'r>,
    sigs: &'a Sigs,
    store: &'a S,
    program: model::Declarations,
    pending: Vec<Dependency>,
    seen: Vec<Dependency>,
}
fn structure(
    name: String,
    fields: Vec<(String, model::Ty)>,
    copy: bool,
    linear: bool,
) -> model::StructDecl {
    model::StructDecl {
        name,
        fields,
        copy,
        linear,
        drops: false,
        union: false,
    }
}
fn parameters(ps: &[Generic], trait_scope: bool) -> Result<Vec<model::TypeParameter>> {
    let mut parameters = Vec::new();
    for (index, p) in ps.iter().enumerate() {
        if p.kind == GenericKind::Logical {
            continue;
        }
        // a const parameter stands where a type's does, and its values are
        // copied and dropped freely
        let counts = p.kind == GenericKind::Const;
        parameters.push(model::TypeParameter {
            name: parameter(trait_scope, index as u32),
            copy: p.copy || counts,
            discard: !p.maybe_linear,
        });
    }
    Ok(parameters)
}

impl<'a, 'r, S: ReadTypes> Builder<'a, 'r, S> {
    fn new(reader: &'a Reader<'r>, sigs: &'a Sigs, store: &'a S) -> Self {
        Self {
            reader,
            sigs,
            store,
            program: model::Declarations::default(),
            pending: vec![],
            seen: vec![],
        }
    }
    fn parameter_scope(&self, scope: &FnSig) -> Result<Scope> {
        if self
            .reader
            .node(scope.file, scope.node)
            .child(K::WhereClause)
            .is_some()
        {
            return Err("unrepresented function requirements".into());
        }
        self.generic_bounds(scope.file, &scope.generics)?;
        Ok(Scope {
            parameters: parameters(&scope.generics, scope.trait_owner.is_some())?,
            bounds: Vec::new(),
        })
    }
    fn function_scope(&mut self, scope: &FnSig, bounds: &[TraitApplication]) -> Result<Scope> {
        let mut context = self.parameter_scope(scope)?;
        let trait_scope = scope.trait_owner.is_some();
        context.bounds = self.bounds(bounds, trait_scope)?;
        context.bounds.extend(self.model_images(&context.bounds));
        context
            .bounds
            .extend(self.model_bounds(&scope.generics, trait_scope)?);
        Ok(context)
    }
    /// Every type has a model (`logic.model`): a type parameter in scope
    /// implements `Model`, so its projection `<T as Model>::M` is a type.
    fn model_bounds(
        &mut self,
        generics: &[Generic],
        trait_scope: bool,
    ) -> Result<Vec<model::TraitApplication>> {
        let Some(model) = self.sigs.model_trait else {
            return Ok(vec![]);
        };
        let mut out = vec![];
        for (index, p) in generics.iter().enumerate() {
            if p.kind != GenericKind::Type {
                continue;
            }
            self.require(Dependency::Trait(model));
            out.push(model::TraitApplication {
                name: trait_name(model),
                receiver: model::Ty::Param(parameter(trait_scope, index as u32)),
                types: vec![],
                indices: vec![],
            });
        }
        Ok(out)
    }
    /// A bound on a type parameter is met by its model too: a trait's
    /// logic members are read over each type's model (`logic.model`), so
    /// a logic function called at `<T as Model>::M` uses `T`'s bound.
    fn model_images(&self, bounds: &[model::TraitApplication]) -> Vec<model::TraitApplication> {
        let Some(model) = self.sigs.model_trait else {
            return vec![];
        };
        let model_name = trait_name(model);
        bounds
            .iter()
            .filter(|b| b.name != model_name && matches!(b.receiver, model::Ty::Param(_)))
            .map(|b| model::TraitApplication {
                receiver: model::Ty::Assoc(
                    model_name.clone(),
                    Box::new(b.receiver.clone()),
                    vec![],
                    vec![],
                    "M".into(),
                    vec![],
                ),
                ..b.clone()
            })
            .collect()
    }
    fn require(&mut self, d: Dependency) {
        self.pending.push(d);
    }
    fn encode(&mut self, t: Ty, trait_scope: bool) -> Result<model::Ty> {
        Ok(match self.store.read_kind(t) {
            Kind::Int(i) => {
                self.require(Dependency::Atom(i.name().into()));
                model::Ty::Named(atom_name(i.name()))
            }
            Kind::Float(w) => {
                let n = format!("f{w}");
                self.require(Dependency::Atom(n.clone()));
                model::Ty::Named(atom_name(&n))
            }
            Kind::Char | Kind::Never => {
                let n = if self.store.read_kind(t) == Kind::Char {
                    "char"
                } else {
                    "!"
                };
                self.require(Dependency::Atom(n.into()));
                model::Ty::Named(atom_name(n))
            }
            Kind::Bool => model::Ty::Bool,
            // Core's own `str`, which has no fields and is not `Copy`
            Kind::Str => {
                self.require(Dependency::Atom("str".into()));
                model::Ty::Named(atom_name("str"))
            }
            Kind::Nat | Kind::LogicInt | Kind::Prop | Kind::Proof => {
                let n = logical_atom(self.store.read_kind(t));
                self.require(Dependency::Atom(n.into()));
                model::Ty::Named(atom_name(n))
            }
            Kind::Arrow(a, b) => {
                self.require(Dependency::Arrow);
                model::Ty::Apply(
                    ARROW.into(),
                    vec![self.encode(a, trait_scope)?, self.encode(b, trait_scope)?],
                    vec![],
                )
            }
            Kind::Param(i) => model::Ty::Param(parameter(trait_scope, i)),
            Kind::Tuple(l) => {
                let n = self.store.read_len(l);
                if n == 0 {
                    model::Ty::Unit
                } else {
                    self.require(Dependency::Tuple(n));
                    model::Ty::Apply(
                        format!("source tuple {n}"),
                        (0..n)
                            .map(|i| self.encode(self.store.read_at(l, i), trait_scope))
                            .collect::<Result<_>>()?,
                        vec![],
                    )
                }
            }
            Kind::Adt(id, l) => {
                self.require(Dependency::Data(id));
                let declaration = self.sigs.adts.get(&id).ok_or("unknown source data")?;
                if declaration.generics.len() != self.store.read_len(l) {
                    return Err("source query has the wrong number of data arguments".into());
                }
                let mut types = Vec::new();
                let mut indices = Vec::new();
                for (i, binder) in declaration.generics.iter().enumerate() {
                    let argument = self.store.read_at(l, i);
                    if binder.kind == GenericKind::Logical {
                        indices.push(match self.store.read_kind(argument) {
                            // a key of another opaque type than the parameter's
                            other
                            @ (Kind::ScopedIndex(_, actual) | Kind::LocalIndex(_, actual))
                                if binder.opaque_index.is_some_and(|i| i != actual) =>
                            {
                                other_index(other)
                            }
                            _ => self.index_term(argument, trait_scope),
                        });
                    } else {
                        types.push(self.encode(argument, trait_scope)?);
                    }
                }
                model::Ty::Apply(data_name(id), types, indices)
            }
            Kind::Associated(id, member, l, own) => {
                let tr = self
                    .sigs
                    .traits
                    .get(&id)
                    .ok_or("unavailable trait declaration")?;
                let a = tr
                    .associated
                    .iter()
                    .find(|a| a.token == member)
                    .ok_or("unavailable associated member")?;
                let indexed = a.indexed
                    && !crate::items::logical_parameters_only(
                        self.reader,
                        tr.file,
                        self.reader.node(tr.file, a.node),
                    );
                if indexed || self.store.read_len(l) == 0 {
                    return Err("unrepresented associated identity".into());
                }
                let name = a.name.clone();
                self.require(Dependency::Trait(id));
                // its own index arguments are part of its identity
                // (`gen.assoc`)
                let indices = (0..self.store.read_len(own))
                    .map(|i| self.index_term(self.store.read_at(own, i), trait_scope))
                    .collect();
                model::Ty::Assoc(
                    trait_name(id),
                    Box::new(self.encode(self.store.read_at(l, 0), trait_scope)?),
                    (1..self.store.read_len(l))
                        .map(|i| self.encode(self.store.read_at(l, i), trait_scope))
                        .collect::<Result<_>>()?,
                    vec![],
                    name,
                    indices,
                )
            }
            Kind::Std(Std::Ptr, l) if self.store.read_len(l) == 1 => model::Ty::Ptr(Box::new(
                self.encode(self.store.read_at(l, 0), trait_scope)?,
            )),
            Kind::Array(t, n) => model::Ty::Array(
                Box::new(self.encode(t, trait_scope)?),
                Box::new(self.encode(n, trait_scope)?),
            ),
            Kind::Numeral(n) => model::Ty::Number(n),
            Kind::Slice(t) => model::Ty::Slice(Box::new(self.encode(t, trait_scope)?)),
            Kind::FnPtr(l, r, ext) => {
                let n = self.store.read_len(l);
                let mut params = Vec::with_capacity(n);
                for i in 0..n {
                    let mut p = self.store.read_at(l, i);
                    let mut slot: fn(model::Mode) -> model::Slot = model::Slot::Param;
                    if let Kind::Entry(entry, gives) = self.store.read_kind(p) {
                        p = entry;
                        slot = if gives {
                            model::Slot::Gives
                        } else {
                            model::Slot::Needs
                        };
                    }
                    let mode = match self.store.read_kind(p) {
                        Kind::Lent(..) if ext => {
                            return Err("source query contains a lent extern parameter".into());
                        }
                        Kind::Lent(lent, mutable) => {
                            p = lent;
                            if mutable {
                                model::Mode::Mut
                            } else {
                                model::Mode::Shr
                            }
                        }
                        _ => model::Mode::Val,
                    };
                    params.push((slot(mode), self.encode(p, trait_scope)?));
                }
                let ret = Box::new(self.encode(r, trait_scope)?);
                if ext {
                    model::Ty::ExternFn(params.into_iter().map(|(_, p)| p).collect(), ret)
                } else {
                    model::Ty::FnPtr(params, ret)
                }
            }
            _ => return Err("source query contains an unresolved or unrepresented type".into()),
        })
    }
    fn application(
        &mut self,
        a: &TraitApplication,
        trait_scope: bool,
    ) -> Result<model::TraitApplication> {
        self.require(Dependency::Trait(a.interface));
        // a bound written with logical arguments (`T: Tagged<a>`) holds them
        // in place: they are its indices
        let generics = self
            .sigs
            .traits
            .get(&a.interface)
            .map_or(&[][..], |t| &t.generics[..]);
        let (mut types, mut indices) = (Vec::new(), Vec::new());
        if generics.len() == a.arguments.len()
            && generics.iter().any(|g| g.kind == GenericKind::Logical)
        {
            for (g, &t) in generics.iter().zip(&a.arguments) {
                if g.kind == GenericKind::Logical {
                    indices.push(self.index_term(t, trait_scope));
                } else {
                    types.push(self.encode(t, trait_scope)?);
                }
            }
        } else {
            for &t in &a.arguments {
                types.push(self.encode(t, trait_scope)?);
            }
        }
        Ok(model::TraitApplication {
            name: trait_name(a.interface),
            receiver: self.encode(a.receiver, trait_scope)?,
            types,
            indices,
        })
    }
    /// A logical argument by its name to the solver: a parameter, a scope's
    /// key, a logical local, a numeral, or an atom (`other_index`).
    fn index_term(&self, t: Ty, trait_scope: bool) -> model::Term {
        match self.store.read_kind(t) {
            Kind::Param(index) => model::Term::Var(parameter(trait_scope, index)),
            Kind::ScopedIndex(scope, actual) => scope_term(scope, actual),
            Kind::LocalIndex(decl, _) => model::Term::Var(own_index_name(decl)),
            Kind::ScopeKey(using) => model::Term::Var(scope_key_name(using)),
            Kind::KeyPart(key, i) => {
                model::Term::Part(i as usize, Box::new(self.index_term(key, trait_scope)))
            }
            Kind::LocalTerm(decl) => model::Term::Var(own_index_name(decl)),
            Kind::Numeral(n) => model::Term::Number(n),
            Kind::Constant(id) => model::Term::Constant(id),
            other => other_index(other),
        }
    }
    fn bounds(
        &mut self,
        bs: &[TraitApplication],
        trait_scope: bool,
    ) -> Result<Vec<model::TraitApplication>> {
        bs.iter()
            .map(|b| self.application(b, trait_scope))
            .collect()
    }
    fn written_bound(&self, file: FileId, node: u32) -> Result<()> {
        self.written_bound_at(file, node, || false)
    }

    fn written_bound_at(
        &self,
        file: FileId,
        node: u32,
        logical_evidence: impl FnOnce() -> bool,
    ) -> Result<()> {
        let bound = self.reader.node(file, node);
        let path = bound
            .child(K::PathType)
            .ok_or("unrepresented source bound")?;
        let last = last_segment(path).ok_or("unnamed source bound")?;
        let def = self.reader.def(file, last.index());
        // Only discharge Logical for an actual type whose structure proves it.
        // Otherwise the query cannot represent the class. In particular a
        // trait next to Logical must still be solved in the caller's scope.
        let logical = matches!(std_name(def), Some(("Logical", _, true)))
            && bound.child(K::Question).is_none()
            && bound.child(K::Bang).is_none()
            && logical_evidence();
        if logical || matches!(std_name(def), Some(("Copy" | "Discard", _, _))) {
            if path
                .children()
                .filter(|n| n.kind() == K::PathSeg)
                .flat_map(|n| n.children())
                .chain(path.child(K::ValueArgs))
                .any(|n| {
                    matches!(n.kind(), K::GenericArgs | K::ValueArgs)
                        && n.children().any(|n| !n.is_token())
                })
            {
                return Err("a compiler-known class has arguments".into());
            }
        } else {
            if !matches!(def,Some(Def::Item(id)) if self.reader.item(id).kind==ItemKind::Interface)
                || bound.child(K::Question).is_some()
                || bound.child(K::Bang).is_some()
                || path.child(K::ValueArgs).is_some()
            {
                return Err("unrepresented trait requirement".into());
            }
        }
        Ok(())
    }
    fn generic_bounds(&self, file: FileId, ps: &[Generic]) -> Result<()> {
        self.generic_bounds_at(file, ps, |_| false)
    }

    /// The written bounds of `ps`, where `logical` says that the parameter
    /// at a position is known to stand for a logical type.
    fn generic_bounds_at(
        &self,
        file: FileId,
        ps: &[Generic],
        logical: impl Fn(usize) -> bool,
    ) -> Result<()> {
        for (i, p) in ps.iter().enumerate() {
            if p.kind == GenericKind::Logical {
                continue;
            }
            for &n in &p.bound_nodes {
                self.written_bound_at(file, n, || logical(i))?;
            }
        }
        Ok(())
    }
    /// The parameters of `ps` that the `where` clause of `node` bounds by
    /// `Copy`. Its other bounds are checked as by `check_where_bounds`.
    fn where_classes(&self, file: FileId, node: Node<'_>, ps: &[Generic]) -> Result<Vec<String>> {
        let mut copied = Vec::new();
        let Some(clause) = node.child(K::WhereClause) else {
            return Ok(copied);
        };
        for pred in clause.children().filter(|p| p.kind() == K::WherePred) {
            let parameter = pred
                .children()
                .find(|c| crate::items::is_type_node(c.kind()))
                .filter(|t| t.kind() == K::PathType)
                .and_then(last_segment)
                .and_then(|n| match self.reader.def(file, n.index()) {
                    Some(Def::Local(l)) => ps.iter().position(|p| p.decl == l.decl),
                    _ => None,
                });
            let bounds = pred
                .child(K::Bounds)
                .ok_or("unrepresented where predicate")?;
            for bound in bounds.children().filter(|b| b.kind() == K::Bound) {
                self.written_bound(file, bound.index())?;
                let def = bound
                    .child(K::PathType)
                    .and_then(last_segment)
                    .and_then(|n| self.reader.def(file, n.index()));
                match (std_name(def), parameter) {
                    (Some(("Copy", _, _)), Some(i)) => {
                        copied.push(self::parameter(false, i as u32))
                    }
                    _ if matches!(def, Some(Def::Item(id)) if self.reader.item(id).kind == ItemKind::Interface) =>
                        {}
                    _ => return Err("unrepresented class requirement in a where clause".into()),
                }
            }
        }
        Ok(copied)
    }

    fn check_where_bounds(&self, file: FileId, node: Node<'_>) -> Result<()> {
        // Signature collection puts ordinary trait predicates from
        // both spellings in the declaration's bounds. A class in a where
        // clause has no corresponding TraitApplication, so it must not be
        // silently dropped from the selection query.
        if let Some(clause) = node.child(K::WhereClause) {
            for pred in clause.children().filter(|p| p.kind() == K::WherePred) {
                let bounds = pred
                    .child(K::Bounds)
                    .ok_or("unrepresented where predicate")?;
                for bound in bounds.children().filter(|b| b.kind() == K::Bound) {
                    self.written_bound(file, bound.index())?;
                    let def = bound
                        .child(K::PathType)
                        .and_then(last_segment)
                        .and_then(|n| self.reader.def(file, n.index()));
                    if !matches!(def, Some(Def::Item(id)) if self.reader.item(id).kind == ItemKind::Interface)
                    {
                        return Err("unrepresented class requirement in a where clause".into());
                    }
                }
            }
        }
        Ok(())
    }

    fn trait_decl(&mut self, id: ItemId) -> Result<()> {
        let t = self
            .sigs
            .traits
            .get(&id)
            .ok_or("unavailable trait declaration")?;
        // it reads the trait's declaration and the names in it
        crate::record::record(crate::record::Dep::At(t.file, t.node));
        // Private selection queries have no logical witnesses. A Logical
        // requirement on Self can still be checked here if every candidate
        // has a known logical receiver, before encoding its head.
        // Keep the trait and all associated obligations in the query.
        let logical_self = unsupported_supertrait(self.reader.unrecorded(), t, false).is_some();
        if logical_self && unsupported_supertrait(self.reader.unrecorded(), t, true).is_some() {
            return Err("unrepresented trait Self requirement".into());
        }
        self.generic_bounds(t.file, &t.generics)?;
        if t.generics.iter().any(|p| p.kind == GenericKind::Const) {
            return Err("unrepresented const parameter of a trait".into());
        }
        // Logical binders occupy index slots, including those with a
        // dependent domain. Each actual must still encode as an index.
        let ps = parameters(&t.generics, false)?;
        let trait_indices = t
            .generics
            .iter()
            .enumerate()
            .filter(|(_, p)| p.kind == GenericKind::Logical)
            .map(|(i, _)| parameter(false, i as u32))
            .collect();
        // every type has a model (`types.logical.model.structural`), so
        // `Model` as a supertrait, as of `PartialEq`, asks nothing of an
        // implementation; a type parameter's projection is in its scope
        // (`model_bounds`)
        // a `where` bound on another receiver (`where ModelOf<Self>:
        // PartialOrder`) is checked of each implementation by its own
        // rule (`core.check.impl.founded`) and assumed where the trait is
        // (`implied_where_bounds`); the solver keeps its supertraits
        let supers: Vec<TraitApplication> = t
            .bounds
            .iter()
            .filter(|b| {
                Some(b.interface) != self.sigs.model_trait
                    && matches!(self.store.read_kind(b.receiver), Kind::Param(0))
            })
            .cloned()
            .collect();
        let bounds = self.bounds(&supers, true)?;
        let mut associated = vec![];
        for a in &t.associated {
            let n = self.reader.node(t.file, a.node);
            // logical parameters index it outside its identity
            let indexed =
                a.indexed && !crate::items::logical_parameters_only(self.reader, t.file, n);
            if indexed || (a.value.is_some() && (a.indexed || !t.ordinary_parameters())) {
                return Err("unrepresented associated declaration".into());
            }
            if n.child(K::WhereClause).is_some() {
                return Err("unrepresented associated requirements".into());
            }
            for b in n
                .child(K::Bounds)
                .into_iter()
                .flat_map(|b| b.children())
                .filter(|b| b.kind() == K::Bound)
            {
                // `Logical` makes the member a logical type, copied and
                // dropped freely, as its classes below say
                let logical = b
                    .child(K::PathType)
                    .and_then(last_segment)
                    .and_then(|n| std_name(self.reader.def(t.file, n.index())))
                    .is_some_and(|(name, _, _)| name == "Logical");
                if !logical {
                    self.written_bound(t.file, b.index())?;
                }
            }
            let indices: Vec<String> = a.indices.iter().map(|i| own_index_name(i.decl)).collect();
            // a bound of `type Held<k: Self::Key>: Fungible` is on the
            // member at its own parameters, `Self::Held<k>`
            let mut bounds = self.bounds(&a.bounds, true)?;
            for b in &mut bounds {
                if let model::Ty::Assoc(.., member, own) = &mut b.receiver
                    && *member == a.name
                    && own.is_empty()
                {
                    *own = indices.iter().cloned().map(model::Term::Var).collect();
                }
            }
            associated.push(model::AssociatedDecl {
                name: a.name.clone(),
                indices,
                // a logical value is copied and dropped freely
                copy: a.copy || a.logical,
                discard: a.discard || a.logical,
                bounds,
            });
        }
        self.program.traits.push(model::TraitDecl {
            fungible: self.reader.unrecorded().world.is_lang(id, "fungible"),
            name: trait_name(id),
            parameters: ps,
            indices: trait_indices,
            bounds,
            associated,
            typed: Some(id) == self.sigs.typed_trait,
        });
        // Every candidate is represented, including unused implementations.
        // Every type has a model (`types.logical.model`): `Model` is met
        // by each type, an implementation only says which model.
        let model = Some(id) == self.sigs.model_trait;
        for selected in self
            .sigs
            .impls_of_trait
            .get(&id)
            .into_iter()
            .flatten()
            .filter(|_| !model)
        {
            let i = selected.0 as usize;
            let imp = &self.sigs.impls[i];
            let node = self.reader.node(imp.file, imp.node);
            let classes = self.where_classes(imp.file, node, &imp.generics)?;
            if node
                .children()
                .any(|n| n.kind() == K::PathType && n.child(K::ValueArgs).is_some())
            {
                return Err("unrepresented implementation requirements".into());
            }
            self.generic_bounds(imp.file, &imp.generics)?;
            let mut ps = parameters(&imp.generics, false)?;
            // `where T: Copy` asks what `<T: Copy>` does
            for p in &mut ps {
                p.copy |= classes.contains(&p.name);
            }
            let indices = imp
                .generics
                .iter()
                .enumerate()
                .filter(|(_, p)| p.kind == GenericKind::Logical)
                .map(|(i, _)| parameter(false, i as u32))
                .collect();
            let app = imp
                .application()
                .ok_or("unrepresented implementation head")?;
            if logical_self && !known_logical(self.sigs, self.store, app.receiver) {
                return Err("unrepresented logical receiver".into());
            }
            let mut app = self.application(&app, false)?;
            // its head's logical arguments, kept apart from its types
            if app.indices.is_empty() {
                app.indices = imp
                    .interface_indices
                    .iter()
                    .map(|&t| self.index_term(t, false))
                    .collect();
            }
            let bounds = self.bounds(&imp.bounds, false)?;
            let mut associated = vec![];
            for a in &imp.associated {
                let node = self.reader.node(imp.file, a.node);
                let indexed = a.indexed
                    && !crate::items::logical_parameters_only(self.reader, imp.file, node);
                if indexed
                    || node.child(K::WhereClause).is_some()
                    || node.child(K::Bounds).is_some()
                {
                    return Err("unrepresented associated definition".into());
                }
                // its own logical parameters stand for the index terms of a
                // projection (`type In<k: Lifetime> = Ref<k, u32>`)
                let value = a
                    .indexed_value
                    .or(a.value)
                    .ok_or("missing associated definition")?;
                associated.push(model::AssociatedDefinition {
                    name: a.name.clone(),
                    indices: a.indices.iter().map(|i| own_index_name(i.decl)).collect(),
                    value: self.encode(value, false)?,
                });
            }
            for (name, value) in &imp.inherited {
                associated.push(model::AssociatedDefinition {
                    name: name.clone(),
                    indices: vec![],
                    value: self.encode(*value, false)?,
                });
            }
            let fixed = crate::founded::fixed(&self.sigs.interner, imp);
            let projected = crate::founded::projected_bounds(&self.sigs.interner, imp, &fixed);
            let fixed = fixed
                .into_iter()
                .map(|(i, t)| Ok((parameter(false, i), self.encode(t, false)?)))
                .collect::<Result<_>>()?;
            self.program.impls.push(model::ImplDecl {
                projected,
                fixed,
                source: Some(*selected),
                name: numbered("source implementation ", selected.0),
                parameters: ps,
                indices,
                application: app,
                bounds,
                associated,
            });
        }
        Ok(())
    }
    /// The compiler's implementation of `Scope` for a tuple of `n` scopes
    /// (`gen.scope.tuple`): its key, what is inside and its deed are the
    /// components', component `j` at the key's part `j`.
    fn tuple_scope(&mut self, scope: ItemId, n: usize) {
        let tuple = format!("source tuple {n}");
        let ps: Vec<String> = (0..n as u32).map(|i| parameter(false, i)).collect();
        let member = |p: &String, name: &str, own: Vec<model::Term>| {
            model::Ty::Assoc(
                trait_name(scope),
                Box::new(model::Ty::Param(p.clone())),
                vec![],
                vec![],
                name.into(),
                own,
            )
        };
        let part = |j: usize| model::Term::Part(j, Box::new(model::Term::Var("k".into())));
        let componentwise = |name: &str, indexed: bool| model::AssociatedDefinition {
            name: name.into(),
            indices: if indexed { vec!["k".into()] } else { vec![] },
            value: model::Ty::Apply(
                tuple.clone(),
                ps.iter()
                    .enumerate()
                    .map(|(j, p)| member(p, name, if indexed { vec![part(j)] } else { vec![] }))
                    .collect(),
                vec![],
            ),
        };
        let associated = vec![
            componentwise("Key", false),
            componentwise("Inside", true),
            componentwise("Held", true),
        ];
        self.program.impls.push(model::ImplDecl {
            projected: vec![],
            fixed: vec![],
            source: None,
            name: format!("source tuple scope {n}"),
            parameters: ps
                .iter()
                .map(|p| model::TypeParameter {
                    name: p.clone(),
                    copy: false,
                    discard: false,
                })
                .collect(),
            indices: vec![],
            application: model::TraitApplication {
                name: trait_name(scope),
                receiver: model::Ty::Apply(
                    tuple.clone(),
                    ps.iter().map(|p| model::Ty::Param(p.clone())).collect(),
                    vec![],
                ),
                types: vec![],
                indices: vec![],
            },
            bounds: ps
                .iter()
                .map(|p| model::TraitApplication {
                    name: trait_name(scope),
                    receiver: model::Ty::Param(p.clone()),
                    types: vec![],
                    indices: vec![],
                })
                .collect(),
            associated,
        });
    }
    /// The compiler's implementation of `Fungible` for a tuple of `n`
    /// types, each `Fungible` (`perm.fungible.builtin`).
    fn tuple_fungible(&mut self, fungible: ItemId, n: usize) {
        let ps: Vec<String> = (0..n as u32).map(|i| parameter(false, i)).collect();
        let application = |receiver| model::TraitApplication {
            name: trait_name(fungible),
            receiver,
            types: vec![],
            indices: vec![],
        };
        self.program.impls.push(model::ImplDecl {
            projected: vec![],
            fixed: vec![],
            source: None,
            name: format!("source tuple fungible {n}"),
            parameters: ps
                .iter()
                .map(|p| model::TypeParameter {
                    name: p.clone(),
                    copy: false,
                    discard: false,
                })
                .collect(),
            indices: vec![],
            application: application(model::Ty::Apply(
                format!("source tuple {n}"),
                ps.iter().map(|p| model::Ty::Param(p.clone())).collect(),
                vec![],
            )),
            bounds: ps
                .iter()
                .map(|p| application(model::Ty::Param(p.clone())))
                .collect(),
            associated: vec![],
        });
    }
    fn data_decl(&mut self, id: ItemId) -> Result<()> {
        let a = self
            .sigs
            .adts
            .get(&id)
            .ok_or("unavailable data declaration")?;
        // it reads the declaration of `id`
        crate::record::record(crate::record::Dep::Item(id));
        // a proof or a logical value field (`captured: ModelOf<T>`) holds
        // nothing at run time and is copied and dropped freely: it adds no
        // class requirement; a permission field is not represented
        let holds_nothing = |f: &crate::items::FieldSig| {
            f.logical && (f.proof || self.sigs.logical_value(self.store.read_kind(f.ty)))
        };
        if a.fields.iter().any(|f| f.logical && !holds_nothing(f)) {
            return Err("unrepresented data class dependencies".into());
        }
        let node = self.reader.node(a.file, self.reader.item(id).node);
        if node.child(K::Params).is_some() {
            return Err("unrepresented data requirements".into());
        }
        self.check_where_bounds(a.file, node)?;
        // an open struct's classes are written in its spec
        let (class_file, class_node) = self.reader.unrecorded().world.attributed(id);
        for b in self
            .reader
            .node(class_file, class_node)
            .child(K::Bounds)
            .into_iter()
            .flat_map(|b| b.children())
            .filter(|b| b.kind() == K::Bound)
        {
            let def = b
                .child(K::PathType)
                .and_then(last_segment)
                .and_then(|n| self.reader.def(class_file, n.index()));
            // `Phantom`, `Ambient` and `Literal` are classes checked on the
            // declaration itself. None asks anything of
            // the data's other classes
            if matches!(
                std_name(def),
                Some(("Phantom" | "Ambient" | "Literal", _, _))
            ) && b.child(K::Bang).is_none()
            {
                continue;
            }
            // Validate the marker's spelling even when this declaration
            // already supplies the logical evidence.
            self.written_bound_at(class_file, b.index(), || a.logical)?;
            if a.logical && matches!(std_name(def), Some(("Logical", _, true))) {
                continue;
            }
            if let Some(Def::Item(interface)) = def
                && self
                    .reader
                    .represented_derive(self.sigs, class_file, b, interface)
            {
                continue;
            }
            if !matches!(std_name(def), Some(("Copy" | "Discard", _, _))) {
                return Err("unrepresented data class requirement".into());
            }
        }
        // `T: Logical` is asked of each argument where the type is written,
        // and adds nothing to the data's other classes.
        self.generic_bounds_at(a.file, &a.generics, |_| true)?;
        let parameters = parameters(&a.generics, false)?;
        let bounds = self.bounds(&a.bounds, false)?;
        let mut fields = vec![];
        for f in a.fields.iter().filter(|f| !f.logical) {
            fields.push((f.name.clone(), self.encode(f.ty, false)?));
        }
        for v in &a.variants {
            for (i, t) in v.payload.iter().enumerate() {
                fields.push((format!("{}:{i}", v.name), self.encode(*t, false)?));
            }
        }
        self.program.structs.push(model::GenericStructDecl {
            parameters,
            indices: a
                .generics
                .iter()
                .enumerate()
                .filter(|(_, p)| p.kind == GenericKind::Logical)
                .map(|(i, _)| parameter(false, i as u32))
                .collect(),
            bounds,
            definition: model::StructDecl {
                // Its `Drop` holds at every instance: it is written at the
                // type's own parameters and bounds.
                drops: self.sigs.drop_impl(id).is_some(),
                union: a.kind == AdtKind::Union,
                ..structure(data_name(id), fields, a.copy, a.not_discard)
            },
        });
        Ok(())
    }
    fn large(&self, id: ItemId) -> bool {
        Some(id) != self.sigs.model_trait
            && self
                .sigs
                .impls_of_trait
                .get(&id)
                .is_some_and(|v| v.len() >= SHARE_AT)
    }
    fn assemble(&mut self, share: bool) -> Result<()> {
        let mut visited = FastSet::default();
        while let Some(d) = self.pending.pop() {
            if self
                .program
                .base
                .as_ref()
                .is_some_and(|base| base.closure.contains(&d))
            {
                continue;
            }
            // A declaration can itself introduce a large prerequisite.
            // A closed base can include data already encountered through
            // another field. Replay the small local prefix against that
            // base, so shared declarations occur exactly once. This can
            // happen at most once per builder, before the base is set.
            if share
                && let Dependency::Trait(id) = d
                && self.large(id)
            {
                let base = self.shared(id)?;
                if self.program.base.is_none() {
                    if self.seen.iter().any(|d| base.closure.contains(d)) {
                        self.program = model::Declarations::default();
                        self.pending.extend(self.seen.drain(..).rev());
                        visited.clear();
                    }
                    // what is declared here already did not see the base
                    for i in 0..self.seen.len() {
                        let impls = self.tuple_impls(&self.seen[i], &[], Some(&base));
                        self.declare_tuple_impls(impls);
                    }
                    self.program.base = Some(base);
                    self.seen.push(d);
                    continue;
                }
            }
            if self.seen.len() < 32 {
                if self.seen.contains(&d) {
                    continue;
                }
            } else {
                if visited.is_empty() {
                    visited.extend(self.seen.iter().cloned());
                }
                if !visited.insert(d.clone()) {
                    continue;
                }
            }
            self.seen.push(d.clone());
            self.declaration(d)?;
        }
        Ok(())
    }
    /// The compiler's own implementations that `d` makes with the
    /// declarations of `local` and `base`: a tuple of scopes is a scope
    /// (`gen.scope.tuple`), and a tuple of `Fungible` types is `Fungible`
    /// (`perm.fungible.builtin`), wherever the trait and the tuple are both
    /// present. Each is the trait, whether it is `Scope`, and the size.
    fn tuple_impls(
        &self,
        d: &Dependency,
        local: &[Dependency],
        base: Option<&Shared>,
    ) -> Vec<(ItemId, bool, usize)> {
        let mut out = Vec::new();
        if !matches!(d, Dependency::Trait(_) | Dependency::Tuple(2..)) {
            return out;
        }
        for item in ["scope", "fungible"] {
            let Some(id) = self.reader.unrecorded().world.lang_item(item) else {
                continue;
            };
            let known = Dependency::Trait(id);
            let mut sizes: Vec<usize> = match d {
                Dependency::Trait(t) if *t == id => local
                    .iter()
                    .chain(base.iter().flat_map(|b| &b.closure))
                    .filter_map(|o| match o {
                        Dependency::Tuple(n) if *n >= 2 => Some(*n),
                        _ => None,
                    })
                    .collect(),
                Dependency::Tuple(n)
                    if local.contains(&known)
                        || base.is_some_and(|b| b.closure.contains(&known)) =>
                {
                    vec![*n]
                }
                _ => continue,
            };
            // the base's set has no order of its own
            sizes.sort_unstable();
            sizes.dedup();
            out.extend(sizes.into_iter().map(|n| (id, item == "scope", n)));
        }
        out
    }
    fn declare_tuple_impls(&mut self, impls: Vec<(ItemId, bool, usize)>) {
        for (id, scope, n) in impls {
            if scope {
                self.tuple_scope(id, n);
            } else {
                self.tuple_fungible(id, n);
            }
        }
    }
    fn declaration(&mut self, d: Dependency) -> Result<()> {
        let impls = self.tuple_impls(&d, &self.seen, self.program.base.as_deref());
        self.declare_tuple_impls(impls);
        match d {
            Dependency::Trait(id) => self.trait_decl(id)?,
            Dependency::Data(id) => self.data_decl(id)?,
            Dependency::Atom(n) => {
                self.program
                    .atoms
                    .push(structure(atom_name(&n), vec![], n != "str", false))
            }
            Dependency::Arrow => self.program.structs.push(model::GenericStructDecl {
                parameters: (0..2)
                    .map(|i| model::TypeParameter {
                        name: parameter(false, i),
                        copy: false,
                        discard: false,
                    })
                    .collect(),
                indices: vec![],
                bounds: vec![],
                definition: structure(ARROW.into(), vec![], true, false),
            }),
            Dependency::Tuple(n) => self.program.structs.push(model::GenericStructDecl {
                parameters: (0..n)
                    .map(|i| model::TypeParameter {
                        name: parameter(false, i as u32),
                        copy: false,
                        discard: false,
                    })
                    .collect(),
                indices: vec![],
                bounds: vec![],
                definition: structure(
                    format!("source tuple {n}"),
                    (0..n)
                        .map(|i| (i.to_string(), model::Ty::Param(parameter(false, i as u32))))
                        .collect(),
                    true,
                    false,
                ),
            }),
        }
        Ok(())
    }
    fn finish(&mut self) -> Result<()> {
        // Start with at most one closed program. All remaining names are
        // disjoint, and no local declaration can add candidates to a trait
        // in the base. Its root therefore identifies the entire base in
        // the validation key. A later finish (iteration) extends that view.
        if self.seen.is_empty()
            && let Some(id) = self.pending.iter().find_map(|d| match *d {
                Dependency::Trait(id) if self.large(id) => Some(id),
                _ => None,
            })
        {
            self.program.base = Some(self.shared(id)?);
            self.seen.push(Dependency::Trait(id));
        }
        self.validate(true)
    }
    fn shared(&self, id: ItemId) -> Result<Arc<Shared>> {
        let cache = &self.sigs.checked_programs.1;
        let hit = cache.lock().ok().and_then(|c| c.large.get(&id).cloned());
        if let Some(hit) = hit {
            crate::record::replay(&hit.reads);
            return hit.result.clone();
        }
        let (result, reads) = crate::record::scoped(|| self.build_shared(id));
        if let Ok(mut c) = cache.lock() {
            c.large.entry(id).or_insert_with(|| {
                Arc::new(CheckedTrait {
                    result: result.clone(),
                    reads,
                })
            });
        }
        result
    }
    fn build_shared(&self, id: ItemId) -> Result<Arc<Shared>> {
        let mut b = Builder::new(self.reader, self.sigs, self.store);
        b.require(Dependency::Trait(id));
        // Do not recursively populate the cache when traits depend on
        // one another. Validate this entire closure as an ordinary query.
        b.validate(false)?;
        let structs = b
            .program
            .structs
            .iter()
            .enumerate()
            .map(|(i, d)| (d.definition.name.clone(), i))
            .collect();
        // Only nominal heads admit this index. If even one candidate
        // has another shape, keep the full selection path.
        let mut by_receiver = FastMap::<_, Vec<usize>>::default();
        for (i, d) in b.program.impls.iter().enumerate() {
            let model::Ty::Apply(name, ..) = &d.application.receiver else {
                by_receiver.clear();
                break;
            };
            by_receiver.entry(name.clone()).or_default().push(i);
        }
        let shared = Arc::new(Shared {
            program: b.program,
            closure: b.seen.into_iter().collect(),
            structs,
            by_receiver,
        });
        Ok(shared)
    }
    fn validate(&mut self, share: bool) -> Result<()> {
        self.assemble(share)?;
        let mut key = self.seen.clone();
        key.sort_by(|a, b| a.rank().cmp(&b.rank()));
        let checked = &self.sigs.checked_programs.0;
        if checked.lock().is_ok_and(|c| c.contains(&key)) {
            // the checks below read these sets; a hit consults them too
            for d in &key {
                if let Dependency::Trait(_) = d {
                    crate::record::record(crate::record::Dep::Derived(0));
                    crate::record::record(crate::record::Dep::Derived(1));
                    break;
                }
            }
            return Ok(());
        }
        // no query runs over a trait that requires itself, or one whose
        // implementations define an associated type against the rule: each
        // is reported, and working it out might not end
        for d in &key {
            if let Dependency::Trait(id) = d {
                if crate::record::derived(0, &self.sigs.self_requiring_traits, id) {
                    return Err("a trait requires itself".into());
                }
                if crate::record::derived(1, &self.sigs.invalid_associated_traits, id) {
                    return Err("an associated type defined against its rule".into());
                }
            }
        }
        // what an earlier program checked of the same traits and
        // implementations holds here: the same verdicts, in the same order
        let parts = &self.sigs.checked_programs.1;
        let traits = impls_by_trait(&self.program.impls);
        let coherent = parts
            .lock()
            .is_ok_and(|p| traits.iter().all(|t| p.coherent.contains(t)));
        if !coherent {
            matching::check_coherence(&self.program.impls)?;
            if let Ok(mut p) = parts.lock() {
                p.coherent.extend(traits);
            }
        }
        let mut env = declarations::check_declarations(&self.program)?;
        for d in &self.program.impls {
            let known = parts
                .lock()
                .ok()
                .and_then(|p| p.impls.get(&d.name).cloned());
            let verdict = match known {
                Some(v) => v,
                None => {
                    let v = declarations::check_implementation(&mut env, d);
                    if let Ok(mut p) = parts.lock() {
                        p.impls.insert(d.name.clone(), v.clone());
                    }
                    v
                }
            };
            verdict?;
        }
        if let Ok(mut c) = checked.lock() {
            c.insert(key);
        }
        Ok(())
    }
}
/// A logical index as `encode` writes it: a parameter, or a lending
/// scope's key (`scope_term`).
fn decode_index(
    store: &mut impl Store,
    sigs: &Sigs,
    term: &model::Term,
    trait_scope: bool,
) -> Result<Ty> {
    match term {
        model::Term::Var(n) => {
            let node = |prefix: &str| n.strip_prefix(prefix).and_then(|u| u.parse::<u32>().ok());
            if let Some(using) = node("source scope ") {
                Ok(store.mk(Kind::ScopeKey(using)))
            } else if let Some(decl) = node("source own ") {
                Ok(store.mk(Kind::LocalTerm(decl)))
            } else {
                decode(store, sigs, &model::Ty::Param(n.clone()), trait_scope)
            }
        }
        model::Term::Scope(scope, id) => Ok(store.mk(Kind::ScopedIndex(*scope, *id))),
        model::Term::Constant(id) => Ok(store.mk(Kind::Constant(*id))),
        model::Term::Number(n) => Ok(store.mk(Kind::Numeral(*n))),
        model::Term::Part(i, key) => {
            let key = decode_index(store, sigs, key, trait_scope)?;
            let part = u32::try_from(*i).map_err(|_| "a tuple of too many scopes")?;
            match store.read_kind(key) {
                Kind::ScopeKey(_) | Kind::KeyPart(..) => Ok(store.mk(Kind::KeyPart(key, part))),
                _ => Err("unrepresented source logical index".into()),
            }
        }
    }
}

fn decode(store: &mut impl Store, sigs: &Sigs, t: &model::Ty, trait_scope: bool) -> Result<Ty> {
    let kind = match t {
        model::Ty::Named(n) => {
            let name = n
                .strip_prefix("source primitive ")
                .ok_or("unknown source atom")?;
            if let Some(i) = IntTy::from_name(name) {
                Kind::Int(i)
            } else {
                match name {
                    "char" => Kind::Char,
                    "!" => Kind::Never,
                    "f32" => Kind::Float(32),
                    "f64" => Kind::Float(64),
                    "Nat" => Kind::Nat,
                    "Int" => Kind::LogicInt,
                    "Prop" => Kind::Prop,
                    "@" => Kind::Proof,
                    "str" => Kind::Str,
                    _ => return Err("unknown source atom".into()),
                }
            }
        }
        model::Ty::Bool => Kind::Bool,
        model::Ty::Unit => Kind::Tuple(store.mk_list(&[])),
        model::Ty::Param(n) => {
            if n == "Self" && trait_scope {
                Kind::Param(0)
            } else {
                let i: u32 = n
                    .strip_prefix('p')
                    .ok_or("unknown source parameter")?
                    .parse()
                    .map_err(|_| "unknown source parameter")?;
                Kind::Param(if trait_scope { i + 1 } else { i })
            }
        }
        model::Ty::Array(t, n) => Kind::Array(
            decode(store, sigs, t, trait_scope)?,
            decode(store, sigs, n, trait_scope)?,
        ),
        model::Ty::Number(n) => Kind::Numeral(*n),
        model::Ty::Slice(t) => Kind::Slice(decode(store, sigs, t, trait_scope)?),
        model::Ty::FnPtr(ps, r) => {
            let mut params = Vec::with_capacity(ps.len());
            for (slot, p) in ps {
                let p = decode(store, sigs, p, trait_scope)?;
                let (mode, entry) = match *slot {
                    model::Slot::Param(m) => (m, None),
                    model::Slot::Needs(m) => (m, Some(false)),
                    model::Slot::Gives(m) => (m, Some(true)),
                };
                let p = match mode {
                    model::Mode::Val => p,
                    model::Mode::Shr => store.mk(Kind::Lent(p, false)),
                    model::Mode::Mut => store.mk(Kind::Lent(p, true)),
                };
                params.push(match entry {
                    Some(gives) => store.mk(Kind::Entry(p, gives)),
                    None => p,
                });
            }
            let l = store.mk_list(&params);
            Kind::FnPtr(l, decode(store, sigs, r, trait_scope)?, false)
        }
        model::Ty::ExternFn(ps, r) => {
            let params = ps
                .iter()
                .map(|p| decode(store, sigs, p, trait_scope))
                .collect::<Result<Vec<_>>>()?;
            let l = store.mk_list(&params);
            Kind::FnPtr(l, decode(store, sigs, r, trait_scope)?, true)
        }
        model::Ty::Ptr(t) => {
            let t = decode(store, sigs, t, trait_scope)?;
            Kind::Std(Std::Ptr, store.mk_list(&[t]))
        }
        model::Ty::Apply(n, args, indices) if indices.is_empty() => {
            let ts = args
                .iter()
                .map(|t| decode(store, sigs, t, trait_scope))
                .collect::<Result<Vec<_>>>()?;
            let list = store.mk_list(&ts);
            if n == ARROW {
                let [a, b] = ts[..] else {
                    return Err("wrong source arrow arity".into());
                };
                Kind::Arrow(a, b)
            } else if let Some(id) = n.strip_prefix("source data ") {
                Kind::Adt(ItemId(id.parse().map_err(|_| "unknown source data")?), list)
            } else if let Some(arity) = n.strip_prefix("source tuple ") {
                if arity.parse::<usize>().ok() != Some(ts.len()) {
                    return Err("wrong source tuple arity".into());
                }
                Kind::Tuple(list)
            } else {
                return Err("unknown source constructor".into());
            }
        }
        // a struct's logical indices go back where its declaration has
        // them, among its type arguments (`encode`)
        model::Ty::Apply(n, args, indices) => {
            let id = ItemId(
                n.strip_prefix("source data ")
                    .ok_or("unknown source constructor")?
                    .parse()
                    .map_err(|_| "unknown source data")?,
            );
            let declaration = sigs.adts.get(&id).ok_or("unknown source data")?;
            let (mut args, mut indices) = (args.iter(), indices.iter());
            let mut ts = Vec::with_capacity(declaration.generics.len());
            for binder in &declaration.generics {
                let t = match binder.kind {
                    GenericKind::Type | GenericKind::Const => decode(
                        store,
                        sigs,
                        args.next().ok_or("wrong source arity")?,
                        trait_scope,
                    )?,
                    GenericKind::Logical => decode_index(
                        store,
                        sigs,
                        indices.next().ok_or("wrong source arity")?,
                        trait_scope,
                    )?,
                };
                ts.push(t);
            }
            if args.next().is_some() || indices.next().is_some() {
                return Err("wrong source arity".into());
            }
            Kind::Adt(id, store.mk_list(&ts))
        }
        // its own index terms are part of its identity (`gen.assoc`)
        model::Ty::Assoc(n, receiver, args, outer, member, indices) if outer.is_empty() => {
            let id = ItemId(
                n.strip_prefix("source trait ")
                    .ok_or("unknown source trait")?
                    .parse()
                    .map_err(|_| "unknown source trait")?,
            );
            let share = sigs
                .traits
                .get(&id)
                .and_then(|t| t.associated.iter().find(|a| a.name == *member))
                .ok_or("unknown source associated member")?
                .token;
            let ts = std::iter::once(receiver.as_ref())
                .chain(args)
                .map(|t| decode(store, sigs, t, trait_scope))
                .collect::<Result<Vec<_>>>()?;
            let own = indices
                .iter()
                .map(|t| decode_index(store, sigs, t, trait_scope))
                .collect::<Result<Vec<_>>>()?;
            let (l, own) = (store.mk_list(&ts), store.mk_list(&own));
            Kind::Associated(id, share, l, own)
        }
        _ => return Err("unrepresented query result".into()),
    };
    Ok(store.mk(kind))
}

/// Query only after metadata and coherence checks. `Unknown` and
/// inference variables cannot acquire an invented nominal identity here.
pub(crate) fn normalize(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut impl Store,
    scope: &FnSig,
    t: Ty,
) -> Result<Ty> {
    fn rejected(sigs: &Sigs, store: &impl Store, t: Ty) -> bool {
        match store.kind(t) {
            Kind::Associated(id, ..)
                if crate::record::derived(1, &sigs.invalid_associated_traits, &id) =>
            {
                true
            }
            Kind::Associated(_, _, l, _) | Kind::Adt(_, l) | Kind::Tuple(l) | Kind::Std(_, l) => {
                (0..store.len(l)).any(|i| rejected(sigs, store, store.at(l, i)))
            }
            Kind::Array(t, _) | Kind::Slice(t) | Kind::Lent(t, _) | Kind::Entry(t, _) => {
                rejected(sigs, store, t)
            }
            Kind::Arrow(a, b) => rejected(sigs, store, a) || rejected(sigs, store, b),
            Kind::FnPtr(l, r, _) => {
                (0..store.len(l)).any(|i| rejected(sigs, store, store.at(l, i)))
                    || rejected(sigs, store, r)
            }
            _ => false,
        }
    }
    if rejected(sigs, store, t) {
        return Ok(store.mk(Kind::Error));
    }
    let trait_scope = scope.trait_owner.is_some();
    let mut b = Builder::new(reader, sigs, &*store);
    let input = b.encode(t, trait_scope)?;
    let context = b.function_scope(scope, &scope.bounds)?;
    b.finish()?;
    let result = Environment::new(&b.program).normalize(&context, &input)?;
    decode(store, sigs, &result, trait_scope)
}

/// Recover ordinary implementation arguments from this receiver, without
/// trying to validate unrelated implementations of the comparison trait.
pub(crate) fn comparison_arguments(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut impl Store,
    scope: &FnSig,
    implementation: &crate::items::ImplSig,
    receiver: Ty,
) -> Result<Option<Vec<Ty>>> {
    let node = reader.node(implementation.file, implementation.node);
    if node.child(K::WhereClause).is_some()
        || implementation
            .generics
            .iter()
            .any(|p| p.kind == GenericKind::Logical)
        || implementation.interface_args.as_deref() != Some(&[])
    {
        return Err("unrepresented comparison implementation prerequisites".into());
    }
    let caller_trait = scope.trait_owner.is_some();
    let mut b = Builder::new(reader, sigs, &*store);
    let head = b.encode(implementation.self_ty, false)?;
    let actual = b.encode(receiver, caller_trait)?;
    let ps = parameters(&implementation.generics, false)?;
    let Some(matched) = matching::match_receiver(&head, &actual, &ps, &[]) else {
        return Ok(None);
    };
    if !matched.constraints.is_empty() {
        return Err("unrepresented comparison index obligations".into());
    }
    ps.iter()
        .map(|p| {
            let argument = matched
                .substitution
                .types
                .get(&p.name)
                .ok_or("undetermined comparison parameter")?;
            decode(store, sigs, argument, caller_trait)
        })
        .collect::<Result<_>>()
        .map(Some)
}

/// The `Output` and `Residual` of a carrier type under the designated
/// `std::ops::Try` (`ops.try.trait`); `None` where it does not implement it.
pub(crate) fn try_parts(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut impl Store,
    scope: &FnSig,
    carrier: Ty,
) -> Result<Option<(Ty, Ty)>> {
    let world = &reader.resolved().world;
    let id = world
        .lang_item("try")
        .filter(|id| sigs.traits.contains_key(id))
        .ok_or("missing standard Try")?;
    if crate::record::derived(1, &sigs.invalid_associated_traits, &id) {
        return Err("invalid Try trait".into());
    }
    let trait_scope = scope.trait_owner.is_some();
    let mut builder = Builder::new(reader, sigs, &*store);
    let receiver = builder.encode(carrier, trait_scope)?;
    let context = builder.function_scope(scope, &scope.bounds)?;
    builder.require(Dependency::Trait(id));
    builder.finish()?;
    let mut env = Environment::new(&builder.program);
    let goal = model::TraitApplication {
        name: trait_name(id),
        receiver,
        types: vec![],
        indices: vec![],
    };
    if env.evidence(&context, &goal).is_err() {
        return Ok(None);
    }
    let mut part = |member: &str| -> Result<Ty> {
        let projection = model::Ty::Assoc(
            goal.name.clone(),
            Box::new(goal.receiver.clone()),
            vec![],
            vec![],
            member.into(),
            vec![],
        );
        let ty = env.normalize(&context, &projection)?;
        decode(store, sigs, &ty, trait_scope)
    };
    let output = part("Output")?;
    let residual = part("Residual")?;
    Ok(Some((output, residual)))
}

/// Project the item of the written iterator. A loop never inserts a conversion.
pub(crate) fn iteration_item(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut impl Store,
    scope: &FnSig,
    receiver: Ty,
) -> Result<Option<Ty>> {
    let world = &reader.resolved().world;
    let standard_trait = |lang: &str| -> Result<ItemId> {
        let id = world
            .lang_item(lang)
            .filter(|id| sigs.traits.contains_key(id))
            .ok_or("missing standard iteration protocol")?;
        if crate::record::derived(1, &sigs.invalid_associated_traits, &id) {
            return Err("invalid iteration protocol".into());
        }
        Ok(id)
    };
    fn project(
        env: &mut Environment<'_>,
        scope: &Scope,
        id: ItemId,
        receiver: model::Ty,
        member: &str,
    ) -> Result<Option<model::Ty>> {
        let goal = model::TraitApplication {
            name: trait_name(id),
            receiver,
            types: vec![],
            indices: vec![],
        };
        if env.evidence(scope, &goal).is_err() {
            return Ok(None);
        }
        let member = model::Ty::Assoc(
            goal.name,
            Box::new(goal.receiver),
            vec![],
            vec![],
            member.into(),
            vec![],
        );
        env.normalize(scope, &member).map(Some)
    }
    let trait_scope = scope.trait_owner.is_some();
    let iterator = standard_trait("iterator")?;
    let mut builder = Builder::new(reader, sigs, &*store);
    let receiver = builder.encode(receiver, trait_scope)?;
    let context = builder.function_scope(scope, &scope.bounds)?;
    builder.require(Dependency::Trait(iterator));
    builder.finish()?;
    let mut env = Environment::new(&builder.program);
    project(&mut env, &context, iterator, receiver, "Item")?
        .map(|item| decode(store, sigs, &item, trait_scope))
        .transpose()
}

/// What a scope enters (`ops.using`): the receiver's `Key` and its
/// `Inside` at the key of the block `using`, the statement with this node.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ScopeEntry {
    /// the key's type, `<S as Scope>::Key`
    pub key: Ty,
    /// what the pattern is bound to, `<S as Scope>::Inside<k>`
    pub inside: Ty,
    /// what is held while inside, `<S as Scope>::Held<k>`
    pub held: Ty,
    /// entered by `&mut`: the scope trait is `ScopeMut`, not `Scope`
    /// (`ops.using.exclusive`)
    pub exclusive: bool,
    /// what makes the receiver a scope; `None` when its arguments were not
    /// found by matching
    pub evidence: Option<crate::check::CallImpl>,
}

impl ScopeEntry {
    /// The same entry, `f` applied to its types; `None` if one does not
    /// map.
    pub(crate) fn map_types(&self, f: &mut impl FnMut(Ty) -> Option<Ty>) -> Option<Self> {
        Some(Self {
            key: f(self.key)?,
            inside: f(self.inside)?,
            held: f(self.held)?,
            exclusive: self.exclusive,
            evidence: match &self.evidence {
                Some(e) => Some(e.map_types(f)?),
                None => None,
            },
        })
    }
}

/// The entry of `receiver` as a scope (`ops.using`, `gen.scope.tuple`),
/// or `None` when it is not one. The key of the block `using` is the
/// opaque logical index `scope_term(using, K)` when the key's type is the
/// opaque logical type `K`; otherwise the projection's index terms, which
/// are outside its identity, stay open.
pub(crate) fn scope_entry(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut impl Store,
    scope: &FnSig,
    receiver: Ty,
    using: u32,
    exclusive: bool,
) -> Result<Option<ScopeEntry>> {
    let world = &reader.resolved().world;
    let id = world
        .lang_item(if exclusive { "scope_mut" } else { "scope" })
        .ok_or("missing standard scope protocol")?;
    if !sigs.traits.contains_key(&id) {
        return Err("missing standard scope protocol".into());
    }
    if crate::record::derived(1, &sigs.invalid_associated_traits, &id) {
        return Err("invalid scope protocol".into());
    }
    let trait_scope = scope.trait_owner.is_some();
    let mut builder = Builder::new(reader, sigs, &*store);
    let receiver = builder.encode(receiver, trait_scope)?;
    let context = builder.function_scope(scope, &scope.bounds)?;
    builder.require(Dependency::Trait(id));
    builder.finish()?;
    let mut env = Environment::new(&builder.program);
    let goal = model::TraitApplication {
        name: trait_name(id),
        receiver,
        types: vec![],
        indices: vec![],
    };
    if env.evidence(&context, &goal).is_err() {
        return Ok(None);
    }
    let member = |name: &str, own: Vec<model::Term>| {
        model::Ty::Assoc(
            goal.name.clone(),
            Box::new(goal.receiver.clone()),
            vec![],
            vec![],
            name.into(),
            own,
        )
    };
    let key = env.normalize(&context, &member("Key", vec![]))?;
    let term = match &key {
        model::Ty::Apply(name, types, indices) if types.is_empty() && indices.is_empty() => name
            .strip_prefix("source data ")
            .and_then(|id| id.parse().ok())
            .map(ItemId)
            .filter(|&id| crate::items::opaque_type(reader, id))
            .map(|id| scope_term(using, id)),
        _ => None,
    };
    let own = vec![term.unwrap_or_else(|| model::Term::Var(scope_key_name(using)))];
    let inside = env.normalize(&context, &member("Inside", own.clone()))?;
    let held = env.normalize(&context, &member("Held", own))?;
    Ok(Some(ScopeEntry {
        key: decode(store, sigs, &key, trait_scope)?,
        inside: decode(store, sigs, &inside, trait_scope)?,
        held: decode(store, sigs, &held, trait_scope)?,
        exclusive,
        evidence: None,
    }))
}

/// The solver's name for the key of the `using` block at node `using`,
/// when that key is of a logical type that is not opaque.
fn scope_key_name(using: u32) -> String {
    format!("source scope {using}")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RequirementFailure {
    TypeArgument(usize),
    Copy(usize),
    Discard(usize),
    Bound(usize),
    /// finding what meets the bound goes on too long
    Endless(usize),
}

/// Logical primitives, tuples and declarations carry their own evidence.
/// Abstract parameters still require a witness outside this query.
fn known_logical(sigs: &Sigs, store: &impl ReadTypes, ty: Ty) -> bool {
    match store.read_kind(ty) {
        Kind::Tuple(l) => {
            (0..store.read_len(l)).all(|i| known_logical(sigs, store, store.read_at(l, i)))
        }
        Kind::Adt(id, _) => {
            crate::record::record(crate::record::Dep::Item(id));
            sigs.adts.get(&id).is_some_and(|a| a.logical)
        }
        kind => kind.logical(),
    }
}

/// Whether trait `id` requires `wanted` of its receiver, itself or
/// through its supertraits (`Corp: Typed`).
fn requires_trait(sigs: &Sigs, id: ItemId, wanted: ItemId, depth: usize) -> bool {
    id == wanted
        || depth < 32
            && sigs.traits.get(&id).is_some_and(|t| {
                t.bounds
                    .iter()
                    .any(|b| requires_trait(sigs, b.interface, wanted, depth + 1))
            })
}

/// Check the supertraits represented in Core. A logical interface can
/// require a logical carrier through its checked witness.
pub fn unsupported_supertrait(
    resolved: &proverb_resolve::Resolved,
    tr: &crate::items::TraitSig,
    logical_interface: bool,
) -> Option<proverb_syntax::Span> {
    let reader = Reader::new(resolved);
    let bounds = reader.node(tr.file, tr.node).child(K::Bounds)?;
    bounds.children().filter(|node| node.kind() == K::Bound).find_map(|bound| {
        let path = bound.child(K::PathType);
        let target = path.and_then(last_segment).and_then(|n| reader.def(tr.file, n.index()));
        let supported = matches!(target, Some(Def::Item(id)) if resolved.world.item(id).kind == ItemKind::Interface)
            || (logical_interface
                && matches!(target, Some(Def::Builtin(i)) if proverb_resolve::names::BUILTIN[i as usize].0 == "Logical"));
        let represented = supported
            && bound.child(K::Question).is_none() && bound.child(K::Bang).is_none()
            && path.is_some_and(|path| path.child(K::ValueArgs).is_none());
        (!represented).then(|| bound.span())
    })
}

/// Extend the short lookup candidates with the applications implied by their
/// declared bounds.
pub(crate) fn extend_method_bounds(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut impl Store,
    available: &mut Vec<TraitApplication>,
) -> Result<()> {
    if !available.iter().any(|b| {
        sigs.traits
            .get(&b.interface)
            .is_some_and(|tr| !tr.bounds.is_empty())
    }) {
        return Ok(());
    }
    let mut builder = Builder::new(reader, sigs, &*store);
    // Only trait headers determine which members are in scope. An unrelated
    // concrete implementation or its associated definitions cannot affect lookup.
    let mut pending: Vec<_> = available.iter().map(|b| b.interface).collect();
    let mut visited = FastSet::default();
    while let Some(id) = pending.pop() {
        if !visited.insert(id) {
            continue;
        }
        let tr = sigs.traits.get(&id).ok_or("unavailable trait header")?;
        let decl = reader.node(tr.file, tr.node);
        if decl.child(K::WhereClause).is_some() {
            // a `where` clause may require a trait of any type
            return close_bounds(sigs, store, available, CLOSURE_LIMIT);
        }
        let inherited = decl
            .child(K::Bounds)
            .into_iter()
            .flat_map(|bs| bs.children())
            .filter(|b| b.kind() == K::Bound)
            .map(|b| b.index());
        for node in inherited.chain(
            tr.generics
                .iter()
                .flat_map(|p| p.bound_nodes.iter().copied()),
        ) {
            let target = reader
                .node(tr.file, node)
                .child(K::PathType)
                .and_then(last_segment)
                .and_then(|n| reader.def(tr.file, n.index()));
            if matches!(target, Some(Def::Item(id)) if sigs.traits.contains_key(&id)) {
                builder.written_bound(tr.file, node)?;
            }
        }
        pending.extend(tr.bounds.iter().map(|b| b.interface));
        builder.bounds(&tr.bounds, true)?;
    }
    // the traits a trait requires never lead back to it
    // (`core.check.trait.acyclic`), so the closure ends; a reported cycle
    // is cut off at the limit
    close_bounds(sigs, store, available, CLOSURE_LIMIT)
}

/// The most requirements a closure over `where` clauses collects.
pub(crate) const CLOSURE_LIMIT: usize = 256;

/// Adds what each available bound requires (supertraits and `where`
/// clauses, whatever their receiver), transitively, up to `limit` bounds.
pub(crate) fn close_bounds(
    sigs: &Sigs,
    store: &mut impl Store,
    available: &mut Vec<TraitApplication>,
    limit: usize,
) -> Result<()> {
    let mut next = 0;
    while next < available.len() {
        if available.len() > limit {
            return Err("requirements without end".into());
        }
        let bound = &available[next];
        next += 1;
        let tr = &sigs.traits[&bound.interface];
        let arguments: Vec<_> = std::iter::once(bound.receiver)
            .chain(bound.arguments.iter().copied())
            .collect();
        for parent in &tr.bounds {
            let candidate = parent.instantiate(store, &arguments);
            if !available.contains(&candidate) {
                available.push(candidate);
            }
        }
    }
    Ok(())
}

/// Only the declaring interface can promise fungibility of an associated
/// permission. Check its own projection, in Self-then-parameters order,
/// without consulting concrete implementations or a caller's bounds.
pub(crate) fn fungible_projection(
    reader: &Reader<'_>,
    sigs: &Sigs,
    owner: ItemId,
    member: &crate::items::AssociatedSig,
) -> bool {
    let tr = &sigs.traits[&owner];
    let mut store = crate::ty::Types::new(&sigs.interner);
    let args: Vec<_> = (0..=tr.generics.len())
        .map(|i| store.mk(Kind::Param(i as u32)))
        .collect();
    let args = store.mk_list(&args);
    let none = store.mk_list(&[]);
    let projection = store.mk(Kind::Associated(owner, member.token, args, none));
    let mut bounds = member.bounds.clone();
    bounds.extend_from_slice(&tr.bounds);
    close_bounds(sigs, &mut store, &mut bounds, CLOSURE_LIMIT).is_ok()
        && bounds.iter().any(|b| {
            b.receiver == projection && reader.resolved().world.is_lang(b.interface, "fungible")
        })
}

/// Check assumptions before collecting concrete implementations. The
/// implicit Model bound on a parameter and a declared supertrait do not
/// depend on the validity of unrelated implementations in the client.
pub(crate) fn qualified_evidence(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut impl Store,
    scope: &FnSig,
    goal: &TraitApplication,
    select_impl: bool,
) -> Result<bool> {
    let mut available = scope.bounds.clone();
    if !available.is_empty() {
        extend_method_bounds(reader, sigs, store, &mut available)?;
        if available.contains(goal) {
            return Ok(true);
        }
    }
    let mut builder = Builder::new(reader, sigs, store);
    let context = builder.function_scope(scope, &scope.bounds)?;
    let application = builder.application(goal, scope.trait_owner.is_some())?;
    if context.bounds.contains(&application) {
        return Ok(true);
    }
    let goal = application;
    builder.finish()?;
    let mut env = Environment::new(&builder.program);
    Ok(if select_impl {
        env.evidence(&context, &goal).is_ok()
    } else {
        env.bound_evidence(&context, &goal)
    })
}

pub(crate) enum CallEvidence {
    /// Every implementation the solution uses, and what meets each
    /// requirement, in the order asked.
    Satisfied(Vec<ImplId>, Vec<Picked>),
    Missing(RequirementFailure),
}

/// What meets one requirement of a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Picked {
    /// a bound of the caller, or one it implies
    Bound,
    /// this implementation, at arguments the caller finds by matching
    Impl(ImplId),
    /// one the compiler provides (`gen.scope.tuple`,
    /// `perm.fungible.builtin`)
    Builtin,
}

/// Check class requirements throughout the selected evidence. Matching
/// an implementation head establishes only its type arguments.
pub(crate) fn contract_classes(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &crate::ty::Types<'_>,
    scope: &FnSig,
    root: crate::check::CallImpl,
) -> bool {
    use crate::check::CallImpl;
    let mut pending = vec![root];
    while let Some(evidence) = pending.pop() {
        let (id, args, nested) = match evidence {
            CallImpl::Bound(_) => continue,
            CallImpl::Builtin { nested, .. } => {
                pending.extend(nested);
                continue;
            }
            CallImpl::Impl { id, args, nested } => (id, args, nested),
        };
        let imp = &sigs.impls[id.0 as usize];
        if !imp.equalities.is_empty()
            || Builder::new(reader, sigs, store)
                .check_where_bounds(imp.file, reader.node(imp.file, imp.node))
                .is_err()
            || !matches!(
                parameter_requirements(
                    reader,
                    sigs,
                    store,
                    scope,
                    (imp.file, &imp.generics),
                    &args,
                    &[]
                ),
                Ok(CallEvidence::Satisfied(..))
            )
        {
            return false;
        }
        pending.extend(nested);
    }
    true
}

/// Only validated metadata can answer a requirement query. Unsupported metadata
/// remains an error, separate from a genuine missing requirement.
pub(crate) fn call_requirements(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &impl Store,
    scope: &FnSig,
    callee: &FnSig,
    actual: &[Ty],
    required: &[TraitApplication],
) -> Result<CallEvidence> {
    if actual.len() != callee.generics.len() {
        return Err("unresolved generic argument count".into());
    }
    if reader
        .node(callee.file, callee.node)
        .child(K::WhereClause)
        .is_some()
    {
        return Err("unrepresented function prerequisites".into());
    }
    parameter_requirements(
        reader,
        sigs,
        store,
        scope,
        (callee.file, &callee.generics),
        actual,
        required,
    )
}

/// A ground predicate cannot depend on a caller's choice of arguments.
/// In particular, using function_scope here would let it prove itself.
pub(crate) fn ground_requirement(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &impl Store,
    bound: &TraitApplication,
) -> Result<bool> {
    if sigs.met_by_every(bound.interface) {
        return Ok(true);
    }
    // `Typed` by the type's structure (`logic.typeid`): a ground type's
    // parts are its own
    if Some(bound.interface) == sigs.typed_trait {
        return Ok(sigs
            .typed_parts(store, bound.receiver)
            .is_some_and(|p| p.is_empty()));
    }
    let mut b = Builder::new(reader, sigs, store);
    let goal = b.application(bound, false)?;
    b.finish()?;
    Ok(Environment::new(&b.program)
        .evidence(&Scope::default(), &goal)
        .is_ok())
}

/// Applies to both a selected function and a selected operator implementation.
pub(crate) fn parameter_requirements(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &impl Store,
    scope: &FnSig,
    (file, generics): (FileId, &[Generic]),
    actual: &[Ty],
    required: &[TraitApplication],
) -> Result<CallEvidence> {
    if actual.is_empty() && generics.is_empty() && required.is_empty() {
        return Ok(CallEvidence::Satisfied(Vec::new(), Vec::new()));
    }
    // Scalar classes are intrinsic and bare parameters carry their own.
    // Exact bounds on those parameters already supply the dictionaries.
    // Class checks still run, but need neither projections nor impl search.
    let direct = required.iter().all(|goal| {
        matches!(store.kind(goal.receiver), Kind::Param(_))
            && goal.arguments.is_empty()
            && scope.bounds.contains(goal)
    }) && !actual.is_empty()
        && generics.iter().all(|p| p.kind == GenericKind::Type)
        && actual.iter().all(|t| {
            matches!(
                store.kind(*t),
                Kind::Param(_) | Kind::Bool | Kind::Int(_) | Kind::Float(_) | Kind::Char
            )
        });
    let check = |bounds: &[TraitApplication]| -> Result<CallEvidence> {
        let mut b = Builder::new(reader, sigs, store);
        b.generic_bounds_at(file, generics, |i| {
            actual
                .get(i)
                .is_some_and(|&ty| known_logical(sigs, store, ty))
        })?;
        let trait_scope = scope.trait_owner.is_some();
        let context = if direct {
            b.parameter_scope(scope)?
        } else {
            b.function_scope(scope, bounds)?
        };
        let args = actual
            .iter()
            .zip(generics)
            .enumerate()
            .filter(|(_, (_, p))| p.kind == GenericKind::Type)
            .map(|(i, (t, p))| Ok((i, b.encode(*t, trait_scope)?, p)))
            .collect::<Result<Vec<_>>>()?;
        let goals = if direct {
            vec![]
        } else {
            b.bounds(required, trait_scope)?
        };
        b.finish()?;
        let mut env = Environment::new(&b.program);
        for (i, t, p) in &args {
            if env.well_formed(&context, t).is_err() {
                return Ok(CallEvidence::Missing(RequirementFailure::TypeArgument(*i)));
            }
            if p.copy || !p.maybe_linear {
                let c = env.classes(&context, t)?;
                if p.copy && !c.copy {
                    return Ok(CallEvidence::Missing(RequirementFailure::Copy(*i)));
                }
                if !p.maybe_linear && !c.discard {
                    return Ok(CallEvidence::Missing(RequirementFailure::Discard(*i)));
                }
            }
        }
        if direct {
            return Ok(CallEvidence::Satisfied(
                Vec::new(),
                required.iter().map(|_| Picked::Bound).collect(),
            ));
        }
        let mut picked = Vec::with_capacity(goals.len());
        for (i, goal) in goals.iter().enumerate() {
            // every type meets `Model` (`types.logical.model`): it asks
            // nothing of an implementation
            if sigs.met_by_every(required[i].interface) {
                picked.push(Picked::Bound);
                continue;
            }
            // `Typed` by the type's structure, its parameters by the
            // caller's bounds (`logic.typeid`)
            if Some(required[i].interface) == sigs.typed_trait {
                let met = sigs
                    .typed_parts(store, required[i].receiver)
                    .is_some_and(|parts| {
                        parts.into_iter().all(|t| {
                            scope.bounds.iter().any(|b| {
                                b.receiver == t
                                    && requires_trait(sigs, b.interface, required[i].interface, 0)
                            })
                        })
                    });
                if !met {
                    return Ok(CallEvidence::Missing(RequirementFailure::Bound(i)));
                }
                picked.push(Picked::Bound);
                continue;
            }
            match env.evidence(&context, goal) {
                Err(_) if env.endless() => {
                    return Ok(CallEvidence::Missing(RequirementFailure::Endless(i)));
                }
                Err(_) => return Ok(CallEvidence::Missing(RequirementFailure::Bound(i))),
                Ok(Evidence::Bound) => picked.push(Picked::Bound),
                Ok(Evidence::Implementation(selected, _)) => picked.push(match selected.source {
                    Some(id) => Picked::Impl(id),
                    None => Picked::Builtin,
                }),
            }
        }
        Ok(CallEvidence::Satisfied(
            source_implementations(&env),
            picked,
        ))
    };
    if direct || scope.bounds.is_empty() {
        return check(&[]);
    }
    let verdict = check(&scope.bounds);
    if verdict.is_err() {
        // An unrelated assumed trait can have implementations outside the
        // source query fragment. An independent proof still holds in the
        // caller's stronger scope. Failure in a weaker scope proves nothing.
        // A parameter bound can imply facts about a projection, e.g.
        // T: PartialEq implies ModelOf<T>: PartialEquiv. The latter may
        // need logical witnesses the private solver cannot represent.
        // Keep the parameter bounds for nested requirements such as
        // Option<T>: PartialEq before trying a proof without assumptions.
        let parameters: Vec<_> = scope
            .bounds
            .iter()
            .filter(|b| matches!(store.kind(b.receiver), Kind::Param(_)))
            .cloned()
            .collect();
        if !parameters.is_empty()
            && parameters.len() < scope.bounds.len()
            && let Ok(evidence @ CallEvidence::Satisfied(..)) = check(&parameters)
        {
            return Ok(evidence);
        }
        if let Ok(evidence @ CallEvidence::Satisfied(..)) = check(&[]) {
            return Ok(evidence);
        }
    }
    verdict
}

/// A class a type is asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Class {
    Copy,
    Discard,
}

/// The first of the asked classes that `t` is not known to have.
fn missing_class(
    env: &mut Environment<'_>,
    context: &Scope,
    t: &model::Ty,
    copy: bool,
    discard: bool,
) -> Result<Option<Class>> {
    if !copy && !discard {
        return Ok(None);
    }
    let c = env.classes(context, t)?;
    Ok(if copy && !c.copy {
        Some(Class::Copy)
    } else if discard && !c.discard {
        Some(Class::Discard)
    } else {
        None
    })
}

/// The class an implementation's associated value `ty` lacks of those its
/// trait declares for it (`gen.assoc.discard`); the implementation's
/// parameters are abstract under its bounds.
pub(crate) fn associated_value_classes(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &impl Store,
    (file, generics, assumed): (FileId, &[Generic], &[TraitApplication]),
    ty: Ty,
    copy: bool,
    discard: bool,
) -> Result<Option<Class>> {
    let mut b = Builder::new(reader, sigs, store);
    b.generic_bounds(file, generics)?;
    let context = Scope {
        parameters: parameters(generics, false)?,
        bounds: b.bounds(assumed, false)?,
    };
    let t = b.encode(ty, false)?;
    b.finish()?;
    let mut env = Environment::new(&b.program);
    missing_class(&mut env, &context, &t, copy, discard)
}

/// Whether `ty`, the default of a declaration's parameter `index`, meets
/// that parameter's class and `goals`, its bounds with `ty` in its place;
/// the other parameters are abstract under `assumed`
/// (`gen.param.default.check`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn default_requirements(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &impl Store,
    (file, generics, assumed): (FileId, &[Generic], &[TraitApplication]),
    trait_scope: bool,
    index: usize,
    ty: Ty,
    goals: &[TraitApplication],
) -> Result<Option<RequirementFailure>> {
    let p = &generics[index];
    let mut b = Builder::new(reader, sigs, store);
    b.generic_bounds(file, generics)?;
    let context = Scope {
        parameters: parameters(generics, trait_scope)?,
        bounds: b.bounds(assumed, trait_scope)?,
    };
    let t = b.encode(ty, trait_scope)?;
    let goals = b.bounds(goals, trait_scope)?;
    b.finish()?;
    let mut env = Environment::new(&b.program);
    if env.well_formed(&context, &t).is_err() {
        return Ok(Some(RequirementFailure::TypeArgument(index)));
    }
    match missing_class(&mut env, &context, &t, p.copy, !p.maybe_linear)? {
        Some(Class::Copy) => return Ok(Some(RequirementFailure::Copy(index))),
        Some(Class::Discard) => return Ok(Some(RequirementFailure::Discard(index))),
        None => {}
    }
    for (i, goal) in goals.iter().enumerate() {
        if env.evidence(&context, goal).is_err() {
            return Ok(Some(if env.endless() {
                RequirementFailure::Endless(i)
            } else {
                RequirementFailure::Bound(i)
            }));
        }
    }
    Ok(None)
}

fn source_implementations(env: &Environment<'_>) -> Vec<ImplId> {
    let mut implementations = Vec::new();
    for selected in env.selected_implementations() {
        if let Some(source) = selected.source
            && !implementations.contains(&source)
        {
            implementations.push(source);
        }
    }
    implementations
}

/// A logical index that is no parameter or scope key: an earlier field or
/// parameter, a value, a term written as the argument, or one not known.
/// Selection ignores logical arguments (`gen.impl.coherence`), so it is an
/// atom, the same for the same index, that only an implementation's
/// parameter matches.
fn other_index(kind: Kind) -> model::Term {
    model::Term::Var(format!("source index {kind:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ty::Types;
    use proverb_resolve::{PackageSource, resolve};

    fn query(text: &str) -> Result<Kind> {
        queries(text, &["query"], false).remove(0)
    }
    fn queries(text: &str, names: &[&str], verify_shared: bool) -> Vec<Result<Kind>> {
        let resolved = resolve(vec![PackageSource {
            layout: Default::default(),
            name: "query".into(),
            standard: false,
            shown_under: "query".into(),
            files: vec![("main.prvb".into(), text.into())],
        }]);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let mut sigs = crate::items::collect(&resolved, 1);
        assert!(sigs.diags.is_empty(), "{:?}", sigs.diags);
        let founded = crate::founded::check(&Reader::new(&resolved), &sigs);
        sigs.invalid_associated_traits = founded.rejected;
        sigs.self_requiring_traits = founded.self_requiring;
        names
            .iter()
            .map(|&name| {
                // std may declare a fn of this name as well
                let world = &resolved.world;
                let own = |f: &&FnSig| !world.in_std(world.file(f.file).module);
                let mut own = sigs.fns.iter().filter(own);
                let scope = own.find(|f| f.name == name).unwrap();
                let ask = || {
                    let mut types = Types::new(&sigs.interner);
                    let normalized =
                        normalize(&Reader::new(&resolved), &sigs, &mut types, scope, scope.ret)?;
                    Ok(types.kind(normalized))
                };
                let first = crate::record::scoped(ask);
                if verify_shared {
                    assert_eq!(first, crate::record::scoped(ask));
                    assert_eq!(sigs.checked_programs.1.lock().unwrap().large.len(), 1);
                }
                first.0
            })
            .collect()
    }

    #[test]
    fn shared_trait_replays_reads_and_selects_each_receiver_independently() {
        let mut source = String::from("trait Family { type Out; } ");
        for i in 0..SHARE_AT {
            source.push_str(&format!(
                "struct R{i} {{}} impl Family for R{i} {{ type Out=bool; }} "
            ));
        }
        source.push_str(
            "struct Other {} impl Family for Other { type Out=u32; }
            struct Missing {} struct Boxed<T> { value:T }
            fn first() -> <R0 as Family>::Out;
            fn second() -> <Other as Family>::Out;
            fn absent() -> <Missing as Family>::Out;
            fn local() -> Boxed<<Other as Family>::Out>;",
        );
        let results = queries(&source, &["first", "second", "absent", "local"], true);
        assert_eq!(results[0], Ok(Kind::Bool));
        assert_eq!(results[1], Ok(Kind::Int(IntTy::U32)));
        assert!(results[2].is_err());
        assert!(matches!(results[3], Ok(Kind::Adt(..))));
        source.push_str("impl Family for Other { type Out=u64; }");
        let invalid = queries(&source, &["first", "second"], true);
        assert!(
            invalid
                .iter()
                .all(|v| matches!(v,Err(e) if e.contains("overlap")))
        );
    }
    #[test]
    fn late_trait_base_keeps_local_declarations_and_shares_its_receiver() {
        let mut text = String::from("trait Family {} struct Local {} ");
        for i in 0..SHARE_AT {
            text.push_str(&format!("struct R{i} {{}} impl Family for R{i} {{}} "));
        }
        let resolved = resolve(vec![PackageSource {
            layout: Default::default(),
            name: "query".into(),
            standard: false,
            shown_under: "query".into(),
            files: vec![("main.prvb".into(), text)],
        }]);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let sigs = crate::items::collect(&resolved, 1);
        let reader = Reader::new(&resolved);
        let types = Types::new(&sigs.interner);
        let id = |name: &str| {
            ItemId(
                resolved
                    .world
                    .items
                    .iter()
                    .position(|i| i.name == name)
                    .unwrap() as u32,
            )
        };
        let receiver = Dependency::Data(id("R0"));
        let local = Dependency::Data(id("Local"));
        let ask = || {
            let mut b = Builder::new(&reader, &sigs, &types);
            b.require(local.clone());
            b.require(receiver.clone());
            b.finish().unwrap();
            assert!(b.program.base.is_none());
            b.require(Dependency::Trait(id("Family")));
            b.finish().unwrap();
            let base = b.program.base.as_ref().unwrap();
            assert!(base.closure.contains(&receiver));
            assert!(!b.seen.contains(&receiver));
            assert!(b.seen.contains(&local));
            assert_eq!(b.program.structs.len(), 1);
        };
        assert_eq!(crate::record::scoped(ask), crate::record::scoped(ask));
    }

    #[test]
    fn a_tuple_meets_a_provided_trait_that_a_shared_base_declares() {
        let mut text = String::from(
            "use foundation::perm::Fungible; \
             #[attr(Lang { item: \"scope\" })] pub trait Scope { \
                 type Key; type Inside<k: Self::Key>; type Held<k: Self::Key>: Fungible; \
             } ",
        );
        for i in 0..SHARE_AT {
            text.push_str(&format!("struct R{i} {{}} impl Fungible for R{i} {{}} "));
        }
        let resolved = resolve(vec![PackageSource {
            layout: Default::default(),
            name: "std".into(),
            standard: true,
            shown_under: "std".into(),
            files: vec![("lib.prvb".into(), text)],
        }]);
        let sigs = crate::items::collect(&resolved, 1);
        let reader = Reader::new(&resolved);
        let types = Types::new(&sigs.interner);
        let lang = |name: &str| Dependency::Trait(resolved.world.lang_item(name).unwrap());
        // the tuple is declared before the base and after it, and a second
        // query extends the first
        for order in [
            vec![vec![Dependency::Tuple(2), lang("scope")]],
            vec![vec![lang("scope"), Dependency::Tuple(2)]],
            vec![vec![lang("scope")], vec![Dependency::Tuple(2)]],
        ] {
            let mut b = Builder::new(&reader, &sigs, &types);
            for step in order {
                for d in step {
                    b.require(d);
                }
                b.finish().unwrap();
            }
            assert!(b.program.base.is_some());
            let mut names: Vec<&str> = b.program.impls.iter().map(|i| i.name.as_str()).collect();
            names.sort_unstable();
            assert_eq!(names, ["source tuple fungible 2", "source tuple scope 2"]);
        }
    }
    #[test]
    fn indirect_trait_validation_preserves_mixed_receiver_heads() {
        let mut source = String::from("trait Family { type Out; } ");
        for i in 0..SHARE_AT {
            source.push_str(&format!(
                "struct R{i} {{}} impl Family for R{i} {{ type Out=bool; }} "
            ));
        }
        source.push_str(
            "impl Family for u32 { type Out=char; }
            struct Wrapper<T: Family> { inner:T }
            fn indirect() -> Wrapper<R0>;
            fn scalar() -> <u32 as Family>::Out;",
        );
        let results = queries(&source, &["indirect", "scalar"], true);
        assert!(matches!(results[0], Ok(Kind::Adt(..))));
        assert_eq!(results[1], Ok(Kind::Char));
    }

    #[test]
    fn selection_requires_a_logical_receiver_for_every_candidate() {
        let source = "trait Family: Logical { type Out; } impl Family for () { type Out = bool; }";
        let ask = "fn query() -> <() as Family>::Out;";
        assert_eq!(query(&format!("{source} {ask}")), Ok(Kind::Bool));
        let nominal = "enum State { Empty } impl Family for State { type Out = bool; }";
        assert_eq!(
            query(&format!(
                "{source} #[derive(Logical, Copy)] {nominal} {ask}"
            )),
            Ok(Kind::Bool)
        );
        assert_eq!(
            query(&format!("{source} #[derive(Copy)] {nominal} {ask}")),
            Err("unrepresented logical receiver".into())
        );
        // The result of the selected unit implementation cannot certify the
        // other candidate's receiver, even though it has the same output.
        for receiver in ["u32", "((), u32)"] {
            let other = format!("impl Family for {receiver} {{ type Out = bool; }}");
            assert_eq!(
                query(&format!("{source} {other} {ask}")),
                Err("unrepresented logical receiver".into()),
            );
        }
    }
    #[test]
    fn source_primitive_identity_survives_equal_runtime_widths() {
        let source = "trait Family { type Out; } impl Family for usize { type Out = bool; } impl Family for u64 { type Out = u32; }";
        assert_eq!(
            query(&format!("{source} fn query() -> <usize as Family>::Out;")),
            Ok(Kind::Bool)
        );
        assert_eq!(
            query(&format!("{source} fn query() -> <u64 as Family>::Out;")),
            Ok(Kind::Int(IntTy::U32))
        );
    }
    #[test]
    fn conditional_normalization_keeps_the_declared_prerequisite() {
        let source = "trait Family { type Out; } struct Wrap<T> { value:T } impl Family for bool { type Out=u32; } impl<T:Family> Family for Wrap<T> { type Out=T::Out; }";
        assert_eq!(
            query(&format!(
                "{source} fn query() -> <Wrap<Wrap<bool>> as Family>::Out;"
            )),
            Ok(Kind::Int(IntTy::U32))
        );
        assert!(
            query(&format!(
                "{source} fn query() -> <Wrap<char> as Family>::Out;"
            ))
            .is_err()
        );
        assert!(matches!(
            query(&format!("{source} fn query<T:Family>() -> T::Out;")),
            Ok(Kind::Associated(..))
        ));
    }
    #[test]
    fn conditional_candidate_requires_its_predicate_only_when_selected() {
        let source = "trait Family { type Out; } impl Family for bool { type Out=u32; }
            trait Required {} impl Family for char where char:Required { type Out=u64; }";
        let project = |receiver: &str, evidence: &str| {
            query(&format!(
                "{source} {evidence} fn query() -> <{receiver} as Family>::Out;"
            ))
        };
        assert_eq!(project("bool", ""), Ok(Kind::Int(IntTy::U32)));
        assert!(project("char", "").is_err());
        assert_eq!(
            project("char", "impl Required for char {}"),
            Ok(Kind::Int(IntTy::U64))
        );
    }

    #[test]
    fn validation_precedes_resolution_even_for_unused_candidates() {
        let source = "trait Family { type Out; } impl Family for bool { type Out=u32; }";
        for invalid in [
            "impl Family for char { type Out=<char as Family>::Out; }",
            "impl<T: Family> Family for (T,) { type Out=<((T,),) as Family>::Out; }",
        ] {
            // refused, or the projection of a trait with a definition
            // against its rule, which is not worked out
            let result = query(&format!(
                "{source} {invalid} fn query() -> <bool as Family>::Out;"
            ));
            assert!(matches!(result, Err(_) | Ok(Kind::Error)), "{invalid}");
        }
        // value indices on a type that takes none are refused where they
        // are written, before any candidate is resolved
        let resolved = resolve(vec![PackageSource {
            layout: Default::default(),
            name: "query".into(),
            standard: false,
            shown_under: "query".into(),
            files: vec![(
                "main.prvb".into(),
                format!(
                    "{source} struct Plain {{}} type Alias=Plain(7); impl Family for char {{ type Out=Alias; }}"
                ),
            )],
        }]);
        let sigs = crate::items::collect(&resolved, 1);
        assert!(
            sigs.diags.iter().any(|(_, d)| d.code.0 == 201),
            "{:?}",
            sigs.diags
        );
    }
    #[test]
    fn a_type_that_implements_drop_is_discard_whatever_its_fields_are() {
        // `type Out` asks for `Discard`, so `Out = Auto` is one more use
        let source = "#[derive(!Discard)] struct Share {} struct Auto<T: ?Discard> { share: Share, t: T } impl<T: ?Discard> Drop for Auto<T> { fn drop(&mut self) {} } trait Family { type Out; } impl Family for bool { type Out=Auto<Share>; } impl Family for Auto<Share> { type Out=u32; }";
        assert_eq!(
            query(&format!(
                "{source} fn query() -> <<bool as Family>::Out as Family>::Out;"
            )),
            Ok(Kind::Int(IntTy::U32))
        );
        let linear = "#[derive(!Discard)] struct Share {} trait Family { type Out; } impl Family for bool { type Out=Share; } fn query() -> <bool as Family>::Out;";
        assert!(query(linear).is_err());
    }
    #[test]
    fn proof_fields_ask_nothing_and_where_clauses_ask_their_bounds() {
        let family = "trait Family { type Out; }";
        let proof = "struct Small { n: u32, h: @(n < 5) } impl Family for Small { type Out=u32; } fn query() -> <Small as Family>::Out;";
        assert_eq!(
            query(&format!("{family} {proof}")),
            Ok(Kind::Int(IntTy::U32))
        );
        let bounded = "trait Tag {} impl Tag for u32 {} struct Tagged<T> where T: Tag { t: T } impl Family for Tagged<u32> { type Out=u32; }";
        assert_eq!(
            query(&format!(
                "{family} {bounded} fn query() -> <Tagged<u32> as Family>::Out;"
            )),
            Ok(Kind::Int(IntTy::U32))
        );
        let unmet =
            "impl Family for bool { type Out=Tagged<char>; } fn query() -> <bool as Family>::Out;";
        assert!(query(&format!("{family} {bounded} {unmet}")).is_err());
    }
    #[test]
    fn associated_class_obligations_are_checked_before_normalizing() {
        let source = "trait Family { type Out:Copy; } struct MoveOnly { } impl Family for bool { type Out=MoveOnly; } fn query() -> <bool as Family>::Out;";
        assert!(query(source).is_err());
    }
}
