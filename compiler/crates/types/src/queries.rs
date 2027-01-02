//! Private generic queries over source identity. The source solver only
//! consumes declaration metadata. Chapter 13 checks emitted evidence independently.
mod catalog;
mod declarations;
mod environment;
mod matching;
mod model;
mod substitute;
use crate::items::{
    AdtKind, FnSig, Generic, GenericKind, ImplId, Reader, Sigs, TraitApplication, last_segment,
    std_name,
};
use crate::ty::{Kind, Std, Store, Ty};
use environment::{Environment, Evidence, Scope};
pub(crate) use model::{Asked, Class};
use proverb_resolve::{Def, FileId, ItemId, ItemKind};
use proverb_syntax::hash::FastHasher;
use proverb_syntax::{Kind as K, Node};
use std::sync::Arc;

use proverb_layered::List;

pub(crate) use catalog::Catalog;
use catalog::{Candidates, Declaration};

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
/// A parameter by its position among those in scope. A trait's `Self` comes
/// first in its own scope and in its members'.
fn parameter(trait_scope: bool, n: u32) -> model::Param {
    match (trait_scope, n) {
        (true, 0) => model::Param::Own,
        (true, n) => model::Param::At(n - 1),
        (false, n) => model::Param::At(n),
    }
}
/// Writes types and requirements of the source for the solver, and collects
/// the declarations they name.
struct Builder<'a, 'r, S> {
    reader: &'a Reader<'r>,
    sigs: &'a Sigs,
    store: &'a S,
    needs: Vec<ItemId>,
    opaques: Vec<(Ty, bool)>,
    binders: Vec<crate::ty::List>,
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
            asked: Asked {
                copy: p.copy || counts,
                literal: p.literal || counts,
                ..asked(p)
            },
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
            needs: vec![],
            opaques: vec![],
            binders: vec![],
        }
    }
    /// Make each opaque result available only through its declared
    /// bounds, instantiated at the caller's arguments (gen.some.opaque).
    fn scope_opaques(&mut self, scope: &mut Scope) -> Result<()> {
        let mut next = 0;
        while let Some(&(ty, trait_scope)) = self.opaques.get(next) {
            next += 1;
            let Kind::Opaque(f, k, args) = self.store.read_kind(ty) else {
                unreachable!()
            };
            let sig = &self.sigs.fns[f.0 as usize];
            let binder = &sig.opaques[k as usize];
            let param = model::Param::Opaque(ty);
            scope.parameters.push(model::TypeParameter {
                name: param,
                asked: Asked {
                    copy: binder.copy,
                    discard: !binder.maybe_linear,
                    send: !binder.maybe_local,
                    literal: false,
                },
            });
            let mut sub = substitute::Substitution::default();
            for (i, g) in sig.generics.iter().enumerate() {
                let arg = self.store.read_at(args, i);
                let key = parameter(sig.trait_owner.is_some(), i as u32);
                if g.kind == GenericKind::Logical {
                    sub.indices.insert(key, self.index_term(arg, trait_scope));
                } else {
                    sub.types.insert(key, self.encode(arg, trait_scope)?);
                }
            }
            for b in &binder.bounds {
                let mut bound = b.clone();
                bound.receiver = ty;
                let a = self.application(&bound, sig.trait_owner.is_some())?;
                scope.bounds.push(sub.application(&a));
            }
        }
        Ok(())
    }
    fn parameter_scope(&self, scope: &FnSig) -> Result<Scope> {
        self.function_where_bounds(scope)?;
        self.generic_bounds_at(scope.file, &scope.generics, true, |_| false)?;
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
            self.needs.push(model);
            out.push(model::TraitApplication {
                interface: model,
                receiver: model::Ty::Param(parameter(trait_scope, index as u32)),
                types: List::new(),
                indices: List::new(),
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
        // its one associated type, `M`
        let Some(member) = self.sigs.traits.get(&model).and_then(|t| {
            let m = t.associated.iter().find(|a| a.name == "M")?;
            Some(m.token)
        }) else {
            return vec![];
        };
        bounds
            .iter()
            .filter(|b| b.interface != model && matches!(b.receiver, model::Ty::Param(_)))
            .map(|b| model::TraitApplication {
                receiver: model::Ty::Assoc(
                    model,
                    Arc::new(b.receiver.clone()),
                    List::new(),
                    List::new(),
                    member,
                    List::new(),
                ),
                ..b.clone()
            })
            .collect()
    }
    fn encode(&mut self, t: Ty, trait_scope: bool) -> Result<model::Ty> {
        Ok(match self.store.read_kind(t) {
            // Core's own `str` has no fields, and is dropped but not copied
            kind @ (Kind::Int(_)
            | Kind::Float(_)
            | Kind::Char
            | Kind::Never
            | Kind::Bool
            | Kind::Str
            | Kind::Nat
            | Kind::LogicInt
            | Kind::Prop
            | Kind::Proof
            | Kind::Numeral(_)) => model::Ty::Atom(kind),
            kind @ Kind::Any(binders, body) => {
                self.binders.push(binders);
                let payload = self.encode(body, trait_scope);
                self.binders.pop();
                match payload {
                    Ok(body) => {
                        model::Ty::Apply(model::Data::Any(kind), [body].into(), List::new())
                    }
                    // An unsupported payload must not prevent matching a
                    // wrapper for an unrelated trait query.
                    Err(_) => model::Ty::Atom(kind),
                }
            }
            Kind::BoundVar(depth, i) => {
                let list = *self
                    .binders
                    .iter()
                    .rev()
                    .nth(depth as usize)
                    .ok_or("unbound Any parameter")?;
                if i as usize >= self.store.read_len(list) {
                    return Err("invalid Any binder".into());
                }
                let Kind::Hidden(_, flags) =
                    self.store.read_kind(self.store.read_at(list, i as usize))
                else {
                    return Err("invalid Any binder".into());
                };
                model::Ty::Apply(
                    model::Data::Bound(depth, i, flags),
                    List::new(),
                    List::new(),
                )
            }
            Kind::Arrow(a, b) => model::Ty::Apply(
                model::Data::Arrow,
                [self.encode(a, trait_scope)?, self.encode(b, trait_scope)?].into(),
                List::new(),
            ),
            Kind::Opaque(..) => {
                if !self.opaques.iter().any(|(u, _)| *u == t) {
                    self.opaques.push((t, trait_scope));
                }
                model::Ty::Param(model::Param::Opaque(t))
            }
            Kind::Param(i) => model::Ty::Param(parameter(trait_scope, i)),
            Kind::Tuple(l) => {
                let parts = (0..self.store.read_len(l))
                    .map(|i| self.encode(self.store.read_at(l, i), trait_scope))
                    .collect::<Result<_>>()?;
                model::Ty::Apply(model::Data::Tuple, parts, List::new())
            }
            Kind::Adt(id, l) => {
                self.needs.push(id);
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
                            Kind::ScopedIndex(_, actual) | Kind::LocalIndex(_, actual)
                                if binder.opaque_index.is_some_and(|i| i != actual) =>
                            {
                                model::Term::Var(model::Param::Unnamed(argument))
                            }
                            _ => self.index_term(argument, trait_scope),
                        });
                    } else {
                        types.push(self.encode(argument, trait_scope)?);
                    }
                }
                model::Ty::Apply(model::Data::Item(id), types.into(), indices.into())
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
                self.needs.push(id);
                // its own index arguments are part of its identity
                // (`gen.assoc`)
                let indices = (0..self.store.read_len(own))
                    .map(|i| self.index_term(self.store.read_at(own, i), trait_scope))
                    .collect();
                model::Ty::Assoc(
                    id,
                    Arc::new(self.encode(self.store.read_at(l, 0), trait_scope)?),
                    (1..self.store.read_len(l))
                        .map(|i| self.encode(self.store.read_at(l, i), trait_scope))
                        .collect::<Result<_>>()?,
                    List::new(),
                    member,
                    indices,
                )
            }
            Kind::Std(s @ (Std::Ptr | Std::Static), l) if self.store.read_len(l) == 1 => {
                let target = Arc::new(self.encode(self.store.read_at(l, 0), trait_scope)?);
                match s {
                    Std::Static => model::Ty::Static(target),
                    _ => model::Ty::Ptr(target),
                }
            }
            Kind::Array(t, n) => model::Ty::Array(
                Arc::new(self.encode(t, trait_scope)?),
                Arc::new(self.encode(n, trait_scope)?),
            ),
            Kind::Slice(t) => model::Ty::Slice(Arc::new(self.encode(t, trait_scope)?)),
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
                let ret = Arc::new(self.encode(r, trait_scope)?);
                if ext {
                    model::Ty::ExternFn(params.into(), ret)
                } else {
                    model::Ty::FnPtr(params.into(), ret)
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
        self.needs.push(a.interface);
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
            interface: a.interface,
            receiver: self.encode(a.receiver, trait_scope)?,
            types: types.into(),
            indices: indices.into(),
        })
    }
    /// A logical argument by its name to the solver: a parameter, a scope's
    /// key, a logical local, a numeral or a named constant. Any other, a
    /// value or a term written as the argument, is only itself: selection
    /// ignores logical arguments (`gen.impl.coherence`), so that only an
    /// implementation's parameter matches it.
    fn index_term(&self, t: Ty, trait_scope: bool) -> model::Term {
        match self.store.read_kind(t) {
            Kind::Param(index) => model::Term::Var(parameter(trait_scope, index)),
            Kind::ScopedIndex(scope, actual) => model::Term::Scope(scope, actual),
            Kind::LocalIndex(decl, _) => model::Term::Var(model::Param::Member(decl)),
            Kind::ScopeKey(using) => model::Term::Var(model::Param::Key(using)),
            Kind::KeyPart(key, i) => {
                model::Term::Part(i as usize, Box::new(self.index_term(key, trait_scope)))
            }
            Kind::LocalTerm(decl) => model::Term::Var(model::Param::Member(decl)),
            Kind::Numeral(n) => model::Term::Number(n),
            Kind::Constant(id) => model::Term::Constant(id),
            _ => model::Term::Var(model::Param::Unnamed(t)),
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
        self.written_bound_at(file, node, false, || false)
    }

    fn written_bound_at(
        &self,
        file: FileId,
        node: u32,
        closed: bool,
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
        // Closed is checked separately at function calls (closed_arguments).
        // It supplies no dictionary and must not mask the other bounds.
        let closed = closed
            && matches!(std_name(def), Some(("Closed", _, _)))
            && bound.child(K::Question).is_none()
            && bound.child(K::Bang).is_none();
        if logical
            || closed
            || matches!(
                std_name(def),
                Some(("Copy" | "Discard" | "Send" | "Literal", _, _))
            )
        {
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
        self.generic_bounds_at(file, ps, false, |_| false)
    }

    /// The written bounds of `ps`, where `logical` says that the parameter
    /// at a position is known to stand for a logical type.
    fn generic_bounds_at(
        &self,
        file: FileId,
        ps: &[Generic],
        function: bool,
        logical: impl Fn(usize) -> bool,
    ) -> Result<()> {
        for (i, p) in ps.iter().enumerate() {
            if p.kind == GenericKind::Logical {
                continue;
            }
            for &n in &p.bound_nodes {
                self.written_bound_at(file, n, function && p.closed, || logical(i))?;
            }
        }
        Ok(())
    }
    /// `check_where_bounds` of a function. Its `Self` is a parameter in a
    /// trait, and elsewhere a type that need not be one.
    fn function_where_bounds(&self, f: &FnSig) -> Result<()> {
        let trait_self = f.trait_owner.is_some() && f.owner.is_none();
        self.check_where_bounds(f.file, self.reader.node(f.file, f.node), trait_self)
    }
    fn check_where_bounds(&self, file: FileId, node: Node<'_>, trait_self: bool) -> Result<()> {
        // Signature collection puts ordinary trait predicates from
        // both spellings in the declaration's bounds, and a class of a
        // parameter with the parameter. A class of any other type has no
        // place in either, so it must not be silently dropped from the
        // selection query.
        if let Some(clause) = node.child(K::WhereClause) {
            for pred in clause.children().filter(|p| p.kind() == K::WherePred) {
                let bounds = pred
                    .child(K::Bounds)
                    .ok_or("unrepresented where predicate")?;
                let of_parameter = crate::items::where_receiver(self.reader, file, pred)
                    .is_some_and(|def| match def {
                        Def::Local(l) => l.kind == proverb_resolve::LocalKind::Generic,
                        Def::SelfType => trait_self,
                        _ => false,
                    });
                for bound in bounds.children().filter(|b| b.kind() == K::Bound) {
                    self.written_bound(file, bound.index())?;
                    let def = bound
                        .child(K::PathType)
                        .and_then(last_segment)
                        .and_then(|n| self.reader.def(file, n.index()));
                    let class = matches!(std_name(def), Some(("Copy" | "Discard" | "Send", _, _)));
                    if !(class && of_parameter && bound.child(K::Question).is_none())
                        && !matches!(def, Some(Def::Item(id)) if self.reader.item(id).kind == ItemKind::Interface)
                    {
                        return Err("unrepresented class requirement in a where clause".into());
                    }
                }
            }
        }
        Ok(())
    }

    fn declaration(&mut self, id: ItemId) -> Result<Declaration> {
        if self.sigs.adts.contains_key(&id) {
            self.data_decl(id).map(Declaration::Data)
        } else {
            self.trait_decl(id).map(Declaration::Trait)
        }
    }
    fn trait_decl(&mut self, id: ItemId) -> Result<Candidates> {
        let t = self
            .sigs
            .traits
            .get(&id)
            .ok_or("unavailable trait declaration")?;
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
            let own = a.indices.iter().map(|i| model::Param::Member(i.decl));
            let indices: Vec<model::Param> = own.collect();
            // a bound of `type Held<k: Self::Key>: Fungible` is on the
            // member at its own parameters, `Self::Held<k>`
            let mut bounds = self.bounds(&a.bounds, true)?;
            for b in &mut bounds {
                if let model::Ty::Assoc(.., member, own) = &mut b.receiver
                    && *member == a.token
                    && own.is_empty()
                {
                    *own = indices.iter().copied().map(model::Term::Var).collect();
                }
            }
            associated.push(model::AssociatedDecl {
                token: a.token,
                indices,
                // a logical value is copied and dropped freely
                asked: Asked {
                    copy: a.copy || a.logical,
                    discard: a.discard || a.logical,
                    send: a.send,
                    literal: false,
                },
                bounds,
            });
        }
        let declaration = model::TraitDecl {
            id,
            send: !t.local,
            fungible: self.reader.unrecorded().world.is_lang(id, "fungible"),
            scope: self.reader.unrecorded().world.is_lang(id, "scope"),
            parameters: ps,
            indices: trait_indices,
            bounds,
            associated,
            typed: Some(id) == self.sigs.typed_trait,
            model: Some(id) == self.sigs.model_trait,
            drop: Some(id) == self.sigs.drop_trait,
        };
        let mut implementations = vec![];
        // Every candidate is represented, including unused implementations.
        // Every type has a model (`types.logical.model`): `Model` is met
        // by each type, an implementation only says which model.
        let model = Some(id) == self.sigs.model_trait;
        for selected in self
            .sigs
            .impls_of_trait
            .get(&id)
            .filter(|_| !model)
            .into_iter()
            .flat_map(|all| all.iter())
        {
            let i = selected.0 as usize;
            let imp = &self.sigs.impls[i];
            // one for a type in error, which is reported there, stands for no
            // type, and the others still hold
            let mut head =
                std::iter::once(imp.self_ty).chain(imp.interface_args.iter().flatten().copied());
            if head.any(|t| in_error(self.store, t)) {
                continue;
            }
            let node = self.reader.node(imp.file, imp.node);
            self.check_where_bounds(imp.file, node, false)?;
            if node
                .children()
                .any(|n| n.kind() == K::PathType && n.child(K::ValueArgs).is_some())
            {
                return Err("unrepresented implementation requirements".into());
            }
            self.generic_bounds(imp.file, &imp.generics)?;
            let ps = parameters(&imp.generics, false)?;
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
            let member = |name: &str| {
                let declared = t.associated.iter().find(|a| a.name == name);
                declared
                    .map(|a| a.token)
                    .ok_or("an associated definition the trait does not declare")
            };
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
                    token: member(&a.name)?,
                    indices: a
                        .indices
                        .iter()
                        .map(|i| model::Param::Member(i.decl))
                        .collect(),
                    value: self.encode(value, false)?,
                });
            }
            for (name, value) in &imp.inherited {
                associated.push(model::AssociatedDefinition {
                    token: member(name)?,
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
            implementations.push(model::ImplDecl {
                source: *selected,
                projected,
                fixed,
                parameters: ps,
                indices,
                application: app,
                bounds,
                associated,
            });
        }
        Ok(Candidates::new(declaration, implementations))
    }
    /// The `Drop` of a type, at the type's own parameters: it is written at
    /// those, in order (`core.check.drop-def`).
    fn own_drop(&mut self, id: ItemId) -> Result<Option<model::OwnDrop>> {
        let Some(imp) = self.sigs.drop_impl(id) else {
            return Ok(None);
        };
        let own: Vec<TraitApplication> = (imp.bounds.iter())
            .filter(|b| Some(b.interface) == self.sigs.drop_trait)
            .cloned()
            .collect();
        let bounds = self.bounds(&own, false)?;
        let mut contract = vec![];
        for name in ["Needs", "NeedsMut", "Gives"] {
            // one that is left out is reported at the implementation
            if let Some(value) = imp.associated_value(name) {
                contract.push(self.encode(value, false)?);
            }
        }
        Ok(Some(model::OwnDrop { bounds, contract }))
    }
    fn data_decl(&mut self, id: ItemId) -> Result<model::DataDecl> {
        let a = self
            .sigs
            .adts
            .get(&id)
            .ok_or("unavailable data declaration")?;
        let node = self.reader.node(a.file, self.reader.item(id).node);
        if node.child(K::Params).is_some() {
            return Err("unrepresented data requirements".into());
        }
        self.check_where_bounds(a.file, node, false)?;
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
            // A direct macro invocation declares items. Its requirements
            // are checked at publication, never as classes of this ADT.
            if matches!(def, Some(Def::Item(entry)) if self.reader.item(entry).kind == ItemKind::Macro)
                && b.child(K::Bang).is_none()
                && b.child(K::Question).is_none()
            {
                continue;
            }
            // Validate the marker's spelling even when this declaration
            // already supplies the logical evidence.
            self.written_bound_at(class_file, b.index(), false, || a.logical)?;
            if a.logical && matches!(std_name(def), Some(("Logical", _, true))) {
                continue;
            }
            if let Some(Def::Item(interface)) = def
                && (self.reader.represented_derive(self.sigs, class_file, b, interface)
                    // A pending trait request adds no data class. Its
                    // dictionary is available only after publication and
                    // require_expanded_derives still checks every request.
                    || (self.sigs.incomplete_members(id)
                        && self.reader.item(interface).kind == proverb_resolve::ItemKind::Interface
                        && b.child(K::Bang).is_none()))
            {
                continue;
            }
            if !matches!(
                std_name(def),
                Some(("Copy" | "Discard" | "Send" | "Literal", _, _))
            ) {
                return Err("unrepresented data class requirement".into());
            }
        }
        // `T: Logical` is asked of each argument where the type is written,
        // and adds nothing to the data's other classes.
        self.generic_bounds_at(a.file, &a.generics, false, |_| true)?;
        let parameters = parameters(&a.generics, false)?;
        let bounds = self.bounds(&a.bounds, false)?;
        let mut fields = vec![];
        // A proof or a logical value (`captured: ModelOf<T>`) is copied and
        // dropped freely: it adds no class requirement. Any other logical
        // field has the classes of its type, as the parameter in
        // `e: R` with `R: Charter` does.
        let adds_nothing = |f: &crate::items::FieldSig| {
            f.logical && (f.proof || self.sigs.logical_value(self.store.read_kind(f.ty)))
        };
        for f in a.fields.iter().filter(|f| !adds_nothing(f)) {
            fields.push(self.encode(f.ty, false)?);
        }
        for v in &a.variants {
            for t in &v.payload {
                fields.push(self.encode(*t, false)?);
            }
        }
        let (mut one_thread, mut reached) = (false, vec![]);
        if let Some(row) = self.sigs.reached.get(&id) {
            one_thread = row.one_thread;
            for &t in &row.parts {
                reached.push(self.encode(t, false)?);
            }
        }
        Ok(model::DataDecl {
            parameters,
            one_thread,
            reached,
            indices: a
                .generics
                .iter()
                .enumerate()
                .filter(|(_, p)| p.kind == GenericKind::Logical)
                .map(|(i, _)| parameter(false, i as u32))
                .collect(),
            bounds,
            fields,
            copy: a.copy,
            discard: !a.not_discard,
            literal: a.literal,
            drops: self.own_drop(id)?,
            merged: a.merged,
            union: a.kind == AdtKind::Union,
        })
    }
    /// Make what has been written ready to be asked about.
    fn finish(&self) -> Result<&'a Catalog> {
        let catalog = &self.sigs.solver;
        catalog.require(self.reader, self.sigs, &self.needs)?;
        Ok(catalog)
    }
    /// The same without a check of what types hold and implementations
    /// define: for a query whose answer is an error of one of those.
    fn finish_unchecked(&self) -> Result<&'a Catalog> {
        let catalog = &self.sigs.solver;
        catalog.require_unchecked(self.reader, self.sigs, &self.needs)?;
        Ok(catalog)
    }
}
/// A logical index as `encode` writes it: a parameter, or a lending
/// scope's key.
fn decode_index(
    store: &mut impl Store,
    sigs: &Sigs,
    term: &model::Term,
    trait_scope: bool,
) -> Result<Ty> {
    match term {
        model::Term::Var(model::Param::Key(using)) => Ok(store.mk(Kind::ScopeKey(*using))),
        model::Term::Var(model::Param::Member(decl)) => Ok(store.mk(Kind::LocalTerm(*decl))),
        model::Term::Var(p) => decode(store, sigs, &model::Ty::Param(*p), trait_scope),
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
        model::Ty::Atom(kind) => *kind,
        model::Ty::Param(p) => Kind::Param(match (trait_scope, *p) {
            (_, model::Param::Opaque(t)) => return Ok(t),
            (true, model::Param::Own) => 0,
            (true, model::Param::At(n)) => n + 1,
            (false, model::Param::At(n)) => n,
            (false, model::Param::Own)
            | (_, model::Param::Member(_) | model::Param::Key(_) | model::Param::Unnamed(_)) => {
                return Err("unknown source parameter".into());
            }
        }),
        model::Ty::Array(t, n) => Kind::Array(
            decode(store, sigs, t, trait_scope)?,
            decode(store, sigs, n, trait_scope)?,
        ),
        model::Ty::Slice(t) => Kind::Slice(decode(store, sigs, t, trait_scope)?),
        model::Ty::FnPtr(ps, r) | model::Ty::ExternFn(ps, r) => {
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
            let ext = matches!(t, model::Ty::ExternFn(..));
            Kind::FnPtr(l, decode(store, sigs, r, trait_scope)?, ext)
        }
        model::Ty::Ptr(t) => {
            let t = decode(store, sigs, t, trait_scope)?;
            Kind::Std(Std::Ptr, store.mk_list(&[t]))
        }
        model::Ty::Apply(data, args, indices) if indices.is_empty() => {
            let ts = args
                .iter()
                .map(|t| decode(store, sigs, t, trait_scope))
                .collect::<Result<Vec<_>>>()?;
            match (data, &ts[..]) {
                (model::Data::Arrow, &[a, b]) => Kind::Arrow(a, b),
                (model::Data::Arrow, _) => return Err("wrong source arrow arity".into()),
                (model::Data::Item(id), _) => Kind::Adt(*id, store.mk_list(&ts)),
                (model::Data::Any(kind), _) => *kind,
                (model::Data::Bound(depth, i, _), _) => Kind::BoundVar(*depth, *i),
                (model::Data::Tuple, _) => Kind::Tuple(store.mk_list(&ts)),
            }
        }
        // a struct's logical indices go back where its declaration has
        // them, among its type arguments (`encode`)
        model::Ty::Apply(data, args, indices) => {
            let model::Data::Item(id) = *data else {
                return Err("unknown source constructor".into());
            };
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
        model::Ty::Assoc(id, receiver, args, outer, member, indices) if outer.is_empty() => {
            let ts = std::iter::once(receiver.as_ref())
                .chain(args)
                .map(|t| decode(store, sigs, t, trait_scope))
                .collect::<Result<Vec<_>>>()?;
            let own = indices
                .iter()
                .map(|t| decode_index(store, sigs, t, trait_scope))
                .collect::<Result<Vec<_>>>()?;
            let (l, own) = (store.mk_list(&ts), store.mk_list(&own));
            Kind::Associated(*id, *member, l, own)
        }
        _ => return Err("unrepresented query result".into()),
    };
    Ok(store.mk(kind))
}

/// Whether a type or one it is made of is one that was reported as an error.
fn in_error(store: &impl ReadTypes, t: Ty) -> bool {
    match store.read_kind(t) {
        Kind::Error => true,
        Kind::Associated(_, _, l, _) | Kind::Adt(_, l) | Kind::Tuple(l) | Kind::Std(_, l) => {
            (0..store.read_len(l)).any(|i| in_error(store, store.read_at(l, i)))
        }
        Kind::Array(t, _) | Kind::Slice(t) | Kind::Lent(t, _) | Kind::Entry(t, _) => {
            in_error(store, t)
        }
        _ => false,
    }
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
    normal_form(reader, sigs, store, scope, &scope.bounds, t)
}

fn normal_form(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut impl Store,
    scope: &FnSig,
    bounds: &[TraitApplication],
    t: Ty,
) -> Result<Ty> {
    let trait_scope = scope.trait_owner.is_some();
    let mut b = Builder::new(reader, sigs, &*store);
    let input = b.encode(t, trait_scope)?;
    let mut context = b.function_scope(scope, bounds)?;
    b.scope_opaques(&mut context)?;
    let result = Environment::new(b.finish()?, &context).normalize(&input)?;
    decode(store, sigs, &result, trait_scope)
}

/// [`normalize`] in a function with bounds of which the solver cannot
/// represent some: by the others.
pub(crate) fn normalize_by_others(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut impl Store,
    scope: &FnSig,
    t: Ty,
) -> Result<Ty> {
    let trait_scope = scope.trait_owner.is_some();
    let represented = |bound: &&TraitApplication| {
        let mut b = Builder::new(reader, sigs, &*store);
        b.application(bound, trait_scope).is_ok() && b.finish().is_ok()
    };
    let bounds: Vec<TraitApplication> =
        (scope.bounds.iter()).filter(represented).cloned().collect();
    if bounds.len() == scope.bounds.len() {
        return Err("every bound is represented".into());
    }
    normal_form(reader, sigs, store, scope, &bounds, t)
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
                .get(p.name)
                .ok_or("undetermined comparison parameter")?;
            decode(store, sigs, argument, caller_trait)
        })
        .collect::<Result<_>>()
        .map(Some)
}

/// Ask what a receiver's implementation of a language trait gives the trait's
/// associated types, each by its name and its own index terms; `None` where
/// the receiver does not implement it.
fn standard_projections<const N: usize>(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut impl Store,
    scope: &FnSig,
    receiver: Ty,
    lang: &str,
    ask: impl FnOnce(
        &mut dyn FnMut(&str, Vec<model::Term>) -> Result<model::Ty>,
    ) -> Result<[model::Ty; N]>,
) -> Result<Option<[Ty; N]>> {
    let id = (reader.std().lang_item(lang)).ok_or("missing standard trait")?;
    let declared = sigs.traits.get(&id).ok_or("missing standard trait")?;
    if crate::record::derived(1, &sigs.invalid_associated_traits, &id) {
        return Err("invalid standard trait".into());
    }
    let trait_scope = scope.trait_owner.is_some();
    let mut builder = Builder::new(reader, sigs, &*store);
    let encoded = builder.encode(receiver, trait_scope)?;
    let mut context = builder.function_scope(scope, &scope.bounds)?;
    builder.scope_opaques(&mut context)?;
    builder.needs.push(id);
    let mut env = Environment::new(builder.finish()?, &context);
    let goal = model::TraitApplication {
        interface: id,
        receiver: encoded,
        types: List::new(),
        indices: List::new(),
    };
    if env.evidence(&goal).is_err() {
        return Ok(None);
    }
    let found = ask(&mut |member, own| {
        let member = declared
            .associated
            .iter()
            .find(|a| a.name == member)
            .ok_or("unknown associated type")?;
        env.normalize(&model::Ty::Assoc(
            id,
            Arc::new(goal.receiver.clone()),
            List::new(),
            List::new(),
            member.token,
            own.into(),
        ))
    })?;
    let mut projected = [receiver; N];
    for (place, ty) in projected.iter_mut().zip(&found) {
        *place = decode(store, sigs, ty, trait_scope)?;
    }
    Ok(Some(projected))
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
    let parts = standard_projections(reader, sigs, store, scope, carrier, "try", |project| {
        Ok([project("Output", vec![])?, project("Residual", vec![])?])
    })?;
    Ok(parts.map(|[output, residual]| (output, residual)))
}

/// Project the item of the written iterator. A loop never inserts a conversion.
pub(crate) fn iteration_item(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut impl Store,
    scope: &FnSig,
    receiver: Ty,
) -> Result<Option<Ty>> {
    let item = standard_projections(
        reader,
        sigs,
        store,
        scope,
        receiver,
        "iterator",
        |project| Ok([project("Item", vec![])?]),
    )?;
    Ok(item.map(|[item]| item))
}

/// What a scope enters (`ops.using`): the receiver's `Key` and its
/// `Inside` at the key of the block `using`, the statement with this node.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ScopeEntry {
    /// the key's type, `<S as Scope>::Key`
    pub key: Ty,
    /// the node the key is named by: the scope's own, or, of scopes of one
    /// head that share a `Period`, the first one's (`ops.using.period.one`)
    pub at: u32,
    /// what the pattern is bound to, `<S as Scope>::Inside<k>`
    pub inside: Ty,
    /// what is held while inside, `<S as Scope>::Held<k>`, or the
    /// `Held<k>` of the key's `Period`
    pub held: Ty,
    /// entered by `&mut`: the scope trait is `ScopeMut`, not `Scope`
    /// (`ops.using.exclusive`)
    pub exclusive: bool,
    /// entered for a key that exists already: the scope trait is `During`
    /// or `DuringMut` (`ops.using.period`)
    pub during: bool,
    /// what makes the receiver a scope; `None` when its arguments were not
    /// found by matching
    pub evidence: Option<crate::check::CallImpl>,
    /// what makes the key's type a `Period`, of a scope entered during one
    pub period: Option<crate::check::CallImpl>,
}

/// Which of std's four scope traits a place is entered by.
#[derive(Clone, Copy)]
pub(crate) struct ScopeKind {
    /// Entered during a `Period`, for a key that already exists.
    pub during: bool,
    /// Entered by `&mut`.
    pub exclusive: bool,
}

impl ScopeKind {
    /// The language item of the trait.
    pub(crate) fn item(self) -> &'static str {
        match (self.during, self.exclusive) {
            (false, false) => "scope",
            (false, true) => "scope_mut",
            (true, false) => "during",
            (true, true) => "during_mut",
        }
    }
}

impl ScopeEntry {
    /// The same entry, `f` applied to its types; `None` if one does not
    /// map.
    pub(crate) fn map_types(&self, f: &mut impl FnMut(Ty) -> Option<Ty>) -> Option<Self> {
        let mut found = |e: &Option<crate::check::CallImpl>| match e {
            Some(e) => e.map_types(f).map(Some),
            None => Some(None),
        };
        let (evidence, period) = (found(&self.evidence)?, found(&self.period)?);
        Some(Self {
            key: f(self.key)?,
            at: self.at,
            inside: f(self.inside)?,
            held: f(self.held)?,
            exclusive: self.exclusive,
            during: self.during,
            evidence,
            period,
        })
    }
}

/// The entry of `receiver` as a scope (`ops.using`, `gen.scope.tuple`),
/// or `None` when it is not one. `named` says which node names a key of
/// the type it is given. The key of the block `using` is an opaque
/// logical index, the block's own, when the key's type is an opaque logical
/// type; otherwise the projection's index terms, which are outside its
/// identity, stay open.
pub(crate) fn scope_entry(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut impl Store,
    scope: &FnSig,
    receiver: Ty,
    kind: ScopeKind,
    named: impl FnOnce(Ty) -> u32,
) -> Result<Option<ScopeEntry>> {
    let lang = kind.item();
    // Whether the key's type is an opaque logical one.
    let mut opaque = None;
    let key = standard_projections(reader, sigs, store, scope, receiver, lang, |project| {
        let key = project("Key", vec![])?;
        if let model::Ty::Apply(model::Data::Item(id), types, indices) = &key
            && types.is_empty()
            && indices.is_empty()
            && crate::items::opaque_type(reader, *id)
        {
            opaque = Some(*id);
        }
        Ok([key])
    })?;
    let Some([key]) = key else {
        return Ok(None);
    };
    let at = named(key);
    let term = match opaque {
        Some(id) => model::Term::Scope(at, id),
        None => model::Term::Var(model::Param::Key(at)),
    };
    let mut of = |receiver, lang, member: &str| {
        standard_projections(reader, sigs, store, scope, receiver, lang, |project| {
            Ok([project(member, vec![term.clone()])?])
        })
    };
    // During a `Period` it is the period's part that is held.
    let holder = if kind.during {
        (key, "period")
    } else {
        (receiver, lang)
    };
    let (Some([inside]), Some([held])) = (
        of(receiver, lang, "Inside")?,
        of(holder.0, holder.1, "Held")?,
    ) else {
        return Ok(None);
    };
    Ok(Some(ScopeEntry {
        key,
        at,
        inside,
        held,
        exclusive: kind.exclusive,
        during: kind.during,
        evidence: None,
        period: None,
    }))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RequirementFailure {
    TypeArgument(usize),
    Class(usize, Class),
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
        Kind::Associated(tr, ..) => Some(tr) == sigs.model_trait,
        kind => kind.logical(),
    }
}

/// Whether trait `id` requires `wanted` of its receiver, itself or
/// through its supertraits (`Corp: Typed`).
pub(crate) fn requires_trait(sigs: &Sigs, id: ItemId, wanted: ItemId, depth: usize) -> bool {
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
        // the mark is kept with the trait
        let marks = bound.child(K::Question).is_some()
            && matches!(target, Some(Def::Builtin(i)) if proverb_resolve::names::BUILTIN[i as usize].0 == "Send");
        let represented = marks || supported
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
    extend_bounds(&sigs.traits, store, available, limit, |_, _| true)
}

/// Recover the source slot for an inherited, argument-free dictionary.
/// Caller bounds are global. A body-local inferred goal is never copied
/// into the temporary store, even on a replayed body.
pub(crate) fn supplying_bound(
    sigs: &Sigs,
    bounds: &[TraitApplication],
    goal: &TraitApplication,
) -> Option<usize> {
    if let Some(i) = bounds.iter().position(|b| b == goal) {
        return Some(i);
    }
    if !goal.arguments.is_empty() {
        return None;
    }
    bounds.iter().position(|bound| {
        if bound.receiver != goal.receiver {
            return false;
        }
        let mut applications = vec![bound.clone()];
        extend_bounds(
            &sigs.traits,
            &mut crate::ty::Types::new(&sigs.interner),
            &mut applications,
            CLOSURE_LIMIT,
            |store, parent| matches!(store.kind(parent.receiver), Kind::Param(0)),
        )
        .is_ok()
            && applications.contains(goal)
    })
}

/// A macro call disappears before elaboration can project a parent
/// dictionary. Supply slots for those witnesses in the private signature
/// so ordinary call checking can select them in the caller's environment.
/// Keep the written prefix and the same order on both sides of placement.
pub(crate) fn macro_evidence(sigs: &mut Sigs) {
    for &i in &sigs.macro_fns {
        let f = &sigs.fns[i];
        if f.bounds.is_empty() || !sigs.macro_code.contains_key(&(f.file.0, f.node)) {
            continue;
        }
        let mut bounds = f.bounds.clone();
        let model = sigs.model_trait;
        let complete = extend_bounds(
            &sigs.traits,
            &mut sigs.interner,
            &mut bounds,
            CLOSURE_LIMIT,
            |store, parent| {
                Some(parent.interface) != model
                    && matches!(store.kind(parent.receiver), Kind::Param(0))
            },
        );
        // Leave malformed or cyclic headers to ordinary validation. Never
        // expose an incomplete evidence layout.
        if complete.is_ok() && bounds.len() != f.bounds.len() {
            sigs.fns[i].bounds = bounds;
        }
    }
}

fn extend_bounds<S: Store>(
    traits: &crate::record::ItemTable<crate::items::TraitSig>,
    store: &mut S,
    available: &mut Vec<TraitApplication>,
    limit: usize,
    include: impl Fn(&S, &TraitApplication) -> bool,
) -> Result<()> {
    let mut next = 0;
    while next < available.len() {
        if available.len() > limit {
            return Err("requirements without end".into());
        }
        let bound = &available[next];
        next += 1;
        let tr = traits
            .get(&bound.interface)
            .ok_or("unavailable trait header")?;
        let arguments: Vec<_> = std::iter::once(bound.receiver)
            .chain(bound.arguments.iter().copied())
            .collect();
        for parent in &tr.bounds {
            if !include(store, parent) {
                continue;
            }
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
        && bounds
            .iter()
            .any(|b| b.receiver == projection && reader.is_lang(b.interface, "fungible"))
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
    let mut context = builder.function_scope(scope, &scope.bounds)?;
    let application = builder.application(goal, scope.trait_owner.is_some())?;
    builder.scope_opaques(&mut context)?;
    if context.bounds.contains(&application) {
        return Ok(true);
    }
    let goal = application;
    let mut env = Environment::new(builder.finish()?, &context);
    Ok(if select_impl {
        env.evidence(&goal).is_ok()
    } else {
        env.bound_evidence(&goal)
    })
}

pub(crate) enum CallEvidence {
    /// Every implementation the solution uses, and what meets each
    /// requirement, in the order asked.
    Satisfied(Vec<ImplId>, Vec<Picked>),
    Missing(RequirementFailure),
}

/// What meets one requirement of a call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Picked {
    /// a bound of the caller, or one it implies
    Bound,
    /// this implementation, at arguments the caller finds by matching, and
    /// what meets each of its own requirements, if that is known
    Impl(ImplId, Option<Vec<Picked>>),
    /// one the compiler provides (`gen.scope.tuple`,
    /// `perm.fungible.builtin`), and what meets it for each component
    Builtin(Vec<Picked>),
}

impl Picked {
    fn of(evidence: &Evidence<'_>) -> Self {
        let all = |found: &[Evidence<'_>]| found.iter().map(Self::of).collect();
        match evidence {
            Evidence::Bound => Self::Bound,
            Evidence::Components(parts) => Self::Builtin(all(parts)),
            Evidence::Supplied => Self::Builtin(vec![]),
            Evidence::Implementation(selected) => {
                Self::Impl(selected.declaration.source, Some(all(&selected.nested)))
            }
        }
    }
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
                .check_where_bounds(imp.file, reader.node(imp.file, imp.node), false)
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
    Builder::new(reader, sigs, store).function_where_bounds(callee)?;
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
    Ok(Environment::new(b.finish()?, &Scope::default())
        .evidence(&goal)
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
        b.generic_bounds_at(file, generics, true, |i| {
            actual
                .get(i)
                .is_some_and(|&ty| known_logical(sigs, store, ty))
        })?;
        let trait_scope = scope.trait_owner.is_some();
        let mut context = if direct {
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
        b.scope_opaques(&mut context)?;
        let catalog = match b.finish() {
            Ok(catalog) => catalog,
            // The declaration in error may be one that holds this very
            // application (`struct Tree { inside: Dir<Tree> }`). An argument
            // lacks its class whatever else is wrong.
            Err(error) => {
                let mut env = Environment::new(b.finish_unchecked()?, &context);
                for (i, t, p) in &args {
                    if let Some(class) = env.missing_class(asked(p), t)?
                        && !env.too_large()
                    {
                        return Ok(CallEvidence::Missing(RequirementFailure::Class(*i, class)));
                    }
                }
                return Err(error);
            }
        };
        let mut env = Environment::new(catalog, &context);
        for (i, t, p) in &args {
            if env.well_formed(t).is_err() {
                return Ok(CallEvidence::Missing(RequirementFailure::TypeArgument(*i)));
            }
            if let Some(class) = env.missing_class(asked(p), t)? {
                return Ok(CallEvidence::Missing(RequirementFailure::Class(*i, class)));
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
            match env.evidence(goal) {
                Err(_) if env.endless() => {
                    return Ok(CallEvidence::Missing(RequirementFailure::Endless(i)));
                }
                Err(_) => return Ok(CallEvidence::Missing(RequirementFailure::Bound(i))),
                Ok(evidence) => picked.push(Picked::of(&evidence)),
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

/// The classes that a declaration's parameter asks of its argument.
fn asked(p: &Generic) -> Asked {
    Asked {
        copy: p.copy,
        discard: !p.maybe_linear,
        send: !p.maybe_local,
        literal: p.literal,
    }
}

/// Whether an argument of a type among `types`, which the function `f`
/// writes, has a class only by a condition that the core doesn't record: one
/// on a type that is no parameter (`where L<T>: Discard`), or one of a
/// trait's member without a default on `Self` or the trait's parameters.
pub(crate) fn needs_unrecorded_class(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &impl Store,
    f: &FnSig,
    types: impl IntoIterator<Item = Ty>,
) -> bool {
    let node = reader.node(f.file, f.node);
    let mut generics = f.generics.clone();
    let mut unrecorded = Builder::new(reader, sigs, store)
        .function_where_bounds(f)
        .is_err();
    if f.owner.is_none()
        && node.child(K::Block).is_none()
        && let Some(of) = f.trait_owner.and_then(|id| sigs.traits.get(&id))
    {
        // the trait's own marks
        let own = std::iter::once(crate::items::self_generic(of.local));
        for (g, own) in generics
            .iter_mut()
            .zip(own.chain(of.generics.iter().cloned()))
        {
            unrecorded |= asked(g) != asked(&own);
            (g.copy, g.maybe_linear, g.maybe_local) = (own.copy, own.maybe_linear, own.maybe_local);
        }
    }
    if !unrecorded {
        return false;
    }
    let lacks = |ty, asked| {
        let found = associated_value_classes(
            reader,
            sigs,
            store,
            (f.file, &generics, &f.bounds),
            ty,
            asked,
        );
        matches!(found, Ok(Some(_)))
    };
    let (mut todo, mut seen) = (types.into_iter().collect::<Vec<_>>(), Vec::new());
    while let Some(ty) = todo.pop() {
        if seen.contains(&ty) {
            continue;
        }
        seen.push(ty);
        let list = match store.kind(ty) {
            Kind::Adt(_, l) | Kind::Tuple(l) | Kind::Std(_, l) | Kind::Associated(_, _, l, _) => l,
            Kind::Array(t, _) | Kind::Slice(t) | Kind::Lent(t, _) | Kind::Entry(t, _) => {
                todo.push(t);
                continue;
            }
            Kind::FnPtr(l, result, _) => {
                todo.push(result);
                l
            }
            _ => continue,
        };
        let arguments = (0..store.len(list)).map(|i| store.at(list, i));
        todo.extend(arguments.clone());
        if let Kind::Adt(id, _) = store.kind(ty)
            && let Some(data) = sigs.adts.get(&id)
            && (data.generics.iter().zip(arguments))
                .any(|(g, t)| g.kind == GenericKind::Type && lacks(t, asked(g)))
        {
            return true;
        }
    }
    false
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
    asked: Asked,
) -> Result<Option<Class>> {
    let mut b = Builder::new(reader, sigs, store);
    b.generic_bounds(file, generics)?;
    let context = Scope {
        parameters: parameters(generics, false)?,
        bounds: b.bounds(assumed, false)?,
    };
    let t = b.encode(ty, false)?;
    let checked = b
        .finish()
        .and_then(|catalog| Environment::new(catalog, &context).missing_class(asked, &t));
    // The value may lead back to this implementation (`struct Node { next:
    // Option<Box<<Tree as Syntax>::Child, A>> }` as its `Child`), which is
    // valid only if the value has its classes.
    checked.or_else(|_| {
        let mut env = Environment::new(b.finish_unchecked()?, &context);
        let missing = env.missing_class(asked, &t)?;
        // that it leads back at ever larger types is an error of its own
        // (`gen.recursion`), and says nothing of its classes
        if env.too_large() {
            return Err("the value leads to ever larger types".into());
        }
        Ok(missing)
    })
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
    let mut env = Environment::new(b.finish()?, &context);
    if env.well_formed(&t).is_err() {
        return Ok(Some(RequirementFailure::TypeArgument(index)));
    }
    if let Some(class) = env.missing_class(asked(p), &t)? {
        return Ok(Some(RequirementFailure::Class(index, class)));
    }
    for (i, goal) in goals.iter().enumerate() {
        if env.evidence(goal).is_err() {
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
        if !implementations.contains(&selected.source) {
            implementations.push(selected.source);
        }
    }
    implementations
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ty::{IntTy, Types};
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
        let mut sigs = crate::items::collect(&resolved, 1, proverb_target::Target::host());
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
                    // a later query reads what the first did, though the
                    // solver's declarations are ready by then
                    assert_eq!(first, crate::record::scoped(ask));
                }
                first.0
            })
            .collect()
    }

    #[test]
    fn shared_trait_replays_reads_and_selects_each_receiver_independently() {
        let mut source = String::from("trait Family { type Out; } ");
        for i in 0..8 {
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
    fn indirect_trait_validation_preserves_mixed_receiver_heads() {
        let mut source = String::from("trait Family { type Out; } ");
        for i in 0..8 {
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
                ).into(),
            )],
        }]);
        let sigs = crate::items::collect(&resolved, 1, proverb_target::Target::host());
        assert!(
            sigs.diags.iter().any(|(_, d)| d.code.0 == 201),
            "{:?}",
            sigs.diags
        );
    }
    #[test]
    fn a_type_that_implements_drop_is_discard_whatever_its_fields_are() {
        // `type Out` asks for `Discard`, so `Out = Auto` is one more use
        let source = "#[derive(!Discard)] struct Share {} struct Auto<T: ?Discard> { share: Share, t: T } impl<T: ?Discard> Drop for Auto<T> { type Needs = (); type NeedsMut = (); type Gives = (); fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {} } trait Family { type Out; } impl Family for bool { type Out=Auto<Share>; } impl Family for Auto<Share> { type Out=u32; }";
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
