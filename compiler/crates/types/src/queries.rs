//! Private generic queries over source identity. This is not elaboration or a
//! checked executable core program. The query engine is shared with core, while
//! the Lean frontend independently adapts its CST metadata to the Lean engine.
use crate::items::{
    AdtKind, FnId, FnSig, Generic, GenericKind, ImplId, Reader, Sigs, TraitApplication,
    last_segment, std_name,
};
use crate::ty::{FastHasher, IntTy, Kind, Std, Store, Ty};

type FastSet<T> = std::collections::HashSet<T, std::hash::BuildHasherDefault<FastHasher>>;
use proverb_core::{
    generics::{
        declarations,
        environment::{Environment, Evidence, Scope},
        matching,
        substitute::Substitution,
    },
    syntax as core,
};
use proverb_resolve::{Def, FileId, ItemId, ItemKind};
use proverb_syntax::Kind as K;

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
fn trait_name(id: ItemId) -> String {
    format!("source trait {}", id.0)
}
fn data_name(id: ItemId) -> String {
    format!("source data {}", id.0)
}
/// The trait solver's name for the logical arrow `A -> B`.
const ARROW: &str = "source arrow";
/// The trait solver's name for `Alive(k)`, a permission with one index.
const ALIVE: &str = "source permission Alive";
/// A lending scope's key `k`, of the opaque logical type `id`, as an index.
fn scope_term(scope: u32, id: ItemId) -> core::Term {
    core::Term::Const(format!("source scope {scope} {}", id.0))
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
    format!("source primitive {name}")
}
fn root_name(name: &str) -> String {
    format!("source root {name}")
}
fn parameter(trait_scope: bool, n: u32) -> String {
    if trait_scope && n == 0 {
        "Self".into()
    } else {
        format!("p{}", if trait_scope { n - 1 } else { n })
    }
}
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Dependency {
    Trait(ItemId),
    Data(ItemId),
    Tuple(usize),
    Atom(String),
    /// a root permission: neither `Copy` nor `Discard` (`perm.root`)
    Root(&'static str),
    Arrow,
    Alive,
    /// an opaque type: binder `k` of a function's result (`gen.some.opaque`)
    Opaque(FnId, u32),
}
impl Dependency {
    /// A total order, for a canonical list of a program's declarations.
    fn rank(&self) -> (u8, u64, &str) {
        match self {
            Dependency::Trait(id) => (0, id.0.into(), ""),
            Dependency::Data(id) => (1, id.0.into(), ""),
            Dependency::Tuple(n) => (2, *n as u64, ""),
            Dependency::Atom(n) => (3, 0, n),
            Dependency::Root(n) => (4, 0, n),
            Dependency::Arrow => (5, 0, ""),
            Dependency::Alive => (6, 0, ""),
            Dependency::Opaque(f, k) => (7, (u64::from(f.0) << 32) | u64::from(*k), ""),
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
#[derive(Default)]
pub(crate) struct CheckedPrograms(std::sync::Mutex<std::collections::HashSet<Vec<Dependency>>>);

impl Clone for CheckedPrograms {
    fn clone(&self) -> Self {
        let seen = self.0.lock().unwrap_or_else(|p| p.into_inner()).clone();
        CheckedPrograms(std::sync::Mutex::new(seen))
    }
}

struct Builder<'a, 'r, S> {
    reader: &'a Reader<'r>,
    sigs: &'a Sigs,
    store: &'a S,
    program: core::Program,
    impl_sources: Vec<ImplId>,
    pending: Vec<Dependency>,
    seen: Vec<Dependency>,
    /// the same dependencies as `seen`, for a quick membership test
    seen_set: FastSet<Dependency>,
    /// The opaque types met, each at its arguments, whose bounds the
    /// query's scope assumes (`gen.some.opaque`); and whether one met now
    /// is one of them.
    opaques: Vec<core::Ty>,
    recording: bool,
}

fn opaque_name(f: FnId, k: u32) -> String {
    format!("source opaque {} {k}", f.0)
}
fn structure(
    name: String,
    fields: Vec<(String, core::Ty)>,
    copy: bool,
    linear: bool,
) -> core::StructDecl {
    core::StructDecl {
        representation: core::StructRepresentation::Ordinary,
        model_origin: None,
        name,
        linkage: core::Linkage::Internal,
        fields,
        copy,
        plain: !linear,
        linear,
        invariants: vec![],
    }
}
fn parameters(ps: &[Generic], trait_scope: bool) -> Result<Vec<core::TypeParameter>> {
    let mut parameters = Vec::new();
    for (index, p) in ps.iter().enumerate() {
        if p.opaque_index.is_some() {
            continue;
        }
        if p.kind != GenericKind::Type {
            return Err("unrepresented logical or constant query parameter".into());
        }
        parameters.push(core::TypeParameter {
            name: parameter(trait_scope, index as u32),
            copy: p.copy,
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
            program: core::Program {
                logical_definitions: Vec::new(),
                generics: core::GenericDeclarations::default(),
                target: None,
                type_exports: vec![],
                structs: vec![],
                enums: vec![],
                perms: vec![],
                fns: vec![],
                scopes: vec![],
                statics: vec![],
            },
            impl_sources: vec![],
            pending: vec![],
            seen: vec![],
            seen_set: FastSet::default(),
            opaques: vec![],
            recording: true,
        }
    }
    /// What the query's scope assumes of each opaque type met so far, and
    /// of those its bounds meet: its binder's bound at its arguments
    /// (`gen.some.opaque`). An opaque type is a type of its own, which only
    /// these assumptions say anything of.
    fn scope_opaques(&mut self, scope: &mut Scope) -> Result<()> {
        let mut next = 0;
        while next < self.opaques.len() {
            let opaque = self.opaques[next].clone();
            next += 1;
            let core::Ty::Apply(name, types, indices) = &opaque else {
                continue;
            };
            let Some((f, k)) = name
                .strip_prefix("source opaque ")
                .and_then(|s| s.split_once(' '))
                .and_then(|(f, k)| Some((FnId(f.parse().ok()?), k.parse::<u32>().ok()?)))
            else {
                continue;
            };
            let sig = &self.sigs.fns[f.0 as usize];
            let binder = sig
                .opaques
                .get(k as usize)
                .ok_or("unknown source opaque type")?;
            let mut by = Substitution::default();
            let (mut types, mut indices) = (types.iter(), indices.iter());
            for (i, g) in sig.generics.iter().enumerate() {
                if g.opaque_index.is_some() {
                    by.indices.insert(
                        parameter(false, i as u32),
                        indices.next().ok_or("wrong source arity")?.clone(),
                    );
                } else {
                    by.types.insert(
                        parameter(false, i as u32),
                        types.next().ok_or("wrong source arity")?.clone(),
                    );
                }
            }
            // the bound is written at the function's own parameters; the
            // opaque types it meets there are not the query's
            let bounds = binder.bounds.clone();
            let equalities = binder.equalities.clone();
            self.recording = false;
            let own = self.bounds(&bounds, false);
            let own_equalities: Result<Vec<_>> = equalities
                .iter()
                .map(|e| {
                    Ok((
                        self.encode(e.projection, false)?,
                        self.encode(e.value, false)?,
                    ))
                })
                .collect();
            self.recording = true;
            for b in own? {
                let b = by.application(&b);
                self.note_opaques_in(&b.receiver);
                for t in &b.types {
                    self.note_opaques_in(t);
                }
                if !scope.bounds.contains(&b) {
                    scope.bounds.push(b);
                }
            }
            for (projection, value) in own_equalities? {
                let e = (by.ty(&projection), by.ty(&value));
                self.note_opaques_in(&e.1);
                if !scope.equalities.contains(&e) {
                    scope.equalities.push(e);
                }
            }
        }
        Ok(())
    }
    /// Record each opaque type in `t`, for `scope_opaques`.
    fn note_opaques_in(&mut self, t: &core::Ty) {
        match t {
            core::Ty::Apply(n, ts, _) => {
                if n.starts_with("source opaque ") && !self.opaques.contains(t) {
                    self.opaques.push(t.clone());
                }
                for t in ts {
                    self.note_opaques_in(t);
                }
            }
            core::Ty::Assoc(_, r, ts, ..) => {
                self.note_opaques_in(r);
                for t in ts {
                    self.note_opaques_in(t);
                }
            }
            core::Ty::Ptr(t) | core::Ty::Array(t, _) | core::Ty::Slice(t) => {
                self.note_opaques_in(t)
            }
            core::Ty::FnPtr(ps, r) => {
                for (_, p) in ps {
                    self.note_opaques_in(p);
                }
                self.note_opaques_in(r);
            }
            core::Ty::ExternFn(ps, r) => {
                for p in ps {
                    self.note_opaques_in(p);
                }
                self.note_opaques_in(r);
            }
            _ => {}
        }
    }
    fn function_scope(&mut self, scope: &FnSig, bounds: &[TraitApplication]) -> Result<Scope> {
        if self
            .reader
            .node(scope.file, scope.node)
            .child(K::WhereClause)
            .is_some()
        {
            return Err("unrepresented function requirements".into());
        }
        let trait_scope = scope.trait_owner.is_some();
        self.generic_bounds(scope.file, &scope.generics)?;
        let mut bounds = self.bounds(bounds, trait_scope)?;
        bounds.extend(self.model_images(&bounds));
        bounds.extend(self.model_bounds(&scope.generics, trait_scope)?);
        Ok(Scope {
            parameters: parameters(&scope.generics, trait_scope)?,
            bounds,
            ..Scope::default()
        })
    }
    /// Every type has a model (`logic.model`): a type parameter in scope
    /// implements `Model`, so its projection `<T as Model>::M` is a type.
    fn model_bounds(
        &mut self,
        generics: &[Generic],
        trait_scope: bool,
    ) -> Result<Vec<core::TraitApplication>> {
        let Some(model) = self.sigs.model_trait else {
            return Ok(vec![]);
        };
        let mut out = vec![];
        for (index, p) in generics.iter().enumerate() {
            if p.opaque_index.is_some() || p.kind != GenericKind::Type {
                continue;
            }
            self.require(Dependency::Trait(model));
            out.push(core::TraitApplication {
                name: trait_name(model),
                receiver: core::Ty::Param(parameter(trait_scope, index as u32)),
                types: vec![],
                indices: vec![],
            });
        }
        Ok(out)
    }
    /// A bound on a type parameter is met by its model too: a trait's
    /// logic members are read over each type's model (`logic.model`), so
    /// a logic function called at `<T as Model>::M` uses `T`'s bound.
    fn model_images(&self, bounds: &[core::TraitApplication]) -> Vec<core::TraitApplication> {
        let Some(model) = self.sigs.model_trait else {
            return vec![];
        };
        let model_name = trait_name(model);
        bounds
            .iter()
            .filter(|b| b.name != model_name && matches!(b.receiver, core::Ty::Param(_)))
            .map(|b| core::TraitApplication {
                receiver: core::Ty::Assoc(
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
    fn encode(&mut self, t: Ty, trait_scope: bool) -> Result<core::Ty> {
        Ok(match self.store.read_kind(t) {
            Kind::Int(i) => {
                self.require(Dependency::Atom(i.name().into()));
                core::Ty::Named(atom_name(i.name()))
            }
            Kind::Float(w) => {
                let n = format!("f{w}");
                self.require(Dependency::Atom(n.clone()));
                core::Ty::Named(atom_name(&n))
            }
            Kind::Char | Kind::Never => {
                let n = if self.store.read_kind(t) == Kind::Char {
                    "char"
                } else {
                    "!"
                };
                self.require(Dependency::Atom(n.into()));
                core::Ty::Named(atom_name(n))
            }
            Kind::Bool => core::Ty::Bool,
            Kind::Nat | Kind::LogicInt | Kind::Prop | Kind::Proof => {
                let n = logical_atom(self.store.read_kind(t));
                self.require(Dependency::Atom(n.into()));
                core::Ty::Named(atom_name(n))
            }
            Kind::Arrow(a, b) => {
                self.require(Dependency::Arrow);
                core::Ty::Apply(
                    ARROW.into(),
                    vec![self.encode(a, trait_scope)?, self.encode(b, trait_scope)?],
                    vec![],
                )
            }
            Kind::Param(i) => core::Ty::Param(parameter(trait_scope, i)),
            Kind::Tuple(l) => {
                let n = self.store.read_len(l);
                if n == 0 {
                    core::Ty::Unit
                } else {
                    self.require(Dependency::Tuple(n));
                    core::Ty::Apply(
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
                    if let Some(opaque) = binder.opaque_index {
                        indices.push(match self.store.read_kind(argument) {
                            Kind::Param(index) => core::Term::Var(parameter(trait_scope, index)),
                            Kind::ScopedIndex(scope, actual) if opaque == actual => {
                                scope_term(scope, actual)
                            }
                            _ => return Err("unrepresented source logical index".into()),
                        });
                    } else {
                        types.push(self.encode(argument, trait_scope)?);
                    }
                }
                core::Ty::Apply(data_name(id), types, indices)
            }
            Kind::Associated(id, member, l) => {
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
                if indexed || a.logical || self.store.read_len(l) == 0 {
                    return Err("unrepresented associated identity".into());
                }
                let name = a.name.clone();
                self.require(Dependency::Trait(id));
                core::Ty::Assoc(
                    trait_name(id),
                    Box::new(self.encode(self.store.read_at(l, 0), trait_scope)?),
                    (1..self.store.read_len(l))
                        .map(|i| self.encode(self.store.read_at(l, i), trait_scope))
                        .collect::<Result<_>>()?,
                    vec![],
                    name,
                    vec![],
                )
            }
            // a type of its own, of the function's parameters; the query's
            // scope assumes its bound (`scope_opaques`)
            Kind::Opaque(f, k, l) => {
                let sig = self
                    .sigs
                    .fns
                    .get(f.0 as usize)
                    .ok_or("unknown source function")?;
                if sig.generics.len() != self.store.read_len(l) {
                    return Err("source query has the wrong number of opaque arguments".into());
                }
                self.require(Dependency::Opaque(f, k));
                let mut types = Vec::new();
                let mut indices = Vec::new();
                for (i, binder) in sig.generics.iter().enumerate() {
                    let argument = self.store.read_at(l, i);
                    if binder.opaque_index.is_some() {
                        indices.push(self.index_term(argument, trait_scope)?);
                    } else if binder.kind == GenericKind::Type {
                        types.push(self.encode(argument, trait_scope)?);
                    } else {
                        return Err("unrepresented opaque type argument".into());
                    }
                }
                let t = core::Ty::Apply(opaque_name(f, k), types, indices);
                if self.recording && !self.opaques.contains(&t) {
                    self.opaques.push(t.clone());
                }
                t
            }
            Kind::Std(s @ (Std::Abort | Std::Heap | Std::Globals), _) => {
                self.require(Dependency::Root(s.name()));
                core::Ty::Named(root_name(s.name()))
            }
            // a permission with one index (`perm Alive(k: Lifetime)`)
            Kind::Std(Std::Alive, l) if self.store.read_len(l) == 1 => {
                let key = match self.store.read_kind(self.store.read_at(l, 0)) {
                    Kind::Param(index) => core::Term::Var(parameter(trait_scope, index)),
                    Kind::ScopedIndex(scope, id) => scope_term(scope, id),
                    _ => return Err("unrepresented source logical index".into()),
                };
                self.require(Dependency::Alive);
                core::Ty::Apply(ALIVE.into(), vec![], vec![key])
            }
            Kind::Std(Std::Ptr, l) if self.store.read_len(l) == 1 => core::Ty::Ptr(Box::new(
                self.encode(self.store.read_at(l, 0), trait_scope)?,
            )),
            Kind::Array(t, Some(n)) => core::Ty::Array(Box::new(self.encode(t, trait_scope)?), n),
            Kind::Slice(t) => core::Ty::Slice(Box::new(self.encode(t, trait_scope)?)),
            Kind::FnPtr(l, r, ext) => {
                let n = self.store.read_len(l);
                let mut params = Vec::with_capacity(n);
                for i in 0..n {
                    let p = self.store.read_at(l, i);
                    params.push(match self.store.read_kind(p) {
                        Kind::Lent(p, m) if !ext => (
                            if m { core::Mode::Mut } else { core::Mode::Shr },
                            self.encode(p, trait_scope)?,
                        ),
                        Kind::Lent(..) => {
                            return Err("source query contains a lent extern parameter".into());
                        }
                        _ => (core::Mode::Val, self.encode(p, trait_scope)?),
                    });
                }
                let ret = Box::new(self.encode(r, trait_scope)?);
                if ext {
                    core::Ty::ExternFn(params.into_iter().map(|(_, p)| p).collect(), ret)
                } else {
                    core::Ty::FnPtr(params, ret)
                }
            }
            _ => return Err("source query contains an unresolved or unrepresented type".into()),
        })
    }
    fn application(
        &mut self,
        a: &TraitApplication,
        trait_scope: bool,
    ) -> Result<core::TraitApplication> {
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
                    indices.push(self.index_term(t, trait_scope)?);
                } else {
                    types.push(self.encode(t, trait_scope)?);
                }
            }
        } else {
            for &t in &a.arguments {
                types.push(self.encode(t, trait_scope)?);
            }
        }
        Ok(core::TraitApplication {
            name: trait_name(a.interface),
            receiver: self.encode(a.receiver, trait_scope)?,
            types,
            indices,
        })
    }
    /// An opaque logical index (`k: Lifetime`): a parameter or a scope's key.
    fn index_term(&self, t: Ty, trait_scope: bool) -> Result<core::Term> {
        match self.store.read_kind(t) {
            Kind::Param(index) => Ok(core::Term::Var(parameter(trait_scope, index))),
            Kind::ScopedIndex(scope, actual) => Ok(scope_term(scope, actual)),
            _ => Err("unrepresented source logical index".into()),
        }
    }
    fn bounds(
        &mut self,
        bs: &[TraitApplication],
        trait_scope: bool,
    ) -> Result<Vec<core::TraitApplication>> {
        bs.iter()
            .map(|b| self.application(b, trait_scope))
            .collect()
    }
    fn written_bound(&self, file: FileId, node: u32) -> Result<()> {
        let bound = self.reader.node(file, node);
        let path = bound
            .child(K::PathType)
            .ok_or("unrepresented source bound")?;
        let last = last_segment(path).ok_or("unnamed source bound")?;
        let def = self.reader.def(file, last.index());
        let class = matches!(std_name(def), Some(("Copy" | "Discard", _, _)));
        if class {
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
        for p in ps {
            if p.opaque_index.is_some() {
                continue;
            }
            for &n in &p.bound_nodes {
                self.written_bound(file, n)?;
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
        let node = self.reader.node(t.file, t.node);
        if node.child(K::WhereClause).is_some() {
            return Err("unrepresented trait prerequisites".into());
        }
        // it reads the trait's declaration and the names in it
        crate::record::record(crate::record::Dep::At(t.file, t.node));
        if unsupported_supertrait(self.reader.unrecorded(), t, false).is_some() {
            return Err("unrepresented trait Self requirement".into());
        }
        self.generic_bounds(t.file, &t.generics)?;
        // an opaque logical parameter (`trait Tagged<by: AllocId>`) is an
        // index of the trait, outside selection; no other is represented
        if t.generics
            .iter()
            .any(|p| p.kind != GenericKind::Type && p.opaque_index.is_none())
        {
            return Err("unrepresented indexed trait declaration".into());
        }
        let ps = parameters(&t.generics, false)?;
        let trait_indices = t
            .generics
            .iter()
            .enumerate()
            .filter(|(_, p)| p.opaque_index.is_some())
            .map(|(i, _)| parameter(false, i as u32))
            .collect();
        // every type has a model (`types.logical.model.structural`), so
        // `Model` as a supertrait, as of `PartialEq`, asks nothing of an
        // implementation; a type parameter's projection is in its scope
        // (`model_bounds`)
        let supers: Vec<TraitApplication> = t
            .bounds
            .iter()
            .filter(|b| Some(b.interface) != self.sigs.model_trait)
            .cloned()
            .collect();
        let bounds = self.bounds(&supers, true)?;
        let mut associated = vec![];
        for a in t.associated.iter().filter(|a| !a.logical) {
            let n = self.reader.node(t.file, a.node);
            // logical parameters index it outside its identity
            let indexed =
                a.indexed && !crate::items::logical_parameters_only(self.reader, t.file, n);
            if indexed || a.value.is_some() {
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
                self.written_bound(t.file, b.index())?;
            }
            associated.push(core::AssociatedDecl {
                name: a.name.clone(),
                indices: vec![],
                copy: a.copy,
                discard: a.discard,
                bounds: self.bounds(&a.bounds, true)?,
            });
        }
        self.program.generics.traits.push(core::TraitDecl {
            charter: false,
            charter_asset: None,
            logical_interface: None,
            logical_models: vec![],
            logical_self_snapshot: false,
            name: trait_name(id),
            parameters: ps,
            indices: trait_indices,
            bounds,
            associated,
            members: vec![],
        });
        // Every candidate is represented, including unused implementations.
        for selected in self.sigs.impls_of_trait.get(&id).into_iter().flatten() {
            let i = selected.0 as usize;
            let imp = &self.sigs.impls[i];
            let node = self.reader.node(imp.file, imp.node);
            if node.child(K::WhereClause).is_some()
                || node
                    .children()
                    .any(|n| n.kind() == K::PathType && n.child(K::ValueArgs).is_some())
            {
                return Err("unrepresented implementation requirements".into());
            }
            self.generic_bounds(imp.file, &imp.generics)?;
            // an opaque logical parameter, as `k: Lifetime`, is an index of
            // the implementation, as of a struct; no other logical or
            // constant parameter is represented
            if imp
                .generics
                .iter()
                .any(|p| p.kind != GenericKind::Type && p.opaque_index.is_none())
            {
                return Err("unrepresented indexed trait declaration".into());
            }
            let ps = parameters(&imp.generics, false)?;
            let indices = imp
                .generics
                .iter()
                .enumerate()
                .filter(|(_, p)| p.opaque_index.is_some())
                .map(|(i, _)| parameter(false, i as u32))
                .collect();
            let app = imp
                .application()
                .ok_or("unrepresented implementation head")?;
            let mut app = self.application(&app, false)?;
            // its head's logical arguments, kept apart from its types
            if app.indices.is_empty() {
                app.indices = imp
                    .interface_indices
                    .iter()
                    .map(|&t| self.index_term(t, false))
                    .collect::<Result<_>>()?;
            }
            let bounds = self.bounds(&imp.bounds, false)?;
            let mut associated = vec![];
            for a in &imp.associated {
                if t.associated
                    .iter()
                    .any(|member| member.logical && member.name == a.name)
                {
                    continue;
                }
                let node = self.reader.node(imp.file, a.node);
                let indexed = a.indexed
                    && !crate::items::logical_parameters_only(self.reader, imp.file, node);
                if indexed
                    || node.child(K::WhereClause).is_some()
                    || node.child(K::Bounds).is_some()
                {
                    return Err("unrepresented associated definition".into());
                }
                associated.push(core::AssociatedDefinition {
                    name: a.name.clone(),
                    indices: vec![],
                    value: self.encode(a.value.ok_or("missing associated definition")?, false)?,
                });
            }
            self.impl_sources.push(*selected);
            self.program.generics.impls.push(core::ImplDecl {
                logical_witness: None,
                name: format!("source implementation {i}"),
                parameters: ps,
                indices,
                application: app,
                bounds,
                equalities: vec![],
                associated,
                members: vec![],
            });
        }
        Ok(())
    }
    fn data_decl(&mut self, id: ItemId) -> Result<()> {
        let a = self
            .sigs
            .adts
            .get(&id)
            .ok_or("unavailable data declaration")?;
        // it reads the declaration of `id`
        crate::record::record(crate::record::Dep::Item(id));
        if self
            .sigs
            .erased_permission_head(self.reader.unrecorded(), id)
        {
            self.generic_bounds(a.file, &a.generics)?;
            let bounds = self.bounds(&a.bounds, false)?;
            self.program
                .generics
                .permissions
                .push(core::GenericPermissionDecl {
                    name: data_name(id),
                    parameters: parameters(&a.generics, false)?,
                    indices: vec![],
                    discard: false,
                    bounds,
                    layout: None,
                });
            return Ok(());
        }
        if a.kind == AdtKind::Union || a.logical || a.fields.iter().any(|f| f.logical) {
            return Err("unrepresented data class dependencies".into());
        }
        let drop = self.reader.std().prelude_in("Drop", true);
        if self.sigs.impls_of.get(&id).into_iter().flatten().any(|i| {
            let imp = &self.sigs.impls[i.0 as usize];
            imp.interface.as_ref().is_some_and(|(def, _)| {
                matches!(std_name(Some(*def)), Some(("Drop", _, _))) || drop == Some(*def)
            })
        }) {
            return Err("unrepresented Drop implementation".into());
        }
        let node = self.reader.node(a.file, self.reader.item(id).node);
        if node.child(K::WhereClause).is_some() || node.child(K::Params).is_some() {
            return Err("unrepresented data requirements".into());
        }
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
            self.written_bound(class_file, b.index())?;
            let class = b
                .child(K::PathType)
                .and_then(last_segment)
                .and_then(|n| std_name(self.reader.def(class_file, n.index())));
            if !matches!(class, Some(("Copy" | "Discard", _, _))) {
                return Err("unrepresented data class requirement".into());
            }
        }
        self.generic_bounds(a.file, &a.generics)?;
        let parameters = parameters(&a.generics, false)?;
        let bounds = self.bounds(&a.bounds, false)?;
        let mut fields = vec![];
        for f in &a.fields {
            fields.push((f.name.clone(), self.encode(f.ty, false)?));
        }
        for v in &a.variants {
            for (i, t) in v.payload.iter().enumerate() {
                fields.push((format!("{}:{i}", v.name), self.encode(*t, false)?));
            }
        }
        self.program.generics.structs.push(core::GenericStructDecl {
            parameters,
            indices: a
                .generics
                .iter()
                .enumerate()
                .filter(|(_, p)| p.opaque_index.is_some())
                .map(|(i, _)| parameter(false, i as u32))
                .collect(),
            bounds,
            definition: structure(data_name(id), fields, a.copy, a.not_discard),
        });
        Ok(())
    }
    fn assemble(&mut self) -> Result<()> {
        while let Some(d) = self.pending.pop() {
            if !self.seen_set.insert(d.clone()) {
                continue;
            }
            self.seen.push(d.clone());
            self.declaration(d)?;
        }
        Ok(())
    }
    fn declaration(&mut self, d: Dependency) -> Result<()> {
        match d {
            Dependency::Trait(id) => self.trait_decl(id)?,
            Dependency::Data(id) => self.data_decl(id)?,
            Dependency::Atom(n) => {
                self.program
                    .structs
                    .push(structure(atom_name(&n), vec![], true, false))
            }
            Dependency::Root(n) => {
                self.program
                    .structs
                    .push(structure(root_name(n), vec![], false, true))
            }
            Dependency::Alive => {
                self.program
                    .generics
                    .permissions
                    .push(core::GenericPermissionDecl {
                        name: ALIVE.into(),
                        parameters: vec![],
                        indices: vec!["k".into()],
                        discard: false,
                        bounds: vec![],
                        layout: None,
                    })
            }
            // its classes are its bound's (`gen.some.type`)
            Dependency::Opaque(f, k) => {
                let sig = &self.sigs.fns[f.0 as usize];
                let binder = sig
                    .opaques
                    .get(k as usize)
                    .ok_or("unknown source opaque type")?;
                let (copy, linear) = (binder.copy, binder.maybe_linear);
                self.program.generics.structs.push(core::GenericStructDecl {
                    parameters: parameters(&sig.generics, false)?,
                    indices: sig
                        .generics
                        .iter()
                        .enumerate()
                        .filter(|(_, p)| p.opaque_index.is_some())
                        .map(|(i, _)| parameter(false, i as u32))
                        .collect(),
                    bounds: vec![],
                    definition: structure(opaque_name(f, k), vec![], copy, linear),
                })
            }
            Dependency::Arrow => self.program.generics.structs.push(core::GenericStructDecl {
                parameters: (0..2)
                    .map(|i| core::TypeParameter {
                        name: parameter(false, i),
                        copy: false,
                        discard: false,
                    })
                    .collect(),
                indices: vec![],
                bounds: vec![],
                definition: structure(ARROW.into(), vec![], true, false),
            }),
            Dependency::Tuple(n) => self.program.generics.structs.push(core::GenericStructDecl {
                parameters: (0..n)
                    .map(|i| core::TypeParameter {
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
                        .map(|i| (i.to_string(), core::Ty::Param(parameter(false, i as u32))))
                        .collect(),
                    true,
                    false,
                ),
            }),
        }
        Ok(())
    }
    fn finish(&mut self) -> Result<()> {
        self.assemble()?;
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
        matching::check_coherence(&self.program.generics.impls)?;
        declarations::check(&self.program)?;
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
    term: &core::Term,
    trait_scope: bool,
) -> Result<Ty> {
    match term {
        core::Term::Var(n) => decode(store, sigs, &core::Ty::Param(n.clone()), trait_scope),
        core::Term::Const(c) => {
            let (scope, id) = c
                .strip_prefix("source scope ")
                .and_then(|s| s.split_once(' '))
                .and_then(|(scope, id)| Some((scope.parse().ok()?, id.parse().ok()?)))
                .ok_or("unknown source logical index")?;
            Ok(store.mk(Kind::ScopedIndex(scope, ItemId(id))))
        }
        _ => Err("unrepresented source logical index".into()),
    }
}

fn decode(store: &mut impl Store, sigs: &Sigs, t: &core::Ty, trait_scope: bool) -> Result<Ty> {
    let kind = match t {
        core::Ty::Named(n) => {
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
                    _ => return Err("unknown source atom".into()),
                }
            }
        }
        core::Ty::Bool => Kind::Bool,
        core::Ty::Unit => Kind::Tuple(store.mk_list(&[])),
        core::Ty::Param(n) => {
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
        core::Ty::Array(t, n) => Kind::Array(decode(store, sigs, t, trait_scope)?, Some(*n)),
        core::Ty::Slice(t) => Kind::Slice(decode(store, sigs, t, trait_scope)?),
        core::Ty::FnPtr(ps, r) => {
            let mut params = Vec::with_capacity(ps.len());
            for (m, p) in ps {
                let p = decode(store, sigs, p, trait_scope)?;
                params.push(match m {
                    core::Mode::Val => p,
                    core::Mode::Shr => store.mk(Kind::Lent(p, false)),
                    core::Mode::Mut => store.mk(Kind::Lent(p, true)),
                });
            }
            let l = store.mk_list(&params);
            Kind::FnPtr(l, decode(store, sigs, r, trait_scope)?, false)
        }
        core::Ty::ExternFn(ps, r) => {
            let params = ps
                .iter()
                .map(|p| decode(store, sigs, p, trait_scope))
                .collect::<Result<Vec<_>>>()?;
            let l = store.mk_list(&params);
            Kind::FnPtr(l, decode(store, sigs, r, trait_scope)?, true)
        }
        core::Ty::Ptr(t) => {
            let t = decode(store, sigs, t, trait_scope)?;
            Kind::Std(Std::Ptr, store.mk_list(&[t]))
        }
        core::Ty::Apply(n, args, indices) if indices.is_empty() => {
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
            } else if let Some(rest) = n.strip_prefix("source opaque ") {
                let (f, k) = rest
                    .split_once(' ')
                    .and_then(|(f, k)| Some((FnId(f.parse().ok()?), k.parse().ok()?)))
                    .ok_or("unknown source opaque type")?;
                Kind::Opaque(f, k, list)
            } else if let Some(arity) = n.strip_prefix("source tuple ") {
                if arity.parse::<usize>().ok() != Some(ts.len()) {
                    return Err("wrong source tuple arity".into());
                }
                Kind::Tuple(list)
            } else {
                return Err("unknown source constructor".into());
            }
        }
        core::Ty::Apply(n, args, indices) if n == ALIVE && args.is_empty() => {
            let [key] = &indices[..] else {
                return Err("wrong source arity".into());
            };
            let key = decode_index(store, sigs, key, trait_scope)?;
            Kind::Std(Std::Alive, store.mk_list(&[key]))
        }
        // a struct's logical indices go back where its declaration has
        // them, among its type arguments (`encode`)
        core::Ty::Apply(n, args, indices) => {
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
                let t = match binder.opaque_index {
                    None => decode(
                        store,
                        sigs,
                        args.next().ok_or("wrong source arity")?,
                        trait_scope,
                    )?,
                    Some(_) => decode_index(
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
        core::Ty::Assoc(n, receiver, args, indices, member, own)
            if indices.is_empty() && own.is_empty() =>
        {
            let id = ItemId(
                n.strip_prefix("source trait ")
                    .ok_or("unknown source trait")?
                    .parse()
                    .map_err(|_| "unknown source trait")?,
            );
            let deed = sigs
                .traits
                .get(&id)
                .and_then(|t| t.associated.iter().find(|a| a.name == *member))
                .ok_or("unknown source associated member")?
                .token;
            let ts = std::iter::once(receiver.as_ref())
                .chain(args)
                .map(|t| decode(store, sigs, t, trait_scope))
                .collect::<Result<Vec<_>>>()?;
            Kind::Associated(id, deed, store.mk_list(&ts))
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
            Kind::Associated(id, _, _)
                if crate::record::derived(1, &sigs.invalid_associated_traits, &id) =>
            {
                true
            }
            Kind::Associated(_, _, l) | Kind::Adt(_, l) | Kind::Tuple(l) | Kind::Std(_, l) => {
                (0..store.len(l)).any(|i| rejected(sigs, store, store.at(l, i)))
            }
            Kind::Array(t, _) | Kind::Slice(t) | Kind::Lent(t, _) => rejected(sigs, store, t),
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
    let mut context = b.function_scope(scope, &scope.bounds)?;
    b.scope_opaques(&mut context)?;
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
            .any(|p| p.kind != GenericKind::Type)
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

/// Only missing evidence permits trying the owning iteration protocol. The
/// conversion and its iterator reuse the same checked declaration environment.
pub(crate) fn iteration_item(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &mut impl Store,
    scope: &FnSig,
    receiver: Ty,
) -> Result<Option<(Ty, bool)>> {
    let world = &reader.resolved().world;
    let standard_trait = |name: &str| -> Result<ItemId> {
        let id = world
            .std_module("iter")
            .and_then(|m| world.module(m).names.get(name))
            .and_then(|ids| ids.iter().find(|id| sigs.traits.contains_key(id)))
            .copied()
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
        receiver: core::Ty,
        member: &str,
    ) -> Result<Option<core::Ty>> {
        let goal = core::TraitApplication {
            name: trait_name(id),
            receiver,
            types: vec![],
            indices: vec![],
        };
        if env.evidence(scope, &goal).is_err() {
            return Ok(None);
        }
        let member = core::Ty::Assoc(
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
    let iterator = standard_trait("Iterator")?;
    let mut builder = Builder::new(reader, sigs, &*store);
    let receiver = builder.encode(receiver, trait_scope)?;
    let mut context = builder.function_scope(scope, &scope.bounds)?;
    builder.require(Dependency::Trait(iterator));
    builder.scope_opaques(&mut context)?;
    builder.finish()?;
    let mut env = Environment::new(&builder.program);
    let (item, consumed) =
        if let Some(item) = project(&mut env, &context, iterator, receiver.clone(), "Item")? {
            (item, false)
        } else {
            let consume = standard_trait("Consume")?;
            builder.require(Dependency::Trait(consume));
            builder.finish()?;
            let mut env = Environment::new(&builder.program);
            let Some(iter) = project(&mut env, &context, consume, receiver, "IntoIter")? else {
                return Ok(None);
            };
            let Some(item) = project(&mut env, &context, iterator, iter, "Item")? else {
                return Ok(None);
            };
            (item, true)
        };
    Ok(Some((decode(store, sigs, &item, trait_scope)?, consumed)))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RequirementFailure {
    TypeArgument(usize),
    Copy(usize),
    Discard(usize),
    Bound(usize),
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
    let mut visited = std::collections::HashSet::new();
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
const CLOSURE_LIMIT: usize = 256;

/// Adds what each available bound requires (supertraits and `where`
/// clauses, whatever their receiver), transitively, up to `limit` bounds.
fn close_bounds(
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
            let candidate = TraitApplication {
                interface: parent.interface,
                receiver: store.subst(parent.receiver, &arguments),
                arguments: parent
                    .arguments
                    .iter()
                    .map(|&t| store.subst(t, &arguments))
                    .collect(),
            };
            if !available.contains(&candidate) {
                available.push(candidate);
            }
        }
    }
    Ok(())
}

/// Resolve a qualified abstract member through the caller's inherited bounds.
pub(crate) fn inherited_bound(
    reader: &Reader<'_>,
    sigs: &Sigs,
    store: &impl Store,
    scope: &FnSig,
    goal: &TraitApplication,
) -> Result<bool> {
    let mut builder = Builder::new(reader, sigs, store);
    let mut context = builder.function_scope(scope, &scope.bounds)?;
    let goal = builder.application(goal, scope.trait_owner.is_some())?;
    builder.scope_opaques(&mut context)?;
    builder.finish()?;
    Ok(Environment::new(&builder.program).bound_evidence(&context, &goal))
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
    // Scalars have intrinsic classes and bare parameters carry their own.
    // Neither needs nominal trait implementations to establish these facts.
    let intrinsic_classes_only = required.is_empty()
        && !actual.is_empty()
        && generics.iter().all(|p| p.kind == GenericKind::Type)
        && actual.iter().all(|t| {
            matches!(
                store.kind(*t),
                Kind::Param(_) | Kind::Bool | Kind::Int(_) | Kind::Float(_) | Kind::Char
            )
        });
    let check = |bounds: &[TraitApplication]| -> Result<CallEvidence> {
        let mut b = Builder::new(reader, sigs, store);
        b.generic_bounds(file, generics)?;
        let trait_scope = scope.trait_owner.is_some();
        let mut context = b.function_scope(scope, bounds)?;
        let args = actual
            .iter()
            .zip(generics)
            .enumerate()
            .filter(|(_, (_, p))| p.kind == GenericKind::Type)
            .map(|(i, (t, p))| Ok((i, b.encode(*t, trait_scope)?, p)))
            .collect::<Result<Vec<_>>>()?;
        let goals = b.bounds(required, trait_scope)?;
        b.scope_opaques(&mut context)?;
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
        let mut picked = Vec::with_capacity(goals.len());
        for (i, goal) in goals.iter().enumerate() {
            match env.evidence(&context, goal) {
                Err(_) => return Ok(CallEvidence::Missing(RequirementFailure::Bound(i))),
                Ok(Evidence::Bound) => picked.push(Picked::Bound),
                Ok(Evidence::Implementation(selected, _)) => {
                    picked.push(Picked::Impl(source_implementation(&b, selected)))
                }
            }
        }
        Ok(CallEvidence::Satisfied(
            source_implementations(&b, &env),
            picked,
        ))
    };
    if intrinsic_classes_only || scope.bounds.is_empty() {
        return check(&[]);
    }
    let verdict = check(&scope.bounds);
    if verdict.is_err() {
        // An unrelated assumed trait can have implementations outside the
        // source query fragment. An independent proof still holds in the
        // caller's stronger scope. Failure in a weaker scope proves nothing.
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
    t: &core::Ty,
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
        ..Scope::default()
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
        ..Scope::default()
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
            return Ok(Some(RequirementFailure::Bound(i)));
        }
    }
    Ok(None)
}

fn source_implementation<S>(builder: &Builder<'_, '_, S>, selected: &core::ImplDecl) -> ImplId {
    let index = builder
        .program
        .generics
        .impls
        .iter()
        .position(|candidate| std::ptr::eq(candidate, selected))
        .expect("selected implementation belongs to this query");
    builder.impl_sources[index]
}

fn source_implementations<S>(builder: &Builder<'_, '_, S>, env: &Environment<'_>) -> Vec<ImplId> {
    let mut implementations = Vec::new();
    for selected in env.selected_implementations() {
        let source = source_implementation(builder, selected);
        if !implementations.contains(&source) {
            implementations.push(source);
        }
    }
    implementations
}

/// Resolve the prerequisites of the selected implementation's own declaration.
/// This includes concrete witnesses for supertraits and associated outputs.
pub fn implementation_dependencies(
    resolved: &proverb_resolve::Resolved,
    sigs: &Sigs,
    id: ImplId,
) -> Result<Vec<ImplId>> {
    let implementation = &sigs.impls[id.0 as usize];
    let Some((Def::Item(interface), _)) = &implementation.interface else {
        return Ok(vec![]);
    };
    let Some(tr) = sigs.traits.get(interface) else {
        return Ok(vec![]);
    };
    if tr.bounds.is_empty() && tr.associated.iter().all(|a| a.bounds.is_empty()) {
        return Ok(vec![]);
    }
    let reader = Reader::new(resolved);
    let mut builder = Builder::new(&reader, sigs, &sigs.interner);
    builder.require(Dependency::Trait(*interface));
    builder.finish()?;
    let index = builder
        .impl_sources
        .iter()
        .position(|source| *source == id)
        .ok_or("unrepresented source implementation")?;
    let mut env = Environment::new(&builder.program);
    declarations::check_implementation(&mut env, &builder.program.generics.impls[index])?;
    Ok(source_implementations(&builder, &env))
}

/// Source class evidence for a later typed logical elaborator. This performs
/// the same validated declaration/scope query as runtime call checking; a
/// nominal type does not gain Discard merely because no carrier value is used.
pub fn class_evidence(
    resolved: &proverb_resolve::Resolved,
    sigs: &Sigs,
    store: &impl Store,
    scope: &FnSig,
    ty: Ty,
) -> Result<(bool, bool)> {
    query_class_evidence(resolved, sigs, store, scope, ty)
}

/// Query a checked body's immutable type view without copying its interner.
pub fn class_evidence_in_body(
    resolved: &proverb_resolve::Resolved,
    sigs: &Sigs,
    view: &crate::ty::View<'_>,
    scope: &FnSig,
    ty: Ty,
) -> Result<(bool, bool)> {
    query_class_evidence(resolved, sigs, view, scope, ty)
}

fn query_class_evidence(
    resolved: &proverb_resolve::Resolved,
    sigs: &Sigs,
    store: &impl ReadTypes,
    scope: &FnSig,
    ty: Ty,
) -> Result<(bool, bool)> {
    let reader = Reader::new(resolved);
    let mut b = Builder::new(&reader, sigs, store);
    let input = b.encode(ty, scope.trait_owner.is_some())?;
    let mut context = b.function_scope(scope, &scope.bounds)?;
    b.scope_opaques(&mut context)?;
    b.finish()?;
    let mut env = Environment::new(&b.program);
    env.well_formed(&context, &input)?;
    let classes = env.classes(&context, &input)?;
    Ok((classes.copy, classes.discard))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ty::Types;
    use proverb_resolve::{PackageSource, resolve};

    fn query(text: &str) -> Result<Kind> {
        let resolved = resolve(vec![PackageSource {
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
        let scope = sigs.fns.iter().find(|f| f.name == "query").unwrap();
        let mut types = Types::new(&sigs.interner);
        let normalized = normalize(&Reader::new(&resolved), &sigs, &mut types, scope, scope.ret)?;
        Ok(types.kind(normalized))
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
    fn validation_precedes_resolution_even_for_unused_candidates() {
        let source = "trait Family { type Out; } impl Family for bool { type Out=u32; }";
        for invalid in [
            "impl Family for char { type Out=<char as Family>::Out; }",
            "perm Indexed(n: Nat) {} impl Family for char { type Out=Indexed(7); }",
            "struct Plain {} type Alias=Plain(7); impl Family for char { type Out=Alias; }",
            "trait Missing {} impl Family for char where char:Missing { type Out=u32; }",
            "impl<T: Family> Family for (T,) { type Out=<((T,),) as Family>::Out; }",
        ] {
            // refused, or the projection of a trait with a definition
            // against its rule, which is not worked out
            let result = query(&format!(
                "{source} {invalid} fn query() -> <bool as Family>::Out;"
            ));
            assert!(matches!(result, Err(_) | Ok(Kind::Error)), "{invalid}");
        }
    }
    #[test]
    fn custom_drop_is_not_misreported_as_missing_discard() {
        let source = "#[derive(!Discard)] struct Deed {} struct Auto { deed: Deed } impl Drop for Auto { fn drop(&mut self) {} } trait Family { type Out; } impl Family for Auto { type Out=u32; } fn query() -> <Auto as Family>::Out;";
        assert_eq!(
            query(source),
            Err("unrepresented Drop implementation".into())
        );
    }
    #[test]
    fn associated_class_obligations_are_checked_before_normalizing() {
        let source = "trait Family { type Out:Copy; } struct MoveOnly { } impl Family for bool { type Out=MoveOnly; } fn query() -> <bool as Family>::Out;";
        assert!(query(source).is_err());
    }
}
