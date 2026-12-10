//! Private generic queries over source identity. This is not elaboration or a
//! checked executable core program. The query engine is shared with core, while
//! the Lean frontend independently adapts its CST metadata to the Lean engine.
use crate::items::{
    AdtKind, FnSig, Generic, GenericKind, ImplId, Reader, Sigs, TraitApplication, last_segment,
    std_name,
};
use crate::ty::{IntTy, Kind, Std, Store, Ty};
use proverb_core::{
    generics::{
        declarations,
        environment::{Environment, Evidence, Scope},
        matching, termination,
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
        }
    }
}

/// The trait solver's programs that a package's queries have found
/// coherent, terminating and well formed, each by the declarations it
/// holds. A program is made of those declarations alone, so the verdict
/// is the same for every query that builds it: checked once, not at
/// every call. Only a success is kept, so a failure is reported the same
/// way whichever query meets it first.
///
/// Termination is a property of the package's declarations, checked once
/// per package by component (`core.check.impl.founded`): a query's program
/// adds only the caller's bounds, assumptions with no premises, which
/// close no cycle. Where every component is well formed and terminates, a
/// query's program does not repeat the analysis.
#[derive(Default)]
pub(crate) struct CheckedPrograms(
    std::sync::Mutex<std::collections::HashSet<Vec<Dependency>>>,
    std::sync::OnceLock<Components>,
);

/// The components whose termination check fails, and the declarations
/// they hold, terminal leaves excluded.
#[derive(Default)]
struct Components {
    failing: Vec<core::Program>,
    held: std::collections::HashSet<Dependency>,
}

impl CheckedPrograms {
    /// The components of the package's declarations whose termination
    /// check fails, computed once. A declaration left out of every
    /// component, as unsupported or incoherent, fails any query's program
    /// that holds it before termination is asked.
    fn nonterminating(&self, reader: &Reader<'_>, sigs: &Sigs) -> &Components {
        self.1.get_or_init(|| components(reader, sigs))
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
        }
    }
    fn function_scope(&mut self, scope: &FnSig, bounds: &[TraitApplication]) -> Result<Scope> {
        if self
            .reader
            .tree(scope.file)
            .node(scope.node)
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
                                core::Term::Const(format!("source scope {scope}"))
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
                        self.reader.tree(tr.file).node(a.node),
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
            Kind::Std(s @ (Std::Abort | Std::Heap | Std::Globals), _) => {
                self.require(Dependency::Root(s.name()));
                core::Ty::Named(root_name(s.name()))
            }
            Kind::Std(Std::Ptr, l) if self.store.read_len(l) == 1 => core::Ty::Ptr(Box::new(
                self.encode(self.store.read_at(l, 0), trait_scope)?,
            )),
            Kind::Array(t, Some(n)) => core::Ty::Array(Box::new(self.encode(t, trait_scope)?), n),
            Kind::Slice(t) => core::Ty::Slice(Box::new(self.encode(t, trait_scope)?)),
            _ => return Err("source query contains an unresolved or unrepresented type".into()),
        })
    }
    fn application(
        &mut self,
        a: &TraitApplication,
        trait_scope: bool,
    ) -> Result<core::TraitApplication> {
        self.require(Dependency::Trait(a.interface));
        Ok(core::TraitApplication {
            name: trait_name(a.interface),
            receiver: self.encode(a.receiver, trait_scope)?,
            types: a
                .arguments
                .iter()
                .map(|t| self.encode(*t, trait_scope))
                .collect::<Result<_>>()?,
            indices: vec![],
        })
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
        let bound = self.reader.tree(file).node(node);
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
            if !matches!(def,Some(Def::Item(id)) if self.reader.resolved.world.item(id).kind==ItemKind::Interface)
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
        let node = self.reader.tree(t.file).node(t.node);
        if node.child(K::WhereClause).is_some() {
            return Err("unrepresented trait prerequisites".into());
        }
        if unsupported_supertrait(self.reader.resolved, t, false).is_some() {
            return Err("unrepresented trait Self requirement".into());
        }
        self.generic_bounds(t.file, &t.generics)?;
        if t.generics.iter().any(|p| p.kind != GenericKind::Type) {
            return Err("unrepresented indexed trait declaration".into());
        }
        let ps = parameters(&t.generics, false)?;
        let bounds = self.bounds(&t.bounds, true)?;
        let mut associated = vec![];
        for a in t.associated.iter().filter(|a| !a.logical) {
            let n = self.reader.tree(t.file).node(a.node);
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
            indices: vec![],
            bounds,
            associated,
            members: vec![],
        });
        // Every candidate is represented, including unused implementations.
        for selected in self.sigs.impls_of_trait.get(&id).into_iter().flatten() {
            let i = selected.0 as usize;
            let imp = &self.sigs.impls[i];
            let node = self.reader.tree(imp.file).node(imp.node);
            if node.child(K::WhereClause).is_some()
                || node
                    .children()
                    .any(|n| n.kind() == K::PathType && n.child(K::ValueArgs).is_some())
            {
                return Err("unrepresented implementation requirements".into());
            }
            self.generic_bounds(imp.file, &imp.generics)?;
            if imp.generics.iter().any(|p| p.kind != GenericKind::Type) {
                return Err("unrepresented indexed trait declaration".into());
            }
            let ps = parameters(&imp.generics, false)?;
            let app = imp
                .application()
                .ok_or("unrepresented implementation head")?;
            let app = self.application(&app, false)?;
            let bounds = self.bounds(&imp.bounds, false)?;
            let mut associated = vec![];
            for a in &imp.associated {
                if t.associated
                    .iter()
                    .any(|member| member.logical && member.name == a.name)
                {
                    continue;
                }
                let node = self.reader.tree(imp.file).node(a.node);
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
                indices: vec![],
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
        if self.sigs.erased_permission_head(self.reader.resolved, id) {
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
        if self.sigs.impls_of.get(&id).into_iter().flatten().any(|i| {
            let imp = &self.sigs.impls[i.0 as usize];
            imp.interface.as_ref().is_some_and(|(def, _)| {
                matches!(std_name(Some(*def)), Some(("Drop", _, _)))
                    || self.reader.resolved.world.prelude.get("Drop") == Some(def)
            })
        }) {
            return Err("unrepresented Drop implementation".into());
        }
        let node = self
            .reader
            .tree(a.file)
            .node(self.reader.resolved.world.item(id).node);
        if node.child(K::WhereClause).is_some() || node.child(K::Params).is_some() {
            return Err("unrepresented data requirements".into());
        }
        for b in node
            .child(K::Bounds)
            .into_iter()
            .flat_map(|b| b.children())
            .filter(|b| b.kind() == K::Bound)
        {
            self.written_bound(a.file, b.index())?;
            let class = b
                .child(K::PathType)
                .and_then(last_segment)
                .and_then(|n| std_name(self.reader.def(a.file, n.index())));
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
            if self.seen.contains(&d) {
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
            return Ok(());
        }
        matching::check_coherence(&self.program.generics.impls)?;
        // only a program that holds a declaration of a failing component
        // can fail to terminate; the package's check reports that one
        let failing = &self
            .sigs
            .checked_programs
            .nonterminating(self.reader, self.sigs)
            .held;
        if key.iter().any(|d| failing.contains(d)) {
            termination::check(&self.program)?;
        }
        declarations::check(&self.program)?;
        if let Ok(mut c) = checked.lock() {
            c.insert(key);
        }
        Ok(())
    }
}
/// Complete metadata and coherence precede the termination verdict. An
/// unrepresented component is not mistaken for a failed termination check.
pub(crate) fn nonterminating_components<'s>(
    reader: &Reader<'_>,
    sigs: &'s Sigs,
) -> &'s [core::Program] {
    &sigs.checked_programs.nonterminating(reader, sigs).failing
}

/// The components whose termination check fails.
fn components(reader: &Reader<'_>, sigs: &Sigs) -> Components {
    use std::collections::{HashMap, HashSet, VecDeque};
    // Materialize each declaration once. Rebuilding a complete reachable
    // program from every leaf-first trait made a chain quadratic before SCT.
    let mut pending = sigs
        .traits
        .iter()
        .filter(|(_, t)| !t.associated.is_empty())
        .map(|(id, _)| Dependency::Trait(*id))
        .collect::<Vec<_>>();
    pending.sort_by_key(|d| match d {
        Dependency::Trait(id) => id.0,
        _ => 0,
    });
    let mut ids = HashMap::new();
    let mut keys = Vec::new();
    let mut pieces = Vec::new();
    let mut dependencies = Vec::new();
    let mut invalid = Vec::new();
    while let Some(d) = pending.pop() {
        if ids.contains_key(&d) {
            continue;
        }
        ids.insert(d.clone(), keys.len());
        keys.push(d.clone());
        let mut b = Builder::new(reader, sigs, &sigs.interner);
        // An overlap is local to this trait. Reject it before shared data
        // dependencies group components, so it cannot mask another cycle.
        let failed = b.declaration(d).is_err()
            || matching::check_coherence(&b.program.generics.impls).is_err();
        pending.extend(b.pending.iter().cloned());
        dependencies.push(b.pending);
        invalid.push(failed);
        pieces.push(b.program);
    }
    let edges = dependencies
        .iter()
        .map(|ds| ds.iter().map(|d| ids[d]).collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let mut reverse = vec![vec![]; pieces.len()];
    for (i, ds) in edges.iter().enumerate() {
        for &d in ds {
            reverse[d].push(i);
        }
    }
    let mut queue = invalid
        .iter()
        .enumerate()
        .filter_map(|(i, b)| b.then_some(i))
        .collect::<VecDeque<_>>();
    while let Some(i) = queue.pop_front() {
        for &parent in &reverse[i] {
            if !invalid[parent] {
                invalid[parent] = true;
                queue.push_back(parent);
            }
        }
    }
    // Independent declaration components are validated separately, so an
    // unsupported or incoherent component cannot conceal another one's cycle.
    // Atoms/tuple layouts are terminal leaves shared by otherwise unrelated
    // components; they do not join those components together.
    let terminal = |i: usize| {
        matches!(
            keys[i],
            Dependency::Atom(_) | Dependency::Root(_) | Dependency::Tuple(_)
        )
    };
    let mut visited = vec![false; pieces.len()];
    let mut failures = Components::default();
    for start in 0..pieces.len() {
        if invalid[start] || visited[start] || terminal(start) {
            continue;
        }
        let mut members = Vec::new();
        let mut stack = vec![start];
        let mut leaves = HashSet::new();
        while let Some(i) = stack.pop() {
            if invalid[i] || visited[i] {
                continue;
            }
            visited[i] = true;
            members.push(i);
            for &d in &edges[i] {
                if terminal(d) {
                    leaves.insert(d);
                } else {
                    stack.push(d);
                }
            }
            stack.extend(reverse[i].iter().copied().filter(|j| !invalid[*j]));
        }
        let held: Vec<Dependency> = members.iter().map(|&i| keys[i].clone()).collect();
        members.extend(leaves);
        members.sort_unstable();
        let mut program = Builder::new(reader, sigs, &sigs.interner).program;
        for i in members {
            let piece = &pieces[i];
            program.structs.extend(piece.structs.iter().cloned());
            program
                .generics
                .structs
                .extend(piece.generics.structs.iter().cloned());
            program
                .generics
                .permissions
                .extend(piece.generics.permissions.iter().cloned());
            program
                .generics
                .traits
                .extend(piece.generics.traits.iter().cloned());
            program
                .generics
                .impls
                .extend(piece.generics.impls.iter().cloned());
        }
        if matching::check_coherence(&program.generics.impls).is_ok()
            && termination::check(&program).is_err()
        {
            failures.failing.push(program);
            failures.held.extend(held);
        }
    }
    failures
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
            } else if let Some(arity) = n.strip_prefix("source tuple ") {
                if arity.parse::<usize>().ok() != Some(ts.len()) {
                    return Err("wrong source tuple arity".into());
                }
                Kind::Tuple(list)
            } else {
                return Err("unknown source constructor".into());
            }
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

/// Query only after metadata/coherence/termination checks. `Unknown` and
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
            Kind::Associated(id, _, _) if sigs.invalid_associated_traits.contains(&id) => true,
            Kind::Associated(_, _, l) | Kind::Adt(_, l) | Kind::Tuple(l) | Kind::Std(_, l) => {
                (0..store.len(l)).any(|i| rejected(sigs, store, store.at(l, i)))
            }
            Kind::Array(t, _) | Kind::Slice(t) => rejected(sigs, store, t),
            Kind::Arrow(a, b) => rejected(sigs, store, a) || rejected(sigs, store, b),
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
    let node = reader.tree(implementation.file).node(implementation.node);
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
    let world = &reader.resolved.world;
    let standard_trait = |name: &str| -> Result<ItemId> {
        let id = world
            .std_module("iter")
            .and_then(|m| world.module(m).names.get(name))
            .and_then(|ids| ids.iter().find(|id| sigs.traits.contains_key(id)))
            .copied()
            .ok_or("missing standard iteration protocol")?;
        if sigs.invalid_associated_traits.contains(&id) {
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
    let context = builder.function_scope(scope, &scope.bounds)?;
    builder.require(Dependency::Trait(iterator));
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
    let reader = Reader { resolved };
    let bounds = reader.tree(tr.file).node(tr.node).child(K::Bounds)?;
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
/// declared bounds. Validate the component's termination before traversing it.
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
        let decl = reader.tree(tr.file).node(tr.node);
        if decl.child(K::WhereClause).is_some() {
            // A `where` clause may require a trait of any type, which the
            // checked program below cannot state: the closure is bounded
            // by size instead (`core.check.impl.founded`).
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
                .tree(tr.file)
                .node(node)
                .child(K::PathType)
                .and_then(last_segment)
                .and_then(|n| reader.def(tr.file, n.index()));
            if matches!(target, Some(Def::Item(id)) if sigs.traits.contains_key(&id)) {
                builder.written_bound(tr.file, node)?;
            }
        }
        pending.extend(tr.bounds.iter().map(|b| b.interface));
        let bounds = builder.bounds(&tr.bounds, true)?;
        builder.program.generics.traits.push(core::TraitDecl {
            charter: false,
            charter_asset: None,
            name: trait_name(id),
            parameters: parameters(&tr.generics, false)?,
            bounds,
            indices: vec![],
            associated: vec![],
            members: vec![],
            logical_interface: None,
            logical_models: vec![],
            logical_self_snapshot: false,
        });
    }
    termination::check(&builder.program)?;
    close_bounds(sigs, store, available, usize::MAX)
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
    let context = builder.function_scope(scope, &scope.bounds)?;
    let goal = builder.application(goal, scope.trait_owner.is_some())?;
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
        .tree(callee.file)
        .node(callee.node)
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
        let context = b.function_scope(scope, bounds)?;
        let args = actual
            .iter()
            .zip(generics)
            .enumerate()
            .filter(|(_, (_, p))| p.kind == GenericKind::Type)
            .map(|(i, (t, p))| Ok((i, b.encode(*t, trait_scope)?, p)))
            .collect::<Result<Vec<_>>>()?;
        let goals = b.bounds(required, trait_scope)?;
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
    let reader = Reader { resolved };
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
    let reader = Reader { resolved };
    let mut b = Builder::new(&reader, sigs, store);
    let input = b.encode(ty, scope.trait_owner.is_some())?;
    let context = b.function_scope(scope, &scope.bounds)?;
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
        let sigs = crate::items::collect(&resolved, 1);
        assert!(sigs.diags.is_empty(), "{:?}", sigs.diags);
        let scope = sigs.fns.iter().find(|f| f.name == "query").unwrap();
        let mut types = Types::new(&sigs.interner);
        let normalized = normalize(
            &Reader {
                resolved: &resolved,
            },
            &sigs,
            &mut types,
            scope,
            scope.ret,
        )?;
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
            "impl Family for char { type Out=fn(); }",
            "perm Indexed(n: Nat) {} impl Family for char { type Out=Indexed(7); }",
            "struct Plain {} type Alias=Plain(7); impl Family for char { type Out=Alias; }",
            "trait Missing {} impl Family for char where char:Missing { type Out=u32; }",
            "impl<T: Family> Family for (T,) { type Out=<((T,),) as Family>::Out; }",
        ] {
            assert!(
                query(&format!(
                    "{source} {invalid} fn query() -> <bool as Family>::Out;"
                ))
                .is_err(),
                "{invalid}"
            );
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
