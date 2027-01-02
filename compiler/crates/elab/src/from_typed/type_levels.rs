//! Declaration analysis for logic.level and logic.level.param.
//! A type can contain a parameter without storing it (a pointer, a proof,
//! a phantom field). First compute which arguments contribute to a result
//! level, then remove marks forced ordinary by uses in signatures.
use super::{BTreeMap, BTreeSet, LayeredMap, t, visit::Visit};
use std::borrow::Borrow;
use t::{DeclKind as D, Ty};

#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Signature {
    pub params: Vec<(String, bool)>,
    /// Positions in the lowered telescope that supply level arguments.
    /// Dictionary and proof binders occupy positions too.
    pub function_slots: Vec<usize>,
    /// Names of the type binders at function_slots, including the
    /// associated types brought into scope by trait bounds.
    pub level_binders: Vec<String>,
    pub assocs: BTreeSet<String>,
    pub fields: BTreeSet<usize>,
    pub record: bool,
    /// One path through fields to a typed record, for P0336.
    // Postcard encodes fields by position. Keep the tag even for None.
    #[serde(default)]
    pub record_field: Option<String>,
    #[serde(default)]
    pub typed_record: bool,
    #[serde(default)]
    pub builtin: bool,
    /// The built-in model projection represents the model variable
    /// already provided for every type parameter.
    pub model: bool,
}

type Table = LayeredMap<String, Signature>;

fn params(d: &t::TypedDecl) -> &[t::TyParam] {
    match &d.kind {
        D::Struct(s) => &s.type_params,
        D::Enum(s) => &s.type_params,
        D::Perm(s) => &s.type_params,
        D::Prop(s) => &s.type_params,
        D::Trait(s) => &s.type_params,
        D::Impl(s) => &s.type_params,
        D::Fn(s) | D::LogicFn(s) => &s.type_params,
        D::Static { .. } => &[],
    }
}

fn initial(d: &t::TypedDecl) -> Signature {
    let mut sig = Signature {
        model: d.lang.as_deref() == Some("model"),
        builtin: d.lang.is_some(),
        record: d.lang.as_deref() == Some("typed.record"),
        typed_record: d.lang.as_deref() == Some("typed.record"),
        ..Signature::default()
    };
    if let D::Trait(tr) = &d.kind {
        // Model is lowered as the built-in projection, without a
        // dictionary. Its receiver and result have independent levels.
        sig.params.push(("Self".into(), tr.logical || sig.model));
        if sig.model {
            sig.assocs.extend(tr.assocs.iter().cloned());
        }
        sig.assocs.extend(
            tr.assoc_decls
                .iter()
                .filter(|a| a.logical)
                .map(|a| a.name.clone()),
        );
    }
    let all = matches!(d.kind, D::Struct(_) | D::Enum(_) | D::Prop(_));
    sig.params.extend(
        params(d)
            .iter()
            .map(|p| (p.name.clone(), !p.r#const && (all || p.logical))),
    );
    sig
}

/// Names that can affect the level. A declared proposition never stores
/// its arguments. Neither does a function pointer.
fn parts(d: &t::TypedDecl, table: &Table, ty: t::TyId, names: &mut BTreeSet<String>) -> bool {
    let mut part = |u| parts(d, table, u, names);
    match d.ty(ty) {
        Ty::Param(n) => {
            names.insert(n.clone());
            false
        }
        Ty::Array { elem, .. } | Ty::Slice(elem) | Ty::Snap(elem) => part(*elem),
        Ty::Tuple(ts) | Ty::Dependent { parts: ts, .. } => {
            ts.iter().fold(false, |r, u| part(*u) | r)
        }
        Ty::Arrow { param, ret } if !matches!(d.ty(*ret), Ty::Proof(_)) => {
            part(*param) | part(*ret)
        }
        Ty::Adt { path, args, .. } => table.get(d.path_of(*path)).is_some_and(|a| {
            a.fields
                .iter()
                .filter_map(|i| args.get(*i))
                .fold(a.record, |r, u| part(*u) | r)
        }),
        Ty::Assoc {
            name,
            r#trait,
            args,
            ..
        } => {
            if table.get(d.path_of(*r#trait)).is_some_and(|t| t.model) {
                return args.first().is_some_and(|u| part(*u));
            }
            if table
                .get(d.path_of(*r#trait))
                .is_some_and(|t| t.assocs.contains(name))
            {
                // Only a free projection has its own level. A binding
                // such as K: Corp<Stake = S> takes S's level instead.
                if let Some(Ty::Param(receiver)) = args.first().map(|u| d.ty(*u))
                    && let Some(bound) = params(d)
                        .iter()
                        .find(|p| &p.name == receiver)
                        .and_then(|p| p.bounds.iter().find(|b| b.r#trait == *r#trait))
                {
                    if let Some((_, ty)) = bound.bindings.iter().find(|(n, _)| n == name) {
                        if let Ty::Param(x) = d.ty(*ty) {
                            names.insert(x.clone());
                        }
                    } else {
                        names.insert(format!("{receiver}::{name}"));
                    }
                } else {
                    names.insert(name.clone());
                }
            }
            false
        }
        _ => false,
    }
}

pub(super) fn classify(table: &mut Table, input: &[impl Borrow<t::TypedDecl>]) {
    // Inherent impls share their path with the type. Each of their
    // methods already carries the impl's parameters in its signature.
    let ds: Vec<&t::TypedDecl> = input
        .iter()
        .map(Borrow::borrow)
        .filter(|d: &&t::TypedDecl| !matches!(&d.kind, D::Impl(i) if i.r#trait.is_none()))
        .collect();
    let mut owner = BTreeMap::new();
    for &d in &ds {
        let path = d.path_of(d.path);
        table.insert(path.to_owned(), initial(d));
        let members = match &d.kind {
            D::Trait(t) => &t.members,
            D::Impl(i) if i.r#trait.is_some() => &i.members,
            _ => continue,
        };
        for (_, m) in members {
            owner.insert(d.path_of(*m), path);
        }
    }
    // The typed tree records a direct Logical class on an associated
    // type separately from its trait bounds. A bound giving Logical
    // through a supertrait counts too, e.g. Corp.Stake: Charter.
    // A language item's interface takes an ordinary receiver, as does that
    // of a trait with such a supertrait; `Charter` is the one that takes a
    // level. A dictionary's receiver has the sort of its interface's first
    // argument, so an associated type bounded by one of them stays ordinary.
    // This is a limit of the compiler, not `logic.level.param`: `Self` of a
    // `Period` cannot be a type that holds a `Rec`.
    let mut closed: BTreeSet<&str> = ds
        .iter()
        .filter(|d| matches!(d.kind, D::Trait(_)))
        .filter(|d| d.lang.as_deref().is_some_and(|l| l != "charter"))
        .map(|d| d.path_of(d.path))
        .collect();
    loop {
        let more: Vec<&str> = ds
            .iter()
            .filter_map(|d| match &d.kind {
                D::Trait(tr)
                    if !closed.contains(d.path_of(d.path))
                        && tr
                            .supertraits
                            .iter()
                            .any(|s| closed.contains(d.path_of(s.r#trait))) =>
                {
                    Some(d.path_of(d.path))
                }
                _ => None,
            })
            .collect();
        if more.is_empty() {
            break;
        }
        closed.extend(more);
    }
    for &d in &ds {
        let D::Trait(tr) = &d.kind else { continue };
        for a in &tr.assoc_decls {
            if a.bounds.iter().any(|b| {
                !closed.contains(d.path_of(b.r#trait))
                    && table
                        .get(d.path_of(b.r#trait))
                        .is_some_and(|t| t.params.first().is_some_and(|(_, marked)| *marked))
            }) {
                table
                    .get_mut(d.path_of(d.path))
                    .unwrap()
                    .assocs
                    .insert(a.name.clone());
            }
        }
    }
    // Core requires a custom drop to have exactly the parameters
    // declared by its type, including the levels of their bounds.
    // A derived Drop applies only where its extra bounds hold. Those
    // bounds do not restrict the type itself (e.g. Option<Rec> in proofs).
    for &d in &ds {
        let drop = match &d.kind {
            D::Struct(s) if !s.derived_drop => s.drop,
            D::Enum(e) if !e.derived_drop => e.drop,
            _ => None,
        };
        if let Some(f) = drop
            && let Some(drop) = table.get(d.path_of(f))
        {
            let allowed = drop.params.clone();
            for ((_, marked), (_, other)) in table
                .get_mut(d.path_of(d.path))
                .unwrap()
                .params
                .iter_mut()
                .zip(allowed)
            {
                *marked &= other;
            }
        }
    }
    // A replacement model is a function of the structure's snapshot.
    // Its own type parameters constrain the structure at the same slots.
    for &d in &ds {
        if let D::Impl(i) = &d.kind
            && i.r#trait
                .as_ref()
                .is_some_and(|tr| d.path_of(tr.r#trait) == super::MODEL)
            && let Ty::Adt { path, args, .. } = d.ty(i.self_ty)
            && let Some(sig) = table.get_mut(d.path_of(*path))
        {
            for ((_, marked), arg) in sig.params.iter_mut().zip(args) {
                if let Ty::Param(n) = d.ty(*arg) {
                    *marked &= i.type_params.iter().any(|p| p.name == *n && p.logical);
                }
            }
        }
    }
    // Seed every inherited parameter before inspecting any caller.
    for (&member, &parent) in &owner {
        let inherited = table.get(parent).unwrap().params.clone();
        if let Some(sig) = table.get_mut(member) {
            for (n, m) in &mut sig.params {
                *m = inherited.iter().any(|(a, b)| a == n && *b);
            }
        }
    }
    // The least fixed point handles recursive fields and is independent
    // of the order of mutually referring declarations.
    loop {
        let mut changed = false;
        for &d in &ds {
            let path = d.path_of(d.path);
            let mut names = BTreeSet::new();
            let mut field_path = None;
            let field = |f: &t::FieldDecl| {
                if parts(d, table, f.ty, &mut names) && field_path.is_none() {
                    let mut path = f.name.clone();
                    if let Ty::Adt { path: inner, .. } = d.ty(f.ty)
                        && let Some(more) = table
                            .get(d.path_of(*inner))
                            .and_then(|s| s.record_field.as_ref())
                    {
                        path.push('.');
                        path.push_str(more);
                    }
                    field_path = Some(path);
                }
            };
            match &d.kind {
                D::Struct(s) => s.fields.iter().for_each(field),
                D::Enum(e) => e.variants.iter().flat_map(|v| &v.1).for_each(field),
                _ => continue,
            }
            let sig = table.get_mut(path).unwrap();
            if field_path.is_some() && !sig.record {
                sig.record_field = field_path;
                sig.record = true;
                changed = true;
            }
            for (i, (n, _)) in sig.params.iter().enumerate() {
                if names.contains(n) {
                    changed |= sig.fields.insert(i);
                }
            }
        }
        if !changed {
            break;
        }
    }
    // Members inherit their owner's marks. Their own parameters start
    // ordinary. A restriction in a member signature also binds its owner.
    loop {
        let mut changed = false;
        for &d in &ds {
            let path = d.path_of(d.path);
            let parent = owner.get(path).copied();
            let sig = table.get(path).unwrap();
            if !sig.params.iter().any(|(_, m)| *m) && sig.assocs.is_empty() && parent.is_none() {
                continue;
            }
            let mut walk = Walk {
                d,
                table,
                node: d.node,
                problem: None,
                checking: false,
                env: None,
                ordinary: BTreeSet::new(),
                seen: BTreeSet::new(),
            };
            walk.header();
            let ordinary = walk.ordinary;
            if let Some(p) = parent {
                let inherited = table.get(p).unwrap().params.clone();
                for (n, m) in &mut table.get_mut(path).unwrap().params {
                    let mark = inherited.iter().any(|(a, b)| a == n && *b) && !ordinary.contains(n);
                    changed |= *m != mark;
                    *m = mark;
                }
            }
            for p in [Some(path), parent].into_iter().flatten() {
                let sig = table.get_mut(p).unwrap();
                for (n, m) in &mut sig.params {
                    if *m && ordinary.contains(n) {
                        *m = false;
                        changed = true;
                    }
                }
                for n in &ordinary {
                    changed |= sig.assocs.remove(n);
                }
            }
        }
        if !changed {
            break;
        }
    }
    // A parametric function has one type binder for each formal and
    // no additional snapshot, evidence, or dictionary binders. This depends
    // on the signature alone, even for a mutually recursive group.
    for &d in &ds {
        let D::LogicFn(f) = &d.kind else { continue };
        let path = d.path_of(d.path);
        if owner.contains_key(path)
            || (d.lang.is_some()
                && f.body.is_none()
                && !f
                    .attrs
                    .lang
                    .as_deref()
                    .is_some_and(|n| n == "funext" || n.starts_with("list.")))
            || f.type_params.is_empty()
            || !f
                .type_params
                .iter()
                .all(|q| q.bounds.is_empty() && !q.r#const)
        {
            continue;
        }
        let sig = table.get_mut(path).unwrap();
        sig.function_slots = sig
            .params
            .iter()
            .enumerate()
            .filter_map(|(i, (_, m))| m.then_some(i))
            .collect();
        sig.level_binders = sig
            .function_slots
            .iter()
            .map(|&i| sig.params[i].0.clone())
            .collect();
    }
}

struct Walk<'a, 'b> {
    d: &'a t::TypedDecl,
    table: &'b Table,
    env: Option<&'b super::Env>,
    node: t::NodeId,
    problem: Option<(t::NodeId, String)>,
    checking: bool,
    ordinary: BTreeSet<String>,
    seen: BTreeSet<u32>,
}

impl<'a> Walk<'a, '_> {
    // ExactType.Value takes an ordinary carrier. An exact type names
    // even a phantom argument, independently of the model's fields.
    fn exact_argument(&mut self, ty: t::TyId) {
        match self.d.ty(ty) {
            Ty::Adt { args, .. } | Ty::Tuple(args) | Ty::Dependent { parts: args, .. } => {
                for &arg in args {
                    self.exact_argument(arg);
                }
            }
            Ty::Ptr(t) | Ty::Slice(t) | Ty::Array { elem: t, .. } => self.exact_argument(*t),
            _ => self.require_ordinary(ty),
        }
    }

    /// A run-time parameter of a logic function or an implementation
    /// stands for a type that memory can store, which is ordinary. Only
    /// a proposition has run-time parameters for other types, so only
    /// there can such an argument name one.
    fn stored_arguments(&mut self, path: t::PathId, types: &[t::TyId]) {
        let path = self.d.path_of(path);
        if let D::Prop(_) = self.d.kind
            && let Some(env) = self.env
            && let Some(runtime) = env.runtime_params.get(path)
            && let Some(generics) = env.logic_generics.get(path)
        {
            for (param, &ty) in generics.iter().zip(types) {
                if runtime.contains(&param.name) {
                    self.require_ordinary(ty);
                }
            }
        }
    }

    fn require_ordinary(&mut self, t: t::TyId) {
        if !self.checking {
            parts(self.d, self.table, t, &mut self.ordinary);
            return;
        }
        if self.problem.is_some() {
            return;
        }
        let mut names = BTreeSet::new();
        let concrete = parts(self.d, self.table, t, &mut names);
        let description = if concrete {
            match self.d.ty(t) {
                Ty::Adt { path, .. } => {
                    let name = self.d.path_of(*path).rsplit("::").next().unwrap();
                    if self
                        .table
                        .get(self.d.path_of(*path))
                        .is_some_and(|s| s.typed_record)
                    {
                        format!("`{name}` is a typed record")
                    } else if let Some(field) = self
                        .table
                        .get(self.d.path_of(*path))
                        .and_then(|s| s.record_field.as_deref())
                    {
                        if name.starts_with("ProverbCallback") {
                            format!("this closure captures `{field}`, which holds a typed record")
                        } else {
                            format!("`{name}` holds a typed record in `{field}`")
                        }
                    } else {
                        format!("`{name}` holds a typed record")
                    }
                }
                _ => "this type holds a typed record".to_owned(),
            }
        } else {
            let Some(sig) = self.table.get(self.d.path_of(self.d.path)) else {
                return;
            };
            let Some(n) = names.into_iter().find(|n| {
                sig.params.iter().any(|(p, m)| p == n && *m)
                    || sig.assocs.contains(n)
                    || n.contains("::")
            }) else {
                return;
            };
            format!("`{n}` may be a type that holds typed records")
        };
        self.problem = Some((self.node, description));
    }
    fn args(&mut self, path: t::PathId, start: usize, ts: &[t::TyId]) {
        let path_name = self.d.path_of(path);
        if let Some(sig) = self.table.get(path_name) {
            for (&ty, (_, marked)) in ts.iter().zip(sig.params.iter().skip(start)) {
                if !marked {
                    let before = self.problem.is_none();
                    self.require_ordinary(ty);
                    if before && let Some((_, msg)) = &mut self.problem {
                        let callee = self.d.path_of(path).rsplit("::").next().unwrap();
                        *msg = format!("{msg}, but `{callee}` requires an ordinary type");
                    }
                }
            }
        }
        self.tys(ts);
    }
    fn bound(&mut self, receiver: Option<t::TyId>, name: Option<&str>, b: &'a t::TraitRef) {
        let sig = self.table.get(self.d.path_of(b.r#trait));
        if sig.is_some_and(|s| s.params.first().is_some_and(|p| !p.1)) {
            if let Some(n) = name {
                self.ordinary.insert(n.to_owned());
            }
            if let Some(t) = receiver {
                self.require_ordinary(t);
            }
        }
        self.args(b.r#trait, 1, &b.args);
        self.terms(&b.indices);
        for (n, t) in &b.bindings {
            if sig.is_some_and(|s| !s.assocs.contains(n)) {
                self.require_ordinary(*t);
            }
            self.ty(*t);
        }
    }
    fn header(&mut self) {
        let d = self.d;
        for p in params(d) {
            for b in &p.bounds {
                self.bound(None, Some(&p.name), b);
            }
            if let Some(t) = p.default {
                self.ty(t);
            }
        }
        let mut indices: &[t::LogicalParam] = &[];
        let mut wheres: &[t::WhereBound] = &[];
        match &d.kind {
            D::Fn(f) | D::LogicFn(f) => {
                wheres = &f.wheres;
                for (id, value) in &f.generic {
                    self.ty(f.locals[id.0 as usize].ty);
                    self.exprs(value);
                }
                for p in &f.params {
                    self.ty(p.ty);
                }
                for n in &f.needs {
                    self.ty(n.ty);
                    if let Some(t) = n.after {
                        self.ty(t);
                    }
                }
                for g in &f.gives {
                    self.ty(g.ty);
                }
                self.ty(f.ret);
                self.exprs(&f.decreases);
            }
            D::Struct(s) => {
                indices = &s.indices;
                for f in &s.fields {
                    self.ty(f.ty);
                }
            }
            D::Enum(s) => {
                for (_, fs) in &s.variants {
                    for f in fs {
                        self.ty(f.ty);
                    }
                }
            }
            D::Perm(s) => {
                indices = &s.indices;
                for f in &s.fields {
                    self.ty(f.ty);
                }
            }
            D::Prop(s) => {
                indices = &s.params;
                for v in &s.locals {
                    self.ty(v.ty);
                }
                for a in s.arms.iter().flatten() {
                    self.statements(&a.stmts);
                    self.exprs(a.parts.iter().map(|p| &p.prop));
                }
            }
            D::Trait(t) => {
                indices = &t.indices;
                wheres = &t.wheres;
                for b in &t.supertraits {
                    self.bound(None, Some("Self"), b);
                }
                for a in &t.assoc_decls {
                    for (_, u) in &a.indices {
                        self.ty(*u);
                    }
                    for b in &a.bounds {
                        self.bound(None, Some(&a.name), b);
                    }
                }
            }
            D::Impl(i) => {
                indices = &i.indices;
                wheres = &i.wheres;
                self.ty(i.self_ty);
                if let Some(b) = &i.r#trait {
                    self.bound(Some(i.self_ty), None, b);
                    for (n, u) in &i.assoc_tys {
                        if self
                            .table
                            .get(d.path_of(b.r#trait))
                            .is_some_and(|s| !s.assocs.contains(n))
                        {
                            self.require_ordinary(*u);
                        }
                        self.ty(*u);
                    }
                }
            }
            D::Static { ty, .. } => {
                self.require_ordinary(*ty);
                self.ty(*ty);
            }
        }
        for p in indices {
            self.ty(p.ty);
            self.exprs(&p.default);
        }
        for w in wheres {
            self.ty(w.ty);
            self.bound(Some(w.ty), None, &w.bound);
        }
    }
}

impl<'a> Visit<'a> for Walk<'a, '_> {
    fn at(&mut self, node: t::NodeId) {
        self.node = node;
    }
    fn implementation(&mut self, path: t::PathId, args: &[t::TyId]) {
        self.stored_arguments(path, args);
        self.args(path, 0, args);
    }
    fn proposition(&mut self, path: t::PathId, types: &[t::TyId]) {
        self.args(path, 0, types);
    }
    fn runtime(&mut self, e: &'a t::Expr) {
        use t::ExprKind as K;
        match &e.kind {
            K::IndexRange {
                base,
                start,
                end,
                proof,
            } => {
                self.expr(base);
                self.exprs(start.as_deref());
                self.exprs(end.as_deref());
                self.proof(proof);
            }
            K::SequenceWrite {
                base,
                start,
                end,
                value,
            } => {
                self.expr(base);
                self.expr(start);
                self.exprs(end.as_deref());
                self.expr(value);
            }
            K::FreshField { value, .. } | K::Repeat { value, .. } => self.expr(value),
            K::PlaceTuple { parts, .. } => self.exprs(parts),
            K::Closure(c) => {
                self.expr(&c.body);
            }
            K::CallPtr {
                f,
                args,
                needs,
                outputs,
            } => {
                self.expr(f);
                self.exprs(args);
                self.entries(needs);
                for (_, g) in outputs {
                    self.ty(g.ty);
                }
            }
            K::Assign { place, value } => {
                self.expr(place);
                self.expr(value);
            }
            K::CompoundAssign {
                place, rhs, proof, ..
            } => {
                self.expr(place);
                self.expr(rhs);
                self.proof(proof);
            }
            K::TryBlock { body, .. } => self.block(body),
            K::Loop { body, gives, .. } => {
                for g in gives {
                    self.ty(g.ty);
                }
                self.block(body);
            }
            K::While {
                body,
                gives,
                els,
                else_entries,
                ..
            }
            | K::WhileLet {
                body,
                gives,
                els,
                else_entries,
                ..
            }
            | K::For {
                body,
                gives,
                els,
                else_entries,
                ..
            } => {
                match &e.kind {
                    K::While { cond, .. } => self.expr(cond),
                    K::WhileLet { links, .. } => self.links(links),
                    K::For {
                        head,
                        next,
                        step,
                        within,
                        ..
                    } => {
                        self.expr(head);
                        self.expr(next);
                        self.links(std::slice::from_ref(step.as_ref()));
                        if let Some(w) = within {
                            self.call(&w.within);
                            self.call(&w.start);
                            self.call(&w.step);
                        }
                    }
                    _ => unreachable!(),
                }
                for g in gives {
                    self.ty(g.ty);
                }
                self.block(body);
                if let Some(b) = els {
                    self.block(b);
                }
                self.entries(else_entries);
            }
            K::Using {
                periods,
                heads,
                pat,
                body,
            } => {
                for p in periods {
                    self.tys(&[p.ty, p.held]);
                }
                for h in heads {
                    self.expr(&h.place);
                    self.tys(&[h.inside, h.held]);
                }
                if let Some(p) = pat {
                    self.pat(p);
                }
                self.block(body);
            }
            K::Break { value, entries, .. } => {
                self.exprs(value.as_deref());
                self.entries(entries);
            }
            K::Giving { value, entries } => {
                self.expr(value);
                self.entries(entries);
            }
            K::Return(value) => self.exprs(value.as_deref()),
            K::Continue { .. } | K::Continued(_) => {}
            _ => unreachable!(),
        }
    }
    fn tree(&self) -> &'a t::TypedDecl {
        self.d
    }
    fn ty(&mut self, t: t::TyId) {
        if !self.seen.insert(t.0) {
            return;
        }
        match self.d.ty(t) {
            Ty::Adt {
                path,
                args,
                indices,
            }
            | Ty::Assoc {
                r#trait: path,
                args,
                indices,
                ..
            } => {
                // The model of a run-time aggregate can go through a
                // `match` on its snapshot, whose result is ordinary.
                // Logic functions have only logical parameters, or those
                // of an implementation, which are ordinary already.
                if !self.checking
                    && let D::Prop(_) = self.d.kind
                    && let Some(env) = self.env
                    && env.models.contains_key(self.d.path_of(*path))
                {
                    for &arg in args {
                        self.require_ordinary(arg);
                    }
                }
                self.args(*path, 0, args);
                self.terms(indices);
            }
            Ty::Tuple(ts) | Ty::Dependent { parts: ts, .. } => self.tys(ts),
            Ty::Array { elem, .. } | Ty::Slice(elem) => {
                // The sequence representation uses the prelude length
                // witness, whose element binder is ordinary.
                if !self.checking {
                    self.require_ordinary(*elem);
                }
                self.ty(*elem)
            }
            Ty::Ptr(elem) | Ty::Snap(elem) => self.ty(*elem),
            Ty::Arrow { param, ret } => self.tys(&[*param, *ret]),
            Ty::FnPtr {
                params,
                ret,
                needs,
                gives,
                ..
            } => {
                self.tys(params);
                self.ty(*ret);
                for (_, n) in needs {
                    self.ty(*n);
                }
                self.tys(gives);
            }
            Ty::Proof(p) => self.expr(self.d.term(*p)),
            _ => {}
        }
    }
    fn call(&mut self, c: &'a t::Callee) {
        use super::used_params::{Known, Used};
        let path = self.d.path_of(c.item);
        if let Some(env) = self.env
            && let Some(runtime) = env.runtime_params.get(path)
            && let Some(generics) = env.logic_generics.get(path)
        {
            for (i, (param, &ty)) in generics.iter().zip(&c.types).enumerate() {
                if runtime.contains(&param.name) && env.of_fn(path, i) == Used::All {
                    self.exact_argument(ty);
                }
            }
        }
        self.stored_arguments(c.item, &c.types);
        self.args(c.item, 0, &c.types);
        self.exprs(&c.logical);
        self.exprs(c.agree.iter().map(|a| &a.term));
        self.impls(&c.impls);
    }
    fn unread(&mut self) {}
}

/// The fixed point is final when bodies are visited. A use can now only
/// pass or produce P0336, never narrow a parameter.
pub(super) fn check(table: &Table, d: &t::TypedDecl) -> super::R<()> {
    if matches!(&d.kind, D::Impl(i) if i.r#trait.is_none()) {
        return Ok(());
    }
    // Only a parameter, an associated type or a record can make
    // parts report a level above the ordinary one. Every type in a
    // signature or body has an entry in this declaration's type table.
    if !d.tys.iter().any(|ty| match ty {
        Ty::Param(_) | Ty::Assoc { .. } => true,
        Ty::Adt { path, .. } => table.get(d.path_of(*path)).is_some_and(|sig| sig.record),
        _ => false,
    }) {
        return Ok(());
    }
    let mut walk = Walk {
        d,
        table,
        checking: true,
        env: None,
        node: d.node,
        ordinary: BTreeSet::new(),
        problem: None,
        seen: BTreeSet::new(),
    };
    walk.header();
    match &d.kind {
        D::Fn(f) | D::LogicFn(f) => {
            if let Some(b) = &f.body {
                walk.block(b);
            }
        }
        D::Static { init, .. } => walk.expr(init),
        _ => {}
    }
    let Some((node, message)) = walk.problem else {
        return Ok(());
    };
    let help =
        "Keep the record beside the value, or use a declaration that accepts types of any level.";
    Err(super::Unsupported {
        node,
        file: Some(d.file),
        construct: "a type argument".into(),
        internal: false,
        diagnostic: Some(super::SourceError {
            file: d.file,
            code: crate::codes::TYPE_LEVEL.0,
            message: super::SourceMessage::Text(message.into()),
            help: help.into(),
        }),
    })
}

/// Dictionary order and open associated types are known once interfaces
/// have been built. Number levels by the type binders in the telescope,
/// skipping the witnesses and the outputs fixed by the caller.
pub(super) fn bound_functions(env: &mut super::Env, decls: &[impl Borrow<t::TypedDecl>]) {
    use super::{Types, c};
    // Exact arguments and dictionary receivers become known here.
    // Propagate any further signature restrictions to callers before
    // numbering binders, including across forward references.
    loop {
        let mut changed = false;
        for d in decls {
            let d = d.borrow();
            let (type_params, has_body) = match &d.kind {
                D::LogicFn(f) => (&f.type_params, f.body.is_some()),
                D::Prop(p) => (&p.type_params, true),
                _ => continue,
            };
            let path = d.path_of(d.path);
            // A default implementation abstracts over the same type
            // arguments, in the same order, as its interface.
            if let Some(member) = env.members.get(path) {
                if has_body && let Some(iface) = env.interfaces.get(&member.r#trait) {
                    let slots = super::logic::default_slots(env, iface, &member.name);
                    if let Some(sig) = env.type_levels.get_mut(path) {
                        (sig.function_slots, sig.level_binders) = slots.into_iter().unzip();
                    }
                }
                continue;
            }
            if (d.lang.is_some() && !has_body) || type_params.is_empty() {
                continue;
            }
            let Some(sig) = env.type_levels.get(path) else {
                continue;
            };
            let mut marked: BTreeSet<_> = sig
                .params
                .iter()
                .filter(|(_, m)| *m)
                .map(|(n, _)| n.clone())
                .collect();
            let mut uses = Walk {
                d,
                table: &env.type_levels,
                env: Some(env),
                node: d.node,
                problem: None,
                checking: false,
                ordinary: BTreeSet::new(),
                seen: BTreeSet::new(),
            };
            uses.header();
            marked.retain(|x| !uses.ordinary.contains(x));
            for q in type_params {
                for (j, b) in q.bounds.iter().enumerate() {
                    let tr = d.path_of(b.r#trait);
                    // A dictionary's receiver must have the same sort as
                    // its interface's first argument.
                    if let Some(iface) = env.interfaces.get(tr)
                        && !env.adt_slots(&iface.name).contains(&0)
                    {
                        marked.remove(&q.name);
                    }
                    let index = q.bounds[..j]
                        .iter()
                        .filter(|a| a.r#trait == b.r#trait)
                        .count();
                    if let Some(t) = env.type_levels.get(tr) {
                        for n in &t.assocs {
                            if !b.bindings.iter().any(|(a, _)| a == n) {
                                let name = c::kernel::assoc_name(
                                    &q.name,
                                    &c::kernel::slot_trait(tr, index),
                                    n,
                                );
                                if env
                                    .runtime_params
                                    .get(path)
                                    .is_some_and(|ns| ns.contains(&q.name))
                                {
                                    marked.insert(c::kernel::model_name(&name));
                                }
                                marked.insert(name);
                            }
                        }
                    }
                }
            }
            // A proposition may be stated at a type that nothing stores,
            // such as `Rec`. Its model has the snapshot type's level.
            if matches!(d.kind, D::Prop(_))
                && let Some(runtime) = env.runtime_params.get(path)
            {
                let models: Vec<_> = (runtime.iter().filter(|x| marked.contains(*x)))
                    .map(|x| c::kernel::model_name(x))
                    .collect();
                marked.extend(models);
            }
            let has_slots = !sig.function_slots.is_empty();
            if sig.params.iter().any(|(n, m)| *m && !marked.contains(n)) {
                for (n, m) in &mut env.type_levels.get_mut(path).unwrap().params {
                    *m &= marked.contains(n);
                }
                changed = true;
            }
            if marked.is_empty() && !has_slots {
                continue;
            }
            let Ok(vars) = Types::new(env, d).generic_binders(d.node, type_params) else {
                continue;
            };
            let Some(sig) = env.type_levels.get_mut(path) else {
                continue;
            };
            (sig.function_slots, sig.level_binders) = vars
                .into_iter()
                .enumerate()
                .filter_map(|(i, (n, t))| {
                    (marked.contains(&n) && matches!(t, c::TmTree::Sort { .. })).then_some((i, n))
                })
                .unzip();
        }
        if !changed {
            break;
        }
    }
}

#[test]
fn cached_signatures_keep_fields_after_an_absent_record_path() {
    let signature = Signature {
        typed_record: true,
        ..Signature::default()
    };
    let bytes = postcard::to_allocvec(&signature).unwrap();
    assert_eq!(
        postcard::from_bytes::<Signature>(&bytes).unwrap(),
        signature
    );
}
