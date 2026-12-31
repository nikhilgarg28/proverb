//! Which snapshot types the structural model of a run-time type takes.
//!
//! The logic knows a type argument `T` by its snapshot type and by its model
//! type. The model of `enum Option<T> { None, Some(T) }` holds the model of
//! a `T`, so it takes `T`'s model type alone, and the model of an
//! `Option<usize>` is a value of the logical type `Option<Nat>`
//! (`types.logical.model.structural`). A field `Snap<T>` keeps the snapshot
//! in the model, which then takes `T`'s snapshot type too: at `usize` and at
//! `Nat` such models are of two types.
//!
//! This is read off the declared types before any type is lowered, since a
//! mention of a model gives it what it takes. It may say more than what is
//! used, never less: a form that is not read here is taken to use every
//! snapshot type. Were it to say less, the kernel would refuse the model,
//! whose field would name a variable that it does not bind.

use super::{BTreeMap, BTreeSet, t};

/// A run-time struct, enum or union.
struct Declared<'a> {
    path: &'a str,
    d: &'a t::TypedDecl,
    params: Vec<&'a str>,
    fields: Vec<t::TyId>,
}

impl<'a> Declared<'a> {
    fn of(d: &'a t::TypedDecl) -> Option<Declared<'a>> {
        let (params, fields): (_, Vec<&t::FieldDecl>) = match &d.kind {
            t::DeclKind::Struct(s) if !s.logical => (&s.type_params, s.fields.iter().collect()),
            t::DeclKind::Enum(e) if !e.logical => (
                &e.type_params,
                e.variants.iter().flat_map(|(_, fs)| fs).collect(),
            ),
            _ => return None,
        };
        Some(Declared {
            path: d.path_of(d.path),
            d,
            params: params.iter().map(|q| q.name.as_str()).collect(),
            fields: (fields.iter().map(|f| f.ty))
                // a proof field has no model
                .filter(|ty| !t::is_evidence(&d.tys, *ty))
                .collect(),
        })
    }
}

/// How a run-time type outside the declarations at hand is seen.
enum Seen {
    /// A logical type, a value of which is its own snapshot.
    Logical,
    /// By a model, which takes the snapshot types of these of its arguments.
    Model(Vec<usize>),
    /// By its snapshot, or in a way not known yet.
    Other,
}

impl super::Env {
    /// For each run-time type of `decls`, by its path, the type parameters
    /// whose snapshot types its structural model takes. The other types
    /// that they name are this environment's.
    pub(super) fn model_snapshots<'a>(
        &self,
        decls: &'a [impl std::borrow::Borrow<t::TypedDecl>],
    ) -> BTreeMap<&'a str, BTreeSet<&'a str>> {
        let mut types = vec![];
        let (mut own, mut logical) = (BTreeSet::new(), BTreeSet::new());
        for d in decls {
            let d = d.borrow();
            match &d.kind {
                t::DeclKind::Struct(t::StructDecl { logical: true, .. })
                | t::DeclKind::Enum(t::EnumDecl { logical: true, .. }) => {
                    logical.insert(d.path_of(d.path));
                }
                t::DeclKind::Impl(i) => {
                    if let Some(tr) = &i.r#trait
                        && d.path_of(tr.r#trait) == super::MODEL
                        && let t::Ty::Adt { path, .. } = d.ty(i.self_ty)
                    {
                        own.insert(d.path_of(*path));
                    }
                }
                _ => types.extend(Declared::of(d)),
            }
        }
        of(&types, &own, |path| {
            if logical.contains(path) || self.logical_adts.contains_key(path) {
                return Seen::Logical;
            }
            match self.models.get(path) {
                Some(m) => Seen::Model(m.snapshots.iter().copied().collect()),
                None => Seen::Other,
            }
        })
    }
}

/// The type parameters of each of `types` whose snapshot types its
/// structural model takes, by its path. The types are read together, from
/// nothing up. Those in `own` have a model of their own.
fn of<'a>(
    types: &[Declared<'a>],
    own: &BTreeSet<&str>,
    known: impl Fn(&str) -> Seen,
) -> BTreeMap<&'a str, BTreeSet<&'a str>> {
    let endless = endless(types);
    let mut taken: BTreeMap<&str, BTreeSet<&str>> =
        types.iter().map(|x| (x.path, BTreeSet::new())).collect();
    let params: BTreeMap<&str, &[&str]> = types.iter().map(|x| (x.path, &x.params[..])).collect();
    loop {
        let mut changed = false;
        for x in types {
            let mut walk = Walk {
                d: x.d,
                found: BTreeSet::new(),
                seen_as: |path: &str| match params.get(path) {
                    // one that contains itself has no model, so its
                    // snapshot is held
                    Some(_) if endless.contains(path) || own.contains(path) => Seen::Other,
                    Some(params) => Seen::Model(
                        (0..params.len())
                            .filter(|&i| taken[path].contains(params[i]))
                            .collect(),
                    ),
                    None => known(path),
                },
            };
            x.fields.iter().for_each(|ty| walk.model(*ty));
            let found = walk.found;
            let before = taken.get_mut(x.path).expect("each type is listed");
            if found.len() > before.len() {
                *before = found;
                changed = true;
            }
        }
        if !changed {
            return taken;
        }
    }
}

/// Those of `types` that contain themselves, which have no structural model.
fn endless<'a>(types: &[Declared<'a>]) -> BTreeSet<&'a str> {
    let index: BTreeMap<&str, usize> = (types.iter().enumerate())
        .map(|(i, x)| (x.path, i))
        .collect();
    let edges: Vec<Vec<usize>> = types
        .iter()
        .map(|x| {
            let mut held = BTreeSet::new();
            x.fields.iter().for_each(|ty| holds(x.d, *ty, &mut held));
            held.iter().filter_map(|p| index.get(p).copied()).collect()
        })
        .collect();
    let mut out = BTreeSet::new();
    proverb_work::graph::components(&edges, |group| {
        if group.len() > 1 || edges[group[0]].contains(&group[0]) {
            out.extend(group.iter().map(|&i| types[i].path));
        }
    });
    out
}

/// The structs and enums that `ty` names, but for those behind a pointer,
/// which the logic does not see.
fn holds<'a>(d: &'a t::TypedDecl, ty: t::TyId, out: &mut BTreeSet<&'a str>) {
    match d.ty(ty) {
        t::Ty::Tuple(parts) | t::Ty::Dependent { parts, .. } => {
            parts.iter().for_each(|u| holds(d, *u, out));
        }
        t::Ty::Array { elem: u, .. } | t::Ty::Slice(u) | t::Ty::Static(u) | t::Ty::Snap(u) => {
            holds(d, *u, out)
        }
        t::Ty::Adt { path, args, .. } => {
            out.insert(d.path_of(*path));
            args.iter().for_each(|u| holds(d, *u, out));
        }
        t::Ty::Assoc { args, .. } => args.iter().for_each(|u| holds(d, *u, out)),
        t::Ty::Arrow { param, ret } => [param, ret].into_iter().for_each(|u| holds(d, *u, out)),
        _ => {}
    }
}

struct Walk<'a, F> {
    d: &'a t::TypedDecl,
    /// The type parameters whose snapshot types were found.
    found: BTreeSet<&'a str>,
    seen_as: F,
}

impl<'a, F: Fn(&str) -> Seen> Walk<'a, F> {
    /// Reads the model type of `ty`, as `Types::model_type` writes it.
    fn model(&mut self, ty: t::TyId) {
        match self.d.ty(ty) {
            t::Ty::Param(_) | t::Ty::Ptr(_) => {}
            t::Ty::Tuple(parts) => parts.iter().for_each(|u| self.model(*u)),
            t::Ty::Array { elem: u, .. } | t::Ty::Slice(u) | t::Ty::Static(u) => self.model(*u),
            t::Ty::Arrow { param, ret } => [param, ret].into_iter().for_each(|u| self.model(*u)),
            t::Ty::Assoc { r#trait, args, .. } if self.d.path_of(*r#trait) == super::MODEL => {
                args.iter().for_each(|u| self.model(*u));
            }
            t::Ty::Adt { path, args, .. } => {
                let snapshots = match (self.seen_as)(self.d.path_of(*path)) {
                    Seen::Logical => vec![],
                    Seen::Model(taken) => taken,
                    Seen::Other => (0..args.len()).collect(),
                };
                for (i, u) in args.iter().enumerate() {
                    self.model(*u);
                    if snapshots.contains(&i) {
                        self.snapshot(*u);
                    }
                }
            }
            _ => self.snapshot(ty),
        }
    }

    /// Takes the snapshot type of every type parameter that `ty` names.
    fn snapshot(&mut self, ty: t::TyId) {
        match self.d.ty(ty) {
            t::Ty::Any { body, binders } => {
                self.snapshot(*body);
                for b in binders {
                    for r in &b.bounds {
                        for t in &r.args {
                            self.snapshot(*t);
                        }
                    }
                }
            }
            t::Ty::Bound { .. } => {}
            t::Ty::Param(a) => {
                self.found.insert(a);
            }
            // the logic has one type of pointers, whatever they point at
            // (`core.check.snapshot.ptr`)
            t::Ty::Ptr(_) => {}
            t::Ty::Tuple(parts) | t::Ty::Dependent { parts, .. } => {
                parts.iter().for_each(|u| self.snapshot(*u));
            }
            t::Ty::Array { elem: u, .. } | t::Ty::Slice(u) | t::Ty::Static(u) | t::Ty::Snap(u) => {
                self.snapshot(*u)
            }
            t::Ty::Arrow { param, ret } => {
                [param, ret].into_iter().for_each(|u| self.snapshot(*u));
            }
            t::Ty::Adt { args, .. } | t::Ty::Assoc { args, .. } => {
                args.iter().for_each(|u| self.snapshot(*u));
            }
            t::Ty::FnPtr { params, ret, .. } | t::Ty::ExternFn { params, ret, .. } => {
                params.iter().chain([ret]).for_each(|u| self.snapshot(*u));
            }
            t::Ty::Int(_)
            | t::Ty::Bool
            | t::Ty::Char
            | t::Ty::Float { .. }
            | t::Ty::Str
            | t::Ty::Never
            | t::Ty::Const(_)
            | t::Ty::Closure(_)
            | t::Ty::Nat
            | t::Ty::IntLogic
            | t::Ty::Prop
            | t::Ty::Proof(_)
            | t::Ty::Infer => {}
        }
    }
}
