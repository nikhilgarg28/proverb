//! Types that contain themselves in a way proofs cannot follow, which have
//! no snapshot type (`types.snapshot.recursive`): what keeps each from
//! having one, and the errors for a proposition about a value of one (P0291).
//!
//! Whether a type has a snapshot type is decided where it is declared
//! (`snaps`). Here a type that has none is only explained, so a cause that
//! this misses leaves the general message that such facts have no support.

use super::visit::Visit;
use super::{BTreeMap, BTreeSet, Env, R, SourceError, SourceMessage, Unsupported, c, holes, t};
use c::{ShapeTree, TmTree};
use proverb_work::graph::components;

/// A type without a snapshot type, by what its declaration says.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct NoSnapshot {
    /// The type that contains itself: this one, or one that it holds.
    of: String,
    /// What keeps it from having a snapshot type.
    why: String,
}

/// The fields of a struct, enum or union, a payload's by its
/// variant's name.
fn fields(d: &t::TypedDecl) -> Vec<(&str, t::TyId)> {
    match &d.kind {
        t::DeclKind::Struct(s) => s.fields.iter().map(|f| (f.name.as_str(), f.ty)).collect(),
        t::DeclKind::Enum(e) => (e.variants.iter())
            .flat_map(|(v, fs)| fs.iter().map(move |f| (v.as_str(), f.ty)))
            .collect(),
        _ => vec![],
    }
}

/// A declaration's name without its module.
fn short(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or(path)
}

/// Whether a value of `ty` has no value in proofs: a function, or what holds
/// a type that has no snapshot type.
pub(super) fn has_no_value(env: &Env, d: &t::TypedDecl, ty: t::TyId) -> bool {
    let any = |tys: &[t::TyId]| tys.iter().any(|u| has_no_value(env, d, *u));
    match d.ty(ty) {
        t::Ty::FnPtr { .. } | t::Ty::Arrow { .. } => true,
        t::Ty::Adt { path, args, .. } => env.unnamed.contains_key(d.path_of(*path)) || any(args),
        t::Ty::Tuple(parts) | t::Ty::Dependent { parts, .. } => any(parts),
        t::Ty::Array { elem: u, .. } | t::Ty::Slice(u) | t::Ty::Static(u) | t::Ty::Snap(u) => {
            any(&[*u])
        }
        _ => false,
    }
}

/// Whether a value of the type `ty` holds, or is about, one of a declaration
/// that `is` takes. What a pointer points at does not count.
fn mentions(d: &t::TypedDecl, ty: t::TyId, is: &dyn Fn(&str) -> bool) -> bool {
    let any = |tys: &[t::TyId]| tys.iter().any(|u| mentions(d, *u, is));
    match d.ty(ty) {
        t::Ty::Adt { path, args, .. } => is(d.path_of(*path)) || any(args),
        t::Ty::Tuple(parts) | t::Ty::Dependent { parts, .. } => any(parts),
        t::Ty::Array { elem: u, .. } | t::Ty::Slice(u) | t::Ty::Static(u) | t::Ty::Snap(u) => {
            any(&[*u])
        }
        t::Ty::Assoc { args, .. } => any(args),
        t::Ty::FnPtr { params, ret, .. } => any(params) || any(&[*ret]),
        t::Ty::Arrow { param, ret } => any(&[*param, *ret]),
        _ => false,
    }
}

/// Whether the proposition or term `e` has a part whose type mentions a
/// declaration that `is` takes: a value of one, or a place that holds it.
fn is_about(d: &t::TypedDecl, e: &t::Expr, is: &dyn Fn(&str) -> bool) -> bool {
    let mut walk = About {
        d,
        is,
        found: false,
        seen: BTreeSet::new(),
    };
    walk.expr(e);
    walk.found
}

/// Whether a logical struct has a proof about a value in its own group.
pub(super) fn proof_about(d: &t::TypedDecl, member: &dyn Fn(&str) -> bool) -> bool {
    fields(d)
        .into_iter()
        .any(|(_, ty)| matches!(d.ty(ty), t::Ty::Proof(p) if is_about(d, d.term(*p), member)))
}

/// The variables that the proposition `e` names.
fn locals(d: &t::TypedDecl, e: &t::Expr) -> BTreeSet<u32> {
    struct Locals<'a>(&'a t::TypedDecl, BTreeSet<u32>);
    impl<'a> Visit<'a> for Locals<'a> {
        fn tree(&self) -> &'a t::TypedDecl {
            self.0
        }
        fn ty(&mut self, _: t::TyId) {}
        fn call(&mut self, callee: &'a t::Callee) {
            self.exprs(&callee.logical);
        }
        fn unread(&mut self) {}
        fn local(&mut self, x: t::LocalId) {
            self.1.insert(x.0);
        }
    }
    let mut walk = Locals(d, BTreeSet::new());
    walk.expr(e);
    walk.1
}

/// Whether the proposition `prop` of a field of the struct `d` names another
/// field, one that holds the declaration `about`.
fn names_field_of(d: &t::TypedDecl, prop: &t::Expr, about: &str) -> bool {
    let t::DeclKind::Struct(s) = &d.kind else {
        return false;
    };
    let named = locals(d, prop);
    // the variables of the fields come after those of the indices
    (s.indices.len() as u32..)
        .zip(&s.fields)
        .any(|(x, f)| named.contains(&x) && mentions(d, f.ty, &|q| q == about))
}

struct About<'a, 'f> {
    d: &'a t::TypedDecl,
    is: &'f dyn Fn(&str) -> bool,
    found: bool,
    seen: BTreeSet<u32>,
}

impl<'a> Visit<'a> for About<'a, '_> {
    fn tree(&self) -> &'a t::TypedDecl {
        self.d
    }

    fn ty(&mut self, ty: t::TyId) {
        if self.found || !self.seen.insert(ty.0) {
            return;
        }
        match self.d.ty(ty) {
            t::Ty::Proof(p) => self.expr(self.d.term(*p)),
            _ => self.found = mentions(self.d, ty, self.is),
        }
    }

    // The types a call is made at are not values: the size of a type is no
    // fact about a value of it.
    fn call(&mut self, callee: &'a t::Callee) {
        self.exprs(&callee.logical);
        self.exprs(callee.agree.iter().map(|a| &a.term));
    }

    fn unread(&mut self) {}
}

/// Each of `left`, the types that got no snapshot type, with those
/// that it contains, or has a proof about, and that do the same to it, itself
/// among them.
pub(super) fn groups(left: &[&t::TypedDecl]) -> BTreeMap<String, BTreeSet<String>> {
    let paths: Vec<&str> = left.iter().map(|d| d.path_of(d.path)).collect();
    let uses: Vec<Vec<usize>> = (left.iter())
        .map(|d| {
            let held = |p: &str| {
                fields(d).iter().any(|(_, ty)| match d.ty(*ty) {
                    t::Ty::Proof(prop) => is_about(d, d.term(*prop), &|q| q == p),
                    _ => mentions(d, *ty, &|q| q == p),
                })
            };
            (0..paths.len()).filter(|&i| held(paths[i])).collect()
        })
        .collect();
    let mut out = BTreeMap::new();
    components(&uses, |group| {
        let names: BTreeSet<String> = group.iter().map(|&i| paths[i].to_string()).collect();
        for &i in group {
            out.insert(paths[i].to_string(), names.clone());
        }
    });
    out
}

/// Of `left`, the run-time types that got no snapshot type, those that
/// contain themselves in a way proofs cannot follow, and those that hold one
/// of them, or of those that `env` has already, by path. `env.unnamed` has the
/// group of each.
pub(super) fn explain(env: &Env, left: &[&t::TypedDecl]) -> BTreeMap<String, NoSnapshot> {
    let mut out = BTreeMap::new();
    let holds = |d: &t::TypedDecl, is: &dyn Fn(&str) -> bool| {
        fields(d).iter().any(|(_, ty)| mentions(d, *ty, is))
    };
    for d in left {
        let me = d.path_of(d.path);
        let mut fields = fields(d).into_iter();
        if let Some(why) = fields.find_map(|(f, ty)| in_type(env, d, me, f, ty, true)) {
            let of = short(me).to_string();
            out.insert(me.to_string(), NoSnapshot { of, why });
        }
    }
    loop {
        let more = left.iter().find_map(|d| {
            let me = d.path_of(d.path);
            let (_, held) = (!out.contains_key(me)).then(|| {
                let known = out.iter().chain(&env.no_snapshot);
                known
                    .filter(|(held, _)| holds(d, &|p| p == *held))
                    .min_by_key(|(held, _)| *held)
            })??;
            Some((me.to_string(), held.clone()))
        });
        let Some((me, held)) = more else {
            return out;
        };
        out.insert(me, held);
    }
}

/// Why the field `f` of the type `me`, which `d` declares, does not hold a
/// type of its group where its type has the part `ty`; `whole` where that is
/// all of its type.
fn in_type(
    env: &Env,
    d: &t::TypedDecl,
    me: &str,
    f: &str,
    ty: t::TyId,
    whole: bool,
) -> Option<String> {
    let group = &env.unnamed[me];
    let itself = |p: &str| group.contains(p);
    // the type itself first
    let (named, held) = match mentions(d, ty, &|p| p == me) {
        true => (me, "it".to_string()),
        false => {
            let other = group.iter().find(|q| mentions(d, ty, &|p| p == **q))?;
            (other.as_str(), format!("`{}`", short(other)))
        }
    };
    let what = |what: &str| {
        Some(match whole && named == me {
            true => format!("its field `{f}` is {what}"),
            false => format!("its field `{f}` holds {held} in {what}"),
        })
    };
    match d.ty(ty) {
        t::Ty::Array { .. } => what("an array"),
        t::Ty::Slice(_) => what("a slice"),
        t::Ty::FnPtr { .. } | t::Ty::Arrow { .. } => what("a function"),
        t::Ty::Static(u) | t::Ty::Snap(u) => in_type(env, d, me, f, *u, whole),
        t::Ty::Tuple(parts) | t::Ty::Dependent { parts, .. } => {
            (parts.iter()).find_map(|u| in_type(env, d, me, f, *u, false))
        }
        t::Ty::Adt { path, args, .. } if itself(d.path_of(*path)) => {
            let own = match &d.kind {
                t::DeclKind::Struct(s) => &s.type_params,
                t::DeclKind::Enum(e) => &e.type_params,
                _ => return None,
            };
            let same = |(u, q): (&t::TyId, &t::TyParam)| match d.ty(*u) {
                t::Ty::Param(a) => *a == q.name,
                t::Ty::Const(_) => q.r#const,
                _ => false,
            };
            let uniform = args.len() == own.len() && args.iter().zip(own).all(same);
            (!uniform).then(|| match named == me {
                true => format!("its field `{f}` holds it at other type arguments"),
                false => format!("its field `{f}` names {held} at other arguments"),
            })
        }
        t::Ty::Adt { path, args, .. } => {
            if let Some(why) = args.iter().find_map(|u| in_type(env, d, me, f, *u, false)) {
                return Some(why);
            }
            let path = d.path_of(*path);
            let name = env.bound.get(path).map_or(path, |b| b.as_str());
            let (types, _) = env.core_params(name)?;
            (args.iter().zip(types))
                .filter(|(u, _)| mentions(d, **u, &itself))
                .find_map(|(_, q)| in_container(env, name, &q.name, &mut BTreeSet::new()))
        }
        _ => None,
    }
}

/// Why the declaration `name` does not hold what the variable `x` of its
/// snapshot type stands for.
fn in_container(
    env: &Env,
    name: &str,
    x: &str,
    seen: &mut BTreeSet<(String, String)>,
) -> Option<String> {
    if !seen.insert((name.to_string(), x.to_string())) {
        return None;
    }
    let has = |s: &ShapeTree| s.any_var(&|y| y == x);
    let snap = env.snap_shapes.get(name)?;
    let holder = short(name);
    for (_, payload) in &snap.variants {
        let ShapeTree::Record { fields, .. } = payload else {
            continue;
        };
        for (j, (f, s)) in fields.iter().enumerate() {
            if let ShapeTree::Proof { prop } = s {
                // a mention of a field before it is that field's bound
                // variable (`types.logical.snapshot`)
                let about = (fields[..j].iter().rev().enumerate())
                    .find(|(k, (_, s))| has(s) && names_bound(prop, *k as u32));
                if let Some((_, (g, _))) = about {
                    return Some(format!("`{holder}` has a proof about its `{g}`"));
                }
                if has(s) {
                    return Some(format!("`{holder}` has a proof about its `{x}`"));
                }
            } else if has(s) {
                match in_shape(env, s, x, seen) {
                    Ok(()) => {}
                    Err(Stop::At(what)) => {
                        return Some(format!("`{holder}` keeps it in {what}, its `{f}`"));
                    }
                    Err(Stop::Within(why)) => return Some(why),
                }
            }
        }
    }
    None
}

/// Whether `prop` names the bound variable `k` of what is around it.
fn names_bound(prop: &TmTree, k: u32) -> bool {
    let found = std::cell::Cell::new(false);
    holes::map_free(prop, 0, &|i, _| {
        found.set(found.get() || i == k);
        TmTree::Bound { i }
    });
    found.get()
}

/// Why a shape does not hold a variable.
enum Stop {
    /// What the shape has the variable in.
    At(&'static str),
    /// Why a declaration that takes it does not hold it.
    Within(String),
}

const OTHER: Stop = Stop::At("a type that proofs cannot follow");

/// Why the shape `s` does not hold `x`, if it does not.
fn in_shape(
    env: &Env,
    s: &ShapeTree,
    x: &str,
    seen: &mut BTreeSet<(String, String)>,
) -> Result<(), Stop> {
    match s {
        ShapeTree::Record { fields, .. } => {
            (fields.iter()).try_for_each(|(_, s)| in_shape(env, s, x, seen))
        }
        ShapeTree::Named { name, args } => {
            let snap = env.snap_shapes.get(name).ok_or(OTHER)?;
            for (a, y) in args.iter().zip(&snap.params) {
                if a.any_var(&|z| z == x) {
                    in_term(env, a, x, seen)?;
                    if let Some(why) = in_container(env, name, y, seen) {
                        return Err(Stop::Within(why));
                    }
                }
            }
            Ok(())
        }
        ShapeTree::Scalar { r#type } => in_term(env, r#type, x, seen),
        ShapeTree::Proof { .. } => Err(Stop::At("a proof")),
    }
}

/// The same of a value of the logical type `ty`.
fn in_term(
    env: &Env,
    ty: &TmTree,
    x: &str,
    seen: &mut BTreeSet<(String, String)>,
) -> Result<(), Stop> {
    if !ty.any_var(&|z| z == x) {
        return Ok(());
    }
    match ty {
        TmTree::Var { .. } => Ok(()),
        TmTree::ShapeTy { s } => in_shape(env, s, x, seen),
        // Which parameters a logical type holds is a rule of its own
        // (`types.logical.recursive.nested`); a pair here is an array's list
        // with the proof of its length.
        TmTree::App { .. } => {
            let mut head = ty;
            let mut args = vec![];
            while let TmTree::App { f, a } = head {
                args.push(&**a);
                head = f;
            }
            match head {
                TmTree::Const { name, .. } if name != "PSigma" => {
                    (args.into_iter()).try_for_each(|a| in_term(env, a, x, seen))
                }
                TmTree::Const { .. } => Err(Stop::At("an array")),
                _ => Err(OTHER),
            }
        }
        TmTree::Pi { .. } => Err(Stop::At("a function")),
        _ => Err(OTHER),
    }
}

fn error(d: &t::TypedDecl, node: t::NodeId, message: String, help: String) -> Unsupported {
    let code = match &d.kind {
        // `types.logical.recursive.contents`, where the type declared is one
        t::DeclKind::Struct(t::StructDecl { logical: true, .. })
        | t::DeclKind::Enum(t::EnumDecl { logical: true, .. }) => crate::codes::RECURSIVE_PROP,
        _ => crate::codes::NO_SNAPSHOT,
    };
    Unsupported {
        node,
        construct: "a fact about a type that proofs cannot follow".into(),
        diagnostic: Some(SourceError {
            file: d.file,
            code: code.0,
            message: SourceMessage::Text(message.into()),
            help,
        }),
        internal: false,
        file: None,
    }
}

impl Env {
    /// An error where the type `ty` states a fact about a value of a type that
    /// has no snapshot type (`types.snapshot.recursive`): it is a proof, or a
    /// tuple with one.
    pub(super) fn sees(&self, d: &t::TypedDecl, ty: t::TyId) -> R<()> {
        if self.no_snapshot.is_empty() {
            return Ok(());
        }
        match d.ty(ty) {
            t::Ty::Proof(p) => {
                let prop = d.term(*p);
                self.no_value(d, prop.node, |is| is_about(d, prop, is))
            }
            t::Ty::Tuple(parts) | t::Ty::Dependent { parts, .. } => {
                parts.iter().try_for_each(|u| self.sees(d, *u))
            }
            _ => Ok(()),
        }
    }

    /// The error at `node` where `about` is of a type without a snapshot type.
    fn no_value(
        &self,
        d: &t::TypedDecl,
        node: t::NodeId,
        about: impl Fn(&dyn Fn(&str) -> bool) -> bool,
    ) -> R<()> {
        let Some((_, NoSnapshot { of, why })) =
            (self.no_snapshot.iter()).find(|(path, _)| about(&|q| q == *path))
        else {
            return Ok(());
        };
        Err(error(
            d,
            node,
            format!("`{of}` has no value in proofs, because {why}"),
            format!(
                "State the fact about a part of the value that does not contain `{of}`, or hold `{of}` in a container that proofs can follow, such as `Box`, `Option` or `Vec`."
            ),
        ))
    }

    /// The same of what the declaration `d` writes outside its body.
    pub(super) fn sees_declared(&self, d: &t::TypedDecl) -> R<()> {
        if self.no_snapshot.is_empty() && self.unnamed.is_empty() {
            return Ok(());
        }
        match &d.kind {
            t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f) => {
                let params = f.params.iter().map(|p| f.locals[p.local.0 as usize].ty);
                let types: Vec<t::TyId> = params.chain([f.ret]).collect();
                if matches!(d.kind, t::DeclKind::LogicFn(_)) {
                    // a value in logic is a snapshot
                    (types.iter())
                        .try_for_each(|ty| self.no_value(d, d.node, |is| mentions(d, *ty, is)))?;
                }
                let entries = f.needs.iter().map(|n| n.ty);
                let entries = entries.chain(f.gives.iter().map(|g| g.ty));
                (types.into_iter().chain(entries)).try_for_each(|ty| self.sees(d, ty))
            }
            t::DeclKind::Struct(_) | t::DeclKind::Enum(_) => {
                let me = d.path_of(d.path);
                for (f, ty) in fields(d) {
                    let t::Ty::Proof(p) = d.ty(ty) else {
                        continue;
                    };
                    let prop = d.term(*p);
                    // `types.snapshot.recursive.proof`,
                    // `types.logical.recursive.contents`
                    let group = self.unnamed.get(me);
                    let about = (group.into_iter().flatten())
                        .find(|m| is_about(d, prop, &|q| q == m.as_str()));
                    if let Some(about) = about {
                        let own = about == me || names_field_of(d, prop, about);
                        let me = short(me);
                        return Err(error(
                            d,
                            prop.node,
                            match own {
                                true => format!("`{f}` is about parts that contain `{me}` itself"),
                                false => {
                                    let about = short(about);
                                    format!("`{f}` is about `{about}`, which contains `{me}`")
                                }
                            },
                            format!(
                                "State this in a logic fn over `{me}` without the field, and keep a `{me}` and the proof together in another struct."
                            ),
                        ));
                    }
                    self.sees(d, ty)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}
