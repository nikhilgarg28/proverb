//! Whether two implementations of one trait could apply to one type
//! (`gen.impl.coherence`, `Kernel.Impl.overlaps`).
//!
//! Heads are compared as types are, after normalization: a pair of types of
//! the logic is apart only where nothing can make their forms and their terms
//! one. Where that isn't known, the implementations overlap.

use super::kernel::Kernel;
use super::lookup::declared;
use super::terms::{ShapeView, Terms, TmId, View, mk};
use super::{Form, Impl, Len, LogicalTy, Name, Ty, TyParam, ValueArg};
use proverb_store::terms::Store;
use std::cell::RefCell;

/// What is known of the parameters where two heads are one type
/// (`Kernel.Meet`).
#[derive(Default)]
struct Meet {
    /// Their most general types.
    types: Vec<(Name, Ty)>,
    /// The pairs of types of the logic that have to be one too.
    logical: Vec<(Ty, Ty)>,
}

/// What variables of terms stand for.
type Known = Vec<(TmId, TmId)>;

/// Two implementations of one trait could apply to one type: some types for
/// their parameters, with those of each renamed apart, make their heads one
/// type (`Kernel.Impl.overlaps`).
pub fn impls_overlap(k: &Kernel, st: &mut Store, i: &Impl, j: &Impl) -> bool {
    if i.r#trait != j.r#trait {
        return false;
    }
    let mut head = |i: &Impl| -> Vec<Ty> {
        let under = k.impls();
        let under = under.under(&i.type_params);
        (std::iter::once(&i.ty).chain(&i.args))
            .map(|t| under.norm_ty(st, t))
            .collect()
    };
    let (left, right) = (head(i), head(j));
    // A suffix of primes longer than any binder of `i`, so that no renamed
    // binder of `j` can meet one of `i`'s.
    let suffix = match i.type_params.iter().any(|q| q.name.ends_with('\'')) {
        true => {
            let lengths = i.type_params.iter().map(|q| q.name.chars().count());
            "'".repeat(lengths.max().unwrap_or(0) + 1)
        }
        false => "'".into(),
    };
    let right = apart(st, &j.type_params, &right, &suffix);
    let bare = |q: &TyParam, name: Name| TyParam {
        name,
        bounds: vec![],
        ..q.clone()
    };
    let params: Vec<TyParam> = (i.type_params.iter().map(|q| bare(q, q.name)))
        .chain((j.type_params.iter()).map(|q| bare(q, format!("{}{suffix}", q.name).into())))
        .collect();
    let vars: Vec<Name> = params.iter().map(|q| q.name).collect();
    let unifier = Unifier { st, vars: &vars };
    let mut s = Meet::default();
    unifier.tys(&mut s, &left, &right).is_some()
        && (s.logical.is_empty() || logical_meet(&k.scoped(params), st, &vars, s))
}

/// The types with the parameters, and the logical variables that stand for
/// them, renamed by `suffix` (`Kernel.Impl.renamed`).
fn apart(st: &mut Store, params: &[TyParam], ts: &[Ty], suffix: &str) -> Vec<Ty> {
    let ren: Vec<(Name, Ty)> = (params.iter())
        .map(|q| {
            let name = format!("{}{suffix}", q.name).into();
            (q.name, TyParam { name, ..q.clone() }.arg())
        })
        .collect();
    let mut terms = super::kernel::param_renaming(st, &ren);
    let found = RefCell::new(vec![]);
    for t in ts {
        t.any_term_var(st, &|x| {
            found.borrow_mut().push(x.to_string());
            false
        });
    }
    for x in found.into_inner() {
        if !terms.iter().any(|(y, _)| *y == x) {
            let renamed = mk::var(st, &format!("{x}{suffix}"));
            terms.push((x, renamed));
        }
    }
    ts.iter().map(|t| t.subst(st, &ren, &terms)).collect()
}

/// Whether the type parameter `x` stands in the type as a type, and not only
/// in a type of the logic, whose term may not depend on it: with
/// `ModelOf<S<T>> = Nat`, `T` can be `Tag<ModelOf<S<T>>>` (`Kernel.standsIn`).
fn stands_in(x: Name, t: &Ty) -> bool {
    let of = |arg: &Len| matches!(arg, Len::Param { name } if *name == x);
    let any = |ts: &[Ty]| ts.iter().any(|t| stands_in(x, t));
    match t {
        Ty::Param { name } => *name == x,
        Ty::Const { arg } => of(arg),
        Ty::Value { r#type, arg } => stands_in(x, r#type) || arg.param() == Some(x.as_str()),
        Ty::Ptr { target: t } | Ty::Static { target: t } | Ty::Slice { elem: t } => stands_in(x, t),
        Ty::Array { elem, len } => stands_in(x, elem) || of(len),
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            any(ts)
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            stands_in(x, ret) || any(params)
        }
        _ => false,
    }
}

struct Unifier<'a> {
    st: &'a Store,
    vars: &'a [Name],
}

impl Unifier<'_> {
    /// What makes two types equal, given `s`: a most general substitution of
    /// `vars` (first-order unification, with the occurs check), and the types
    /// of the logic that have to be one, which [`logical_meet`] compares. None
    /// where nothing does (`Kernel.unifyTy`).
    fn ty(&self, s: &mut Meet, a: &Ty, b: &Ty) -> Option<()> {
        let walk = |t: &Ty, s: &Meet| {
            let known = param(t).and_then(|x| s.types.iter().find(|e| e.0 == x));
            known.map_or(t, |e| &e.1).clone()
        };
        let (a, b) = (walk(a, s), walk(b, s));
        let free = |t: &Ty, s: &Meet| {
            param(t).filter(|x| self.vars.contains(x) && !s.types.iter().any(|e| e.0 == *x))
        };
        let one_kind = |t: &Ty, u: &Ty| {
            // a const argument is a number or a const parameter
            // (`gen.impl.const`)
            match t {
                Ty::Const { .. } => matches!(u, Ty::Const { .. }),
                Ty::Value { .. } => matches!(u, Ty::Value { .. }),
                _ => true,
            }
        };
        if let Some(x) = free(&a, s).filter(|_| one_kind(&a, &b)) {
            return self.bind(s, x, &a, &b);
        }
        if let Some(x) = free(&b, s).filter(|_| one_kind(&b, &a)) {
            return self.bind(s, x, &b, &a);
        }
        match (&a, &b) {
            (Ty::Ptr { target: p }, Ty::Ptr { target: t })
            | (Ty::Static { target: p }, Ty::Static { target: t })
            | (Ty::Slice { elem: p }, Ty::Slice { elem: t }) => self.ty(s, p, t),
            (Ty::Array { elem: p, len: n }, Ty::Array { elem: t, len: m }) => {
                let of = |n: &Len| Ty::Const { arg: n.clone() };
                self.ty(s, &of(n), &of(m))?;
                self.ty(s, p, t)
            }
            (Ty::Tuple { elems: ps, .. }, Ty::Tuple { elems: ts, .. }) => self.tys(s, ps, ts),
            // indices are disregarded: an implementation is selected by types
            // alone (`gen.impl.coherence`), its index constraints checked after
            (
                Ty::Named {
                    name: n, args: ps, ..
                },
                Ty::Named {
                    name: m, args: ts, ..
                },
            ) if n == m => self.tys(s, ps, ts),
            (
                Ty::FnPtr {
                    modes: ms,
                    params: ps,
                    ret: r,
                },
                Ty::FnPtr {
                    modes: ns,
                    params: ts,
                    ret: q,
                },
            )
            | (
                Ty::ExternFn {
                    modes: ms,
                    params: ps,
                    ret: r,
                },
                Ty::ExternFn {
                    modes: ns,
                    params: ts,
                    ret: q,
                },
            ) if ms == ns => {
                self.ty(s, r, q)?;
                self.tys(s, ps, ts)
            }
            // Only an associated type of a hidden type is left here. It is
            // compared as it is written, which is right as long as the body of
            // an `Any` is normalized without its binders in scope: with them,
            // a bound such as `S: Tr<Out = bool>` would give it a value.
            (
                Ty::Assoc {
                    r#trait: i,
                    name: n,
                    args: ps,
                    ..
                },
                Ty::Assoc {
                    r#trait: j,
                    name: m,
                    args: ts,
                    ..
                },
            ) if i == j && n == m => self.tys(s, ps, ts),
            // the names of the binders are no parameters, so they are one only
            // as they are written
            (
                Ty::Any {
                    binders: bs,
                    logicals: ls,
                    body: t,
                },
                Ty::Any {
                    binders: cs,
                    logicals: ms,
                    body: u,
                },
            ) => {
                if bs.len() != cs.len() || ls.len() != ms.len() {
                    return None;
                }
                for ((bs, marks), (cs, others)) in bs.iter().zip(cs) {
                    if marks != others || bs.len() != cs.len() {
                        return None;
                    }
                    for (b, c) in bs.iter().zip(cs) {
                        let names = |b: &super::AnyBound| -> Vec<Name> {
                            b.2.iter().map(|(n, _)| *n).collect()
                        };
                        if b.0 != c.0 || b.1.len() != c.1.len() || names(b) != names(c) {
                            return None;
                        }
                        (b.types().zip(c.types())).try_for_each(|(t, u)| self.ty(s, t, u))?;
                    }
                }
                self.ty(s, t, u)
            }
            (Ty::Logical { .. }, Ty::Logical { .. }) => {
                let pair = (a, b);
                if pair.0 != pair.1 && !s.logical.contains(&pair) {
                    s.logical.push(pair);
                }
                Some(())
            }
            _ => (a == b).then_some(()),
        }
    }

    /// The parameter `x`, which is `p` as a type and not known yet, is `t`.
    fn bind(&self, s: &mut Meet, x: Name, p: &Ty, t: &Ty) -> Option<()> {
        if t == p {
            return Some(());
        }
        let t = t.subst_types(&s.types);
        if stands_in(x, &t) {
            return None;
        }
        // only the term of a type of the logic can say more
        if t.any_name(self.st, &|y| y.starts_with(x.as_str())) {
            return Some(());
        }
        let one = [(x, t.clone())];
        for e in &mut s.types {
            e.1 = e.1.subst_types(&one);
        }
        s.types.push((x, t));
        Some(())
    }

    fn tys(&self, s: &mut Meet, ps: &[Ty], ts: &[Ty]) -> Option<()> {
        if ps.len() != ts.len() {
            return None;
        }
        (ps.iter().zip(ts)).try_for_each(|(p, t)| self.ty(s, p, t))
    }

    /// What makes the normal forms of two types of the logic one, as they are
    /// compared. Nothing is known of `Snap` and `ModelOf` of a type parameter
    /// or of an associated type: such a form can be any
    /// (`Kernel.unifyForms`).
    fn form(&self, s: &mut Meet, f: &Form, g: &Form) -> Option<()> {
        let any = |t: &Ty| matches!(t, Ty::Param { .. } | Ty::Assoc { .. });
        let open = |f: &Form| match f {
            Form::Snap { ty } | Form::Model { ty } | Form::Itself { ty } => any(ty),
            Form::Plain | Form::Parts { .. } => false,
        };
        if open(f) || open(g) {
            return Some(());
        }
        match (f, g) {
            (Form::Snap { ty: p }, Form::Snap { ty: t })
            | (Form::Model { ty: p }, Form::Model { ty: t })
            | (Form::Itself { ty: p }, Form::Itself { ty: t }) => self.ty(s, p, t),
            (Form::Parts { forms: fs }, Form::Parts { forms: gs }) if fs.len() == gs.len() => {
                (fs.iter().zip(gs)).try_for_each(|(f, g)| self.form(s, f, g))
            }
            _ => (f == g).then_some(()),
        }
    }
}

/// The parameter that a type or a const argument is.
fn param(t: &Ty) -> Option<Name> {
    match t {
        Ty::Param { name }
        | Ty::Const {
            arg: Len::Param { name },
        } => Some(*name),
        Ty::Value { arg, .. } => match &**arg {
            ValueArg::Param { name } => Some(*name),
            ValueArg::Data { .. } | ValueArg::Named { .. } => None,
        },
        _ => None,
    }
}

/// The types of the logic that `s` lists can be one, pair by pair and all
/// together (`Kernel.logicalMeet`). A pair is compared at the types that `s`
/// gives the parameters, normalized; comparing it can fix more of them, which
/// is done until nothing is new. Where nothing shows that two can't be one,
/// they can.
fn logical_meet(k: &Kernel, st: &mut Store, vars: &[Name], mut s: Meet) -> bool {
    loop {
        let mut at = |t: &Ty| k.impls().at_types(st, &s.types, t);
        let pairs: Vec<(Ty, Ty)> = s.logical.iter().map(|(a, b)| (at(a), at(b))).collect();
        let before = (s.types.len(), s.logical.len());
        let unifier = Unifier { st, vars };
        let mut terms = vec![];
        for pair in &pairs {
            let (Ty::Logical { ty: a, form: f }, Ty::Logical { ty: b, form: g }) = pair else {
                continue;
            };
            if unifier.form(&mut s, f, g).is_none() {
                return false;
            }
            terms.push((a, b));
        }
        if (s.types.len(), s.logical.len()) != before {
            continue;
        }
        let mut known = vec![];
        let k = k.scoped(vec![]);
        return terms.into_iter().all(|(a, b)| {
            let (a, b) = (super::exact::as_term(st, a), super::exact::as_term(st, b));
            a.zip(b)
                .is_none_or(|(a, b)| terms_meet(&k, st, &mut known, a, b).is_some())
        });
    }
}

/// Whether two terms can be one, given what their variables stand for: none
/// where they can't be (`Kernel.termsMeet`). Types of different type
/// constructors never are, nor are two terms without variables that the kernel
/// doesn't convert. Of a function applied, a match and the like nothing is
/// said.
fn terms_meet(k: &Kernel, st: &mut Store, known: &mut Known, a: TmId, b: TmId) -> Option<()> {
    let (a, b) = (plain(st, a), plain(st, b));
    if a == b {
        return Some(());
    }
    let closed = |t: TmId| !st.info(t.0).has_var() && st.info(t.0).loose() == 0;
    if closed(a) && closed(b) {
        return (!differ(k, st, a, b)).then_some(());
    }
    match (st.tm_view(a), st.tm_view(b)) {
        (View::Var { .. }, _) => variable(k, st, known, a, b),
        (_, View::Var { .. }) => variable(k, st, known, b, a),
        (
            View::Pi { domain, body },
            View::Pi {
                domain: domain_b,
                body: body_b,
            },
        ) => {
            terms_meet(k, st, known, domain, domain_b)?;
            terms_meet(k, st, known, body, body_b)
        }
        (View::Nat { .. }, View::Nat { .. }) => None,
        _ => {
            let (Some((n, xs)), Some((m, ys))) = (former(k, st, a), former(k, st, b)) else {
                return Some(());
            };
            if n != m {
                return None;
            }
            (xs.into_iter().zip(ys)).try_for_each(|(a, b)| terms_meet(k, st, known, a, b))
        }
    }
}

/// The variable `x` is `t`.
fn variable(k: &Kernel, st: &mut Store, known: &mut Known, x: TmId, t: TmId) -> Option<()> {
    let Some(at) = known.iter().position(|e| e.0 == x) else {
        known.push((x, t));
        return Some(());
    };
    if known[at].1 == x {
        return Some(());
    }
    // which of two variables is known is looked up once
    let known_as = known.swap_remove(at);
    let met = terms_meet(k, st, known, known_as.1, t);
    known.push(known_as);
    met
}

/// A scalar's snapshot type is its type.
fn plain(st: &Store, mut t: TmId) -> TmId {
    while let View::ShapeTy { s } = st.tm_view(t) {
        match st.shape_view(s) {
            ShapeView::Scalar { r#type } | ShapeView::Proof { prop: r#type } => t = r#type,
            _ => break,
        }
    }
    t
}

/// The type constructor a type is made by, and what it is applied to.
fn former(k: &Kernel, st: &Store, t: TmId) -> Option<(String, Vec<TmId>)> {
    const BUILT_IN: [&str; 11] = [
        "Nat", "Int", "Bool", "PUnit", "True", "False", "And", "Or", "Eq", "Nat.le", "PSigma",
    ];
    match st.tm_view(t) {
        View::Sort { .. } => return Some(("Sort".into(), vec![])),
        View::Pi { .. } => return Some(("->".into(), vec![])),
        View::ShapeTy { s } => {
            let ShapeView::Named { name, args } = st.shape_view(s) else {
                return None;
            };
            let name = super::snaps::type_name(st.name(name));
            return Some((name, st.tms_items(args)));
        }
        _ => {}
    }
    let (f, args) = mk::spine(st, t);
    let name = mk::as_const(st, f)?;
    (BUILT_IN.contains(&name) || declared(&k.program().inductives, name).is_some())
        .then(|| (name.to_string(), args.into_iter().collect()))
}

/// The kernel takes both types, which have no variables, and doesn't convert
/// one to the other (`Kernel.differ`).
fn differ(k: &Kernel, st: &mut Store, a: TmId, b: TmId) -> bool {
    let mut one = |a, b| {
        let ty = |r#type| LogicalTy::Ty { r#type };
        k.convertible(st, &[], &ty(a), &ty(b)).is_ok()
    };
    !one(a, b) && one(a, a) && one(b, b)
}
