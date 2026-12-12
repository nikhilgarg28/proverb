//! One instantiated outer layer of a logic fn (`logic.unfold.application`):
//! the right side of the equation `unfold!(f(args))` states.
//!
//! The definition's value at the call's arguments is reduced by beta, let
//! and match reduction at its head only: a `match` on a constructor value
//! takes that constructor's arm. The recursive calls the arm makes are
//! then written back as calls of `f` (folding the recursor applications
//! that structural recursion lowered them to), so the calls the expanded
//! body introduces stay opaque, as the rule says. The kernel checks the
//! equation by conversion, so the reduction is only ever a presentation of
//! the same term; when no arm is taken nothing is folded.

use proverb_core::chapter13 as c;
use proverb_core::chapter13::tree::apps;

use super::fuel::Def;
use super::holes::{instantiate, map_free, shift, unshift};
use super::{Env, LogicalAdt};

/// How many head reductions an opening takes at most.
const STEPS: usize = 64;

/// `value` (a definition `fun xs => body`) applied to `spine`, reduced at
/// its head, with each instance of `body` in a taken arm written as `f`
/// applied to its arguments.
pub(super) fn one_layer(
    env: &Env,
    f: &c::TmTree,
    value: &c::TmTree,
    spine: Vec<c::TmTree>,
) -> c::TmTree {
    let mut t = apps(value.clone(), spine);
    let mut taken = false;
    for _ in 0..STEPS {
        t = beta_head(t);
        if let c::TmTree::LetE { value, body, .. } = &t {
            t = instantiate(body, value);
            continue;
        }
        match iota(env, &t) {
            Some(u) => {
                t = u;
                taken = true;
            }
            None => break,
        }
    }
    if !taken {
        return t;
    }
    let (arity, body) = binders(value);
    fold(&t, f, body, arity)
}

/// `(fun x => b) a ..` with its head redexes reduced.
fn beta_head(t: c::TmTree) -> c::TmTree {
    let mut t = t;
    loop {
        let c::TmTree::App { f, a } = &t else {
            return t;
        };
        match beta_head((**f).clone()) {
            c::TmTree::Lam { body, .. } => t = instantiate(&body, a),
            f => {
                return c::TmTree::App {
                    f: Box::new(f),
                    a: a.clone(),
                };
            }
        }
    }
}

/// `t` and its arguments, when `t` is a constant applied to them.
fn spine(t: &c::TmTree) -> Option<(&str, &[u32], Vec<&c::TmTree>)> {
    let mut args = vec![];
    let mut f = t;
    while let c::TmTree::App { f: g, a } = f {
        args.push(&**a);
        f = g;
    }
    args.reverse();
    match f {
        c::TmTree::Const { name, levels } => Some((name, levels, args)),
        _ => None,
    }
}

/// The logical struct or enum (or model) whose inductive type is `name`.
fn adt<'e>(env: &'e Env, name: &str) -> Option<&'e LogicalAdt> {
    env.logical_adts
        .values()
        .chain(env.models.values())
        .find(|a| a.name == name)
}

/// Iota at the head of `t`: `T.rec ps motive minors (C ps fields) extra`
/// is the arm of `C` at the fields and the recursor at each recursive
/// field, then `extra`. `None` unless the major premise is a constructor
/// value of a type whose recursive fields are the type itself.
fn iota(env: &Env, t: &c::TmTree) -> Option<c::TmTree> {
    let (name, levels, args) = spine(t)?;
    let a = adt(env, name.strip_suffix(".rec")?)?;
    let (n, m) = (a.params.len(), a.ctors.len());
    let major = n + 1 + m;
    let (ctor, _, values) = spine(args.get(major)?)?;
    let j = a
        .ctors
        .iter()
        .position(|(c, _)| ctor == format!("{}.{c}", a.name))?;
    let fields = &a.ctors[j].1;
    if values.len() != n + fields.len() {
        return None;
    }
    let rec = apps(
        c::TmTree::Const {
            name: name.to_string(),
            levels: levels.to_vec(),
        },
        args[..major].iter().map(|x| (*x).clone()),
    );
    let mut out = apps(
        args[n + 1 + j].clone(),
        values[n..].iter().map(|x| (*x).clone()),
    );
    for ((_, ty), v) in fields.iter().zip(&values[n..]) {
        if spine(ty).is_some_and(|(h, _, _)| h == a.name) {
            out = apps(out, [apps(rec.clone(), [(*v).clone()])]);
        }
    }
    Some(apps(out, args[major + 1..].iter().map(|x| (*x).clone())))
}

/// The leading binders of `value` and its body under them.
fn binders(value: &c::TmTree) -> (u32, &c::TmTree) {
    let mut n = 0;
    let mut t = value;
    while let c::TmTree::Lam { body, .. } = t {
        n += 1;
        t = body;
    }
    (n, t)
}

/// `t` with each subterm that is `body` at some arguments (`body` under
/// `arity` binders, the definition's parameters) written as `f` at them.
fn fold(t: &c::TmTree, f: &c::TmTree, body: &c::TmTree, arity: u32) -> c::TmTree {
    let mut found = vec![None; arity as usize];
    if matches(body, t, arity, 0, &mut found)
        && let Some(xs) = found.into_iter().collect::<Option<Vec<_>>>()
    {
        // `found[i]` is binder `i` counted from the innermost.
        return apps(f.clone(), xs.into_iter().rev());
    }
    let go = |u: &c::TmTree| Box::new(fold(u, f, body, arity));
    match t {
        c::TmTree::App { f: g, a } => c::TmTree::App { f: go(g), a: go(a) },
        c::TmTree::Lam { domain, body: b } => c::TmTree::Lam {
            domain: go(domain),
            body: go(b),
        },
        c::TmTree::Pi { domain, body: b } => c::TmTree::Pi {
            domain: go(domain),
            body: go(b),
        },
        c::TmTree::LetE { ty, value, body: b } => c::TmTree::LetE {
            ty: go(ty),
            value: go(value),
            body: go(b),
        },
        _ => t.clone(),
    }
}

/// `t` is pattern `p`, both under `e` binders of the pattern's own and
/// `p` under the `arity` parameters outside them, with `found` the
/// parameters' values so far, each outside the `e` binders.
fn matches(
    p: &c::TmTree,
    t: &c::TmTree,
    arity: u32,
    e: u32,
    found: &mut Vec<Option<c::TmTree>>,
) -> bool {
    match (p, t) {
        (c::TmTree::Bound { i }, _) if *i >= e && *i - e < arity => {
            let Some(v) = unshift(t, e) else {
                return false;
            };
            let slot = &mut found[(*i - e) as usize];
            match slot {
                Some(w) => *w == v,
                None => {
                    *slot = Some(v);
                    true
                }
            }
        }
        // A binder of the pattern's own.
        (c::TmTree::Bound { i }, c::TmTree::Bound { i: j }) => *i < e && i == j,
        (c::TmTree::App { f, a }, c::TmTree::App { f: g, a: b }) => {
            matches(f, g, arity, e, found) && matches(a, b, arity, e, found)
        }
        (c::TmTree::Lam { domain: a, body: b }, c::TmTree::Lam { domain: x, body: y })
        | (c::TmTree::Pi { domain: a, body: b }, c::TmTree::Pi { domain: x, body: y }) => {
            matches(a, x, arity, e, found) && matches(b, y, arity, e + 1, found)
        }
        (
            c::TmTree::LetE {
                ty: a,
                value: b,
                body: c,
            },
            c::TmTree::LetE {
                ty: x,
                value: y,
                body: z,
            },
        ) => {
            matches(a, x, arity, e, found)
                && matches(b, y, arity, e, found)
                && matches(c, z, arity, e + 1, found)
        }
        (c::TmTree::Bound { .. }, _) | (_, c::TmTree::Bound { .. }) => false,
        // Any other form only when it names no binder at all.
        _ => p == t && unshift(p, e + arity).as_ref() == Some(p),
    }
}

/// The name of `f`'s opened form (`logic.unfold`).
pub fn open_name(f: &str) -> String {
    format!("{f}.open")
}

/// `f.open`, the opened form `unfold!(f(xs))` names, and its equation
/// `f.unfold: (xs) -> f(xs) === f.open(xs)` (`logic.unfold`), for a logic
/// fn `f` of type `ty` and definition `value` (`fun xs => body`).
///
/// Proof search does not unfold `f` but unfolds `f.open`, so a proof
/// sees a fn's body only through `unfold!`. `f.open` is `f`'s body with
/// each recursive call written as a call of `f`: where the body is a
/// recursion on a parameter `x` (`T.rec ps motive minors x ys`, `ys` the
/// parameters after `x`), each minor premise's induction hypothesis is
/// replaced by `f` at the field, so `f.open` is a case split that calls
/// `f`, and its equation is proved by the same split, each case by
/// reflexivity. Otherwise `f.open` is `f`'s value and the equation is
/// reflexivity. The kernel checks both when they are admitted.
pub(super) fn open_definitions(env: &Env, f: &str, ty: &c::TmTree, value: &c::TmTree) -> [Def; 2] {
    let (n, body) = binders(value);
    let me = c::tree::c(f, &[]);
    let open = c::tree::c(&open_name(f), &[]);
    let params: Vec<c::TmTree> = (0..n).map(|p| c::TmTree::Bound { i: n - 1 - p }).collect();
    let doms = domains(value);
    let ret = codomain(ty, n);
    let lams = |body: c::TmTree| {
        doms.iter().rev().fold(body, |b, d| c::TmTree::Lam {
            domain: Box::new(d.clone()),
            body: Box::new(b),
        })
    };
    let equation = doms.iter().rev().fold(
        c::tree::eq(
            ret.clone(),
            apps(me.clone(), params.clone()),
            apps(open.clone(), params.clone()),
        ),
        |b, d| c::TmTree::Pi {
            domain: Box::new(d.clone()),
            body: Box::new(b),
        },
    );
    let (open_value, proof) = match recursion(env, body, n) {
        Some(r) => (
            lams(r.opened(&me)),
            lams(r.equation(&me, &open, &doms, &ret)),
        ),
        None => (
            value.clone(),
            lams(apps(
                c::tree::c("Eq.refl", &[1]),
                [ret.clone(), apps(me.clone(), params.clone())],
            )),
        ),
    };
    [
        Def {
            name: open_name(f),
            ty: ty.clone(),
            value: open_value,
        },
        Def {
            name: super::fuel::unfold_name(f),
            ty: equation,
            value: proof,
        },
    ]
}

/// The domains of `value`'s leading binders, outermost first.
fn domains(value: &c::TmTree) -> Vec<c::TmTree> {
    let mut out = vec![];
    let mut t = value;
    while let c::TmTree::Lam { domain, body } = t {
        out.push((**domain).clone());
        t = body;
    }
    out
}

/// The codomain of `ty` under its first `n` binders.
fn codomain(ty: &c::TmTree, n: u32) -> c::TmTree {
    let mut t = ty;
    for _ in 0..n {
        match t {
            c::TmTree::Pi { body, .. } => t = body,
            _ => break,
        }
    }
    t.clone()
}

/// `t` with each free index at or above `keep` moved `by` further out.
fn lift_above(t: &c::TmTree, keep: u32, by: u32) -> c::TmTree {
    map_free(t, 0, &|m, d| c::TmTree::Bound {
        i: if m < keep { m } else { m + by } + d,
    })
}

/// A body that is a recursion on one of the fn's parameters, `x`, the
/// parameters after it passed on: `T.rec ps motive minors x ys`, with
/// `ps`, `motive` and the minors not naming `x` or the parameters after.
struct Recursion<'e> {
    adt: &'e LogicalAdt,
    /// `T.rec`.
    rec: String,
    level: Vec<u32>,
    /// The arguments before the major premise.
    args: Vec<c::TmTree>,
    /// The fn's parameter count.
    n: u32,
    /// `x`'s index, over the fn's parameters: the parameters after it.
    after: u32,
    /// Each minor premise's binders (the fields, then one induction
    /// hypothesis per recursive field) and body.
    minors: Vec<(Vec<c::TmTree>, c::TmTree)>,
}

fn recursion<'e>(env: &'e Env, body: &c::TmTree, n: u32) -> Option<Recursion<'e>> {
    let (name, levels, args) = spine(body)?;
    let adt = adt(env, name.strip_suffix(".rec")?)?;
    let (ps, m) = (adt.params.len(), adt.ctors.len());
    let major = ps + 1 + m;
    let &c::TmTree::Bound { i: after } = *args.get(major)? else {
        return None;
    };
    if after >= n || args.len() != major + 1 + after as usize {
        return None;
    }
    // The parameters after `x`, in order.
    for (t, a) in args[major + 1..].iter().enumerate() {
        if **a
            != (c::TmTree::Bound {
                i: after - 1 - t as u32,
            })
        {
            return None;
        }
    }
    if args[..major]
        .iter()
        .any(|a| unshift(a, after + 1).is_none())
    {
        return None;
    }
    let mut minors = vec![];
    for (j, (_, fields)) in adt.ctors.iter().enumerate() {
        let k = fields.len() + recursive(adt, fields).count();
        let mut t = args[ps + 1 + j];
        let mut doms = vec![];
        for _ in 0..k {
            let c::TmTree::Lam { domain, body } = t else {
                return None;
            };
            doms.push((**domain).clone());
            t = body;
        }
        minors.push((doms, t.clone()));
    }
    Some(Recursion {
        adt,
        rec: name.to_string(),
        level: levels.to_vec(),
        args: args[..major].iter().map(|a| (*a).clone()).collect(),
        n,
        after,
        minors,
    })
}

/// The positions of a constructor's fields whose type is the type itself.
fn recursive<'a>(
    adt: &'a LogicalAdt,
    fields: &'a [(String, c::TmTree)],
) -> impl Iterator<Item = usize> + 'a {
    fields
        .iter()
        .enumerate()
        .filter(|(_, (_, ty))| spine(ty).is_some_and(|(h, _, _)| h == adt.name))
        .map(|(q, _)| q)
}

impl Recursion<'_> {
    fn ps(&self) -> usize {
        self.adt.params.len()
    }

    /// The parameters before `x`, as `f`'s arguments under `depth` more
    /// binders than the fn's own.
    fn before(&self, depth: u32) -> impl Iterator<Item = c::TmTree> + '_ {
        let j = self.n - 1 - self.after;
        (0..j).map(move |p| c::TmTree::Bound {
            i: self.n - 1 - p + depth,
        })
    }

    /// The arguments from the major premise on: `x`, then those after it.
    fn major(&self) -> impl Iterator<Item = c::TmTree> + '_ {
        (0..=self.after).rev().map(|i| c::TmTree::Bound { i })
    }

    /// The opened body: each minor's induction hypotheses replaced by `f`
    /// at the field, `f` given the parameters before `x`.
    fn opened(&self, me: &c::TmTree) -> c::TmTree {
        let ps = self.ps();
        let mut args = self.args.clone();
        for (j, (_, fields)) in self.adt.ctors.iter().enumerate() {
            let (doms, body) = &self.minors[j];
            let nf = fields.len() as u32;
            let k = doms.len() as u32;
            let reps: Vec<c::TmTree> = recursive(self.adt, fields)
                .map(|q| {
                    apps(
                        me.clone(),
                        self.before(k).chain([c::TmTree::Bound {
                            i: k - 1 - q as u32,
                        }]),
                    )
                })
                .collect();
            // Under the minor's binders, hypothesis `r` is `k - 1 - (nf + r)`.
            let body = map_free(body, 0, &|m, d| {
                if m < k && k - 1 - m >= nf {
                    shift(&reps[(k - 1 - m - nf) as usize], d)
                } else {
                    c::TmTree::Bound { i: m + d }
                }
            });
            args[ps + 1 + j] = doms.iter().rev().fold(body, |b, dom| c::TmTree::Lam {
                domain: Box::new(dom.clone()),
                body: Box::new(b),
            });
        }
        apps(
            c::TmTree::Const {
                name: self.rec.clone(),
                levels: self.level.clone(),
            },
            args.into_iter().chain(self.major()),
        )
    }

    /// The proof of the equation, under the fn's binders: the same
    /// recursion into the equation `(ys) -> f(.., x, ys) === f.open(..)`,
    /// each case by reflexivity.
    fn equation(
        &self,
        me: &c::TmTree,
        open: &c::TmTree,
        doms: &[c::TmTree],
        ret: &c::TmTree,
    ) -> c::TmTree {
        let (n, e) = (self.n, self.after);
        let j = n - 1 - e;
        let ps = self.ps();
        // The motive, under the fn's binders: `fun x' => (ys) -> eq`, the
        // parameters' types and the result's with `x` the motive's own.
        let all: Vec<c::TmTree> = (0..n)
            .map(|p| lift_above(&c::TmTree::Bound { i: n - 1 - p }, e + 1, e + 1))
            .collect();
        let eq = c::tree::eq(
            lift_above(ret, e + 1, e + 1),
            apps(me.clone(), all.clone()),
            apps(open.clone(), all),
        );
        let motive_body = (0..e).rev().fold(eq, |b, t| c::TmTree::Pi {
            domain: Box::new(lift_above(&doms[(j + 1 + t) as usize], t + 1, e + 1)),
            body: Box::new(b),
        });
        let motive = c::TmTree::Lam {
            domain: Box::new(shift(&doms[j as usize], e + 1)),
            body: Box::new(motive_body.clone()),
        };
        let mut args: Vec<c::TmTree> = self.args[..ps].to_vec();
        args.push(motive.clone());
        for (ci, (cname, fields)) in self.adt.ctors.iter().enumerate() {
            let (mdoms, _) = &self.minors[ci];
            let nf = fields.len();
            let k = mdoms.len() as u32;
            let mut binders: Vec<c::TmTree> = mdoms[..nf].to_vec();
            for (r, q) in recursive(self.adt, fields).enumerate() {
                let at = (nf + r) as u32;
                binders.push(apps(
                    shift(&motive, at),
                    [c::TmTree::Bound {
                        i: at - 1 - q as u32,
                    }],
                ));
            }
            let value = apps(
                c::tree::c(&format!("{}.{cname}", self.adt.name), &[]),
                self.args[..ps]
                    .iter()
                    .map(|a| shift(a, k))
                    .chain((0..nf as u32).map(|q| c::TmTree::Bound { i: k - 1 - q })),
            );
            let case = refl_under(&instantiate(&lift_above(&motive_body, 1, k), &value));
            args.push(binders.iter().rev().fold(case, |b, dom| c::TmTree::Lam {
                domain: Box::new(dom.clone()),
                body: Box::new(b),
            }));
        }
        apps(
            c::TmTree::Const {
                name: self.rec.clone(),
                levels: vec![0],
            },
            args.into_iter().chain(self.major()),
        )
    }
}

/// `(ys) -> a === b` as its proof `fun ys => refl a`.
fn refl_under(t: &c::TmTree) -> c::TmTree {
    match t {
        c::TmTree::Pi { domain, body } => c::TmTree::Lam {
            domain: domain.clone(),
            body: Box::new(refl_under(body)),
        },
        t => match spine(t) {
            Some(("Eq", levels, args)) if args.len() == 3 => apps(
                c::tree::c("Eq.refl", levels),
                [args[0].clone(), args[1].clone()],
            ),
            _ => t.clone(),
        },
    }
}
