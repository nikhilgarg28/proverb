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
use std::sync::Arc;

use super::holes::{instantiate, unshift};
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
fn beta_head(mut t: c::TmTree) -> c::TmTree {
    // the arguments not taken yet, the first on top
    let mut args = vec![];
    loop {
        t = match t {
            c::TmTree::App { f, a } => {
                args.push(Arc::unwrap_or_clone(a));
                Arc::unwrap_or_clone(f)
            }
            c::TmTree::Lam { domain, body } => match args.pop() {
                Some(a) => instantiate(&body, &a),
                None => return c::TmTree::Lam { domain, body },
            },
            head => return apps(head, args.into_iter().rev()),
        };
    }
}

/// `t` and its arguments, when `t` is a constant applied to them.
pub(super) fn spine(t: &c::TmTree) -> Option<(&str, &[u32], Vec<&c::TmTree>)> {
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
pub(super) fn adt<'e>(env: &'e Env, name: &str) -> Option<&'e LogicalAdt> {
    // most are named by their path, a model by its type's
    let path = name.strip_suffix(".model").unwrap_or(name);
    env.logical_adts
        .get(path)
        .into_iter()
        .chain(env.models.get(path))
        .chain(env.logical_adts.values())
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
    let go = |u: &c::TmTree| Arc::new(fold(u, f, body, arity));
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
        // what an `if` in the body knows in each branch
        (c::TmTree::IsBool { t: a, value: v }, c::TmTree::IsBool { t: b, value: w }) => {
            v == w && matches(a, b, arity, e, found)
        }
        (c::TmTree::Bound { .. }, _) | (_, c::TmTree::Bound { .. }) => false,
        // Any other form only when it names no binder at all.
        _ => p == t && unshift(p, e + arity).as_ref() == Some(p),
    }
}

/// What the recursive calls of a layer call, for [`recursive_equation`]:
/// a call of the function in one of the arguments is not one of them.
const RECURSION: &str = "$recursion";

pub(super) fn recursion() -> c::TmTree {
    c::tree::var(RECURSION)
}

/// The kernel equation for a structural definition relates the whole
/// function f to its recursor v. For P(g) = (g args = arm[g]), P(v)
/// holds by reduction. Transport that proof back to P(f) so recursive
/// calls in the exposed arm stay closed. This proof never enters search
/// as a general equation about f.
///
/// `arm` calls [`recursion`] for g. The result is arm[f] and the proof.
pub(super) fn recursive_equation(
    def: &super::LogicDef,
    equation: c::TmTree,
    f: &c::TmTree,
    args: Vec<c::TmTree>,
    (result, level): (c::TmTree, u32),
    arm: &c::TmTree,
) -> Option<(c::TmTree, c::TmTree)> {
    use super::holes::shift;
    use c::TmTree::Bound;
    use c::tree::{app, c, lam, pi};
    let equal = apps(
        c("Eq", &[level]),
        [result.clone(), apps(recursion(), args.clone()), arm.clone()],
    );
    let at_g = super::trees::abstract_term(&shift(&equal, 2), &recursion(), 1)?;
    let at_f = [(RECURSION.to_string(), f.clone())];
    let goal = equal.subst(&at_f);
    let identity = lam(goal.clone(), Bound { i: 0 });
    let motive = lam(
        (*def.ty).clone(),
        lam(
            apps(
                c("Eq", &[def.level]),
                [(*def.ty).clone(), f.clone(), Bound { i: 0 }],
            ),
            pi(at_g, shift(&goal, 3)),
        ),
    );
    let back = apps(
        c("Eq.rec", &[0, def.level]),
        [
            (*def.ty).clone(),
            f.clone(),
            motive,
            identity,
            (*def.value).clone(),
            equation,
        ],
    );
    let refl = apps(
        c("Eq.refl", &[level]),
        [result, apps((*def.value).clone(), args)],
    );
    Some((arm.subst(&at_f), app(back, refl)))
}

/// Evidence for a single explicit instance of a definition equation.
/// This stays in the declaring scope. The exported type contains only
/// the expanded right-hand side.
#[derive(Clone)]
pub(super) struct Opening {
    pub call: c::TmTree,
    pub body: c::TmTree,
    /// The type of both, where it is known.
    pub ty: Option<c::TmTree>,
    /// The sort of that type, which its equations are stated at.
    pub level: u32,
    pub proof: c::TmTree,
}

/// `goal` with each of `sites` it contains written back as its call: one
/// opening per step, from `goal` to the proposition with every one folded.
pub(super) fn folds<'s>(
    goal: &c::TmTree,
    sites: impl IntoIterator<Item = &'s Opening>,
) -> Vec<Opening> {
    let mut steps: Vec<Opening> = vec![];
    for site in sites {
        let at = steps.last().map_or(goal, |s| &s.call);
        if let Some(step) = site.within(at) {
            steps.push(step);
        }
    }
    steps
}

// Each occurrence of a read has a different fill slot. Within one
// statement reads of the same local observe the same version.
pub(super) fn same_site(a: &c::TmTree, b: &c::TmTree) -> bool {
    fn normalized(t: &c::TmTree) -> c::TmTree {
        let ids: Vec<_> = t
            .holes()
            .into_iter()
            .filter_map(|(id, x)| Some((id, c::TmTree::Now { id: 0, x: x? })))
            .collect();
        t.fill(&ids)
    }
    a == b || normalized(a) == normalized(b)
}

// Two occurrences of the same logical call allocate separate holes for
// the same needs. Compare their propositions at the call boundary. An
// explicit proof, a strategy request or a hole in data is not a plain
// proof slot. Keep the opening's evidence, which still owes every need.
fn same_call(a: &c::TmTree, b: &c::TmTree) -> bool {
    use super::holes::{as_written, is_written};
    use c::TmTree::{App, Hole};

    let (mut a, mut b) = (a, b);
    while let (App { f, a: x }, App { f: g, a: y }) = (a, b) {
        let same = match (as_written(x), as_written(y)) {
            (Some((i, p, Hole { .. })), Some((j, q, Hole { .. })))
                if !is_written(i) && !is_written(j) =>
            {
                same_site(p, q)
            }
            _ => same_site(x, y),
        };
        if !same {
            return false;
        }
        (a, b) = (f, g);
    }
    same_site(a, b)
}

impl Opening {
    /// This opening read under `n` more binders.
    pub fn shift(&self, n: u32) -> Opening {
        let at = |t: &c::TmTree| super::holes::shift(t, n);
        Opening {
            call: at(&self.call),
            body: at(&self.body),
            ty: self.ty.as_ref().map(at),
            level: self.level,
            proof: at(&self.proof),
        }
    }

    pub fn fold_argument(&self, expected: &c::TmTree, proof: &c::TmTree) -> Option<c::TmTree> {
        if spine(expected)?.0 != spine(&self.call)?.0 {
            return None;
        }
        // A written proof-hole records the actual proposition. Fold only
        // that proposition. The callee's formal arguments are still names
        // here, so Core checks the resulting call at the actual arguments.
        let c::TmTree::LetE { ty, .. } = proof else {
            return None;
        };
        self.cast(ty, &self.call, proof)
    }

    pub fn equation(&self, goal: &c::TmTree) -> Option<c::TmTree> {
        let ("Eq", [level], args) = spine(goal)? else {
            return None;
        };
        let [_, a, b] = args.as_slice() else {
            return None;
        };
        (*level == self.level && same_call(a, &self.call) && same_site(b, &self.body))
            .then(|| self.proof.clone())
    }

    /// This opening at a proposition that contains the body: `P[call]`
    /// opens to `P[body]`, by congruence. `None` where `goal` does not
    /// contain the body outside a binder of its own.
    fn within(&self, goal: &c::TmTree) -> Option<Opening> {
        use super::holes::shift;
        use super::trees::abstract_term;
        use c::TmTree::{Bound, Sort};
        use c::tree::{c, eq, lam};
        if same_site(goal, &self.body) {
            return Some(self.clone());
        }
        let ty = self.ty.as_ref()?;
        let at = |n: u32| abstract_term(&shift(goal, n), &shift(&self.body, n), n - 1);
        let hole = at(1)?;
        if hole == shift(goal, 1) {
            return None;
        }
        let call = instantiate(&hole, &self.call);
        let prop = Sort { u: 0 };
        let motive = lam(
            ty.clone(),
            lam(
                apps(
                    c("Eq", &[self.level]),
                    [shift(ty, 1), shift(&self.call, 1), Bound { i: 0 }],
                ),
                eq(prop.clone(), shift(&call, 2), at(2)?),
            ),
        );
        let refl = apps(c("Eq.refl", &[1]), [prop.clone(), call.clone()]);
        let proof = apps(
            c("Eq.rec", &[0, self.level]),
            [
                ty.clone(),
                self.call.clone(),
                motive,
                refl,
                self.body.clone(),
                self.proof.clone(),
            ],
        );
        Some(Opening {
            call,
            body: goal.clone(),
            ty: Some(prop),
            level: 1,
            proof,
        })
    }

    /// A proof of the call, as one of the body.
    pub fn open(&self, proof: &c::TmTree) -> c::TmTree {
        self.cast(&self.call, &self.body, proof)
            .expect("an opening casts between its own two sides")
    }

    /// A proof of the body, as one of the call.
    pub fn fold(&self, proof: &c::TmTree) -> c::TmTree {
        self.cast(&self.body, &self.call, proof)
            .expect("an opening casts between its own two sides")
    }

    /// Transport a proof across an explicitly opened proposition. The
    /// motive is P in the forward direction and P -> original in reverse.
    pub fn cast(&self, from: &c::TmTree, to: &c::TmTree, value: &c::TmTree) -> Option<c::TmTree> {
        use super::holes::shift;
        use c::TmTree::{Bound, Lam, Pi, Sort};
        let forward = same_site(from, &self.call) && same_site(to, &self.body);
        if !forward && !(same_site(from, &self.body) && same_site(to, &self.call)) {
            return None;
        }
        let (body, minor) = if forward {
            (Bound { i: 1 }, value.clone())
        } else {
            (
                Pi {
                    domain: Arc::new(Bound { i: 1 }),
                    body: Arc::new(shift(&self.call, 3)),
                },
                Lam {
                    domain: Arc::new(self.call.clone()),
                    body: Arc::new(Bound { i: 0 }),
                },
            )
        };
        let universe = Sort { u: 0 };
        let motive = Lam {
            domain: Arc::new(universe.clone()),
            body: Arc::new(Lam {
                domain: Arc::new(c::tree::eq(
                    universe.clone(),
                    shift(&self.call, 1),
                    Bound { i: 0 },
                )),
                body: Arc::new(body),
            }),
        };
        let rec = apps(
            c::tree::c("Eq.rec", &[0, 1]),
            [
                universe,
                self.call.clone(),
                motive,
                minor,
                self.body.clone(),
                self.proof.clone(),
            ],
        );
        Some(if forward {
            rec
        } else {
            c::tree::app(rec, value.clone())
        })
    }
}
