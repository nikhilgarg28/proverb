//! One layer of a call, for the steps that open definitions: what
//! [`super::super::opening`] does on trees for `unfold!`.

use proverb_core::chapter13::snaps::eliminates;
use proverb_core::chapter13::terms::{Terms, View, instantiate, mk, shift, subst, unshift};
use proverb_core::proof_kernel::{Inductive, Term};
use proverb_store::fx::FxMap;
use proverb_store::terms::Store;

use super::super::term::{
    Along, At, Tm, abstract_term, aligned, arity, beta_head, has_loose, spine, tm,
};
use super::term::{Logic, apps};

/// What a `match` reads of a logical struct or enum.
pub(super) struct Constructors {
    /// How many parameters the type has.
    pub params: usize,
    /// Each constructor and which of its fields are of the type itself.
    pub each: Vec<(String, Vec<bool>)>,
}

impl Constructors {
    /// Those of an inductive type of the kernel, for case analysis with or
    /// without induction `hypotheses`.
    pub fn of_inductive(ty: &Inductive, hypotheses: bool) -> Constructors {
        fn recursive(mut t: &Term, ty: &str) -> bool {
            while let Term::App { r#fn, .. } = t {
                t = r#fn;
            }
            matches!(t, Term::Constant { name, .. } if name == ty)
        }
        let each = ty.ctors.iter().map(|ctor| {
            let (mut t, mut fields): (&Term, _) = (&ctor.r#type, vec![]);
            while let Term::Pi { domain, body } = t {
                fields.push(hypotheses && recursive(domain, &ty.name));
                t = body;
            }
            (
                ctor.name.clone(),
                fields.split_off((ty.params as usize).min(fields.len())),
            )
        });
        Constructors {
            params: ty.params as usize,
            each: each.collect(),
        }
    }
}

/// How many head reductions an opening takes at most.
const STEPS: usize = 64;

/// A call opened by one layer.
pub(super) struct Layer {
    pub body: Tm,
    /// Whether a `match` at its head took an arm.
    pub taken: bool,
}

impl Logic<'_, '_> {
    /// `value`, a definition `fun xs => body`, at `args`, reduced at its
    /// head, with each instance of `body` in a taken arm written as `f` at
    /// its arguments.
    pub fn layer(&mut self, f: Tm, value: Tm, args: &[Tm]) -> Layer {
        let mut t = apps(self.st, value, args);
        let mut taken = false;
        for _ in 0..STEPS {
            t = beta_head(self.st, t);
            if let View::LetE { value, body, .. } = self.st.tm_view(t) {
                t = instantiate(self.st, body, value);
                continue;
            }
            match self.iota(t) {
                Some(u) => {
                    t = u;
                    taken = true;
                }
                None => break,
            }
        }
        if taken {
            let (mut body, mut arity) = (value, 0);
            while let View::Lam { body: inner, .. } = self.st.tm_view(body) {
                body = inner;
                arity += 1;
            }
            t = fold(self.st, t, f, (body, arity), &mut FxMap::default());
        }
        Layer { body: t, taken }
    }

    /// Iota at the head of `t`: `T.rec ps motive minors (C ps fields) extra`
    /// is the arm of `C` at the fields and the recursor at each recursive
    /// field, then `extra`. `None` unless the major premise is a constructor
    /// value of a type whose recursive fields are the type itself.
    pub fn iota(&mut self, t: Tm) -> Option<Tm> {
        let (rec, args) = mk::spine(self.st, t);
        let View::Const { name, .. } = self.st.tm_view(rec) else {
            return None;
        };
        eliminates(self.st.name(name))?;
        let of = self.constructors(name)?;
        let (n, m) = (of.params, of.each.len());
        let major = n + 1 + m;
        let (ctor, _, values) = spine(self.st, *args.get(major)?)?;
        let j = of.each.iter().position(|(c, _)| ctor == c)?;
        let fields = &of.each[j].1;
        if values.len() != n + fields.len() {
            return None;
        }
        let rec = apps(self.st, rec, &args[..major]);
        let mut out = apps(self.st, args[n + 1 + j], &values[n..]);
        for (recursive, v) in fields.iter().zip(&values[n..]) {
            if *recursive {
                let below = mk::app(self.st, rec, *v);
                out = mk::app(self.st, out, below);
            }
        }
        Some(apps(self.st, out, &args[major + 1..]))
    }
}

/// `t` with each part that is `body` at some arguments (`body` under `params`
/// binders, the definition's parameters) written as `f` at them.
fn fold(st: &mut Store, t: Tm, f: Tm, (body, params): (Tm, u32), done: &mut FxMap<Tm, Tm>) -> Tm {
    if let Some(u) = done.get(&t) {
        return *u;
    }
    let mut found = vec![None; params as usize];
    let whole = matches(st, body, t, (params, 0), &mut found)
        .then(|| found.into_iter().rev().collect::<Option<Vec<_>>>())
        .flatten();
    let mut go = |st: &mut Store, u| fold(st, u, f, (body, params), done);
    let u = match (whole, st.tm_view(t)) {
        // `found[i]` is binder `i` counted from the innermost
        (Some(xs), _) => apps(st, f, &xs),
        (_, View::App { f: g, args }) => {
            let args = st.args_items(args);
            // `body` may give a function, and so be the start of a call
            let start = Some(arity(st, body)).filter(|n| *n < args.len());
            let (start, rest) = args.split_at(start.unwrap_or(0));
            let g = apps(st, g, start);
            let g = go(st, g);
            let rest: Vec<Tm> = rest.iter().map(|a| go(st, *a)).collect();
            apps(st, g, &rest)
        }
        (_, View::Lam { domain, body }) => {
            let (domain, body) = (go(st, domain), go(st, body));
            mk::lam(st, domain, body)
        }
        (_, View::Pi { domain, body }) => {
            let (domain, body) = (go(st, domain), go(st, body));
            mk::pi(st, domain, body)
        }
        (_, View::LetE { ty, value, body }) => {
            let (ty, value, body) = (go(st, ty), go(st, value), go(st, body));
            mk::let_e(st, ty, value, body)
        }
        _ => t,
    };
    done.insert(t, u);
    u
}

/// `t` is pattern `p`, both under `e` binders of the pattern's own and
/// `p` under the `arity` parameters outside them, with `found` the
/// parameters' values so far, each outside the `e` binders.
fn matches(st: &mut Store, p: Tm, t: Tm, (arity, e): (u32, u32), found: &mut [Option<Tm>]) -> bool {
    if !has_loose(st, p) {
        return p == t;
    }
    let mut go = |st: &mut Store, p, t, under| matches(st, p, t, (arity, e + under), found);
    match (st.tm_view(p), st.tm_view(t)) {
        (View::Bound { i }, _) if i >= e && i - e < arity => {
            let Some(v) = unshift(st, t, e) else {
                return false;
            };
            *found[(i - e) as usize].get_or_insert(v) == v
        }
        // a binder of the pattern's own
        (View::Bound { i }, View::Bound { i: j }) => i < e && i == j,
        (View::App { .. }, View::App { .. }) => {
            let Some(((f, g), args)) = aligned(st, p, t) else {
                return false;
            };
            let mut go = |st: &mut Store, p, t| matches(st, p, t, (arity, e), found);
            go(st, f, g) && args.into_iter().all(|(a, b)| go(st, a, b))
        }
        (View::Lam { domain: a, body: b }, View::Lam { domain: x, body: y })
        | (View::Pi { domain: a, body: b }, View::Pi { domain: x, body: y }) => {
            go(st, a, x, 0) && go(st, b, y, 1)
        }
        (
            View::LetE {
                ty: a,
                value: b,
                body: c,
            },
            View::LetE {
                ty: x,
                value: y,
                body: z,
            },
        ) => go(st, a, x, 0) && go(st, b, y, 0) && go(st, c, z, 1),
        // what an `if` in the body knows in each branch
        (View::IsBool { t: a, value: v }, View::IsBool { t: b, value: w }) => {
            v == w && go(st, a, b, 0)
        }
        // any other form only when it names no binder at all
        _ => false,
    }
}

/// A logic fn as the kernel has it, `proof : f = value`. The level is that
/// of its type.
#[derive(Clone, Copy)]
pub(super) struct Defined {
    pub proof: Tm,
    pub ty: Tm,
    pub value: Tm,
    pub level: u32,
}

/// What the recursive calls of a layer call, for [`recursive_equation`]:
/// a call of the function in one of the arguments is not one of them.
const RECURSION: &str = "$recursion";

pub(super) fn recursion(st: &mut Store) -> Tm {
    mk::var(st, RECURSION)
}

/// The right side of `f(args) = arm[f]` and its proof, where `arm` calls
/// [`recursion`] for `f` and the call has the type `result`: see
/// [`super::super::opening::recursive_equation`].
pub(super) fn recursive_equation(
    st: &mut Store,
    def: Defined,
    f: Tm,
    args: &[Tm],
    result: At,
    arm: Tm,
) -> Option<(Tm, Tm)> {
    let recursion = recursion(st);
    let call = apps(st, recursion, args);
    let equal = result.eq(st, call, arm);
    let open = shift(st, equal, 2);
    let at_g = abstract_term(st, open, recursion, 1)?;
    let at_f = [(st.sym(RECURSION), f)];
    let goal = subst(st, equal, &at_f);
    let outer = shift(st, goal, 3);
    let along = Along {
        level: def.level,
        ty: def.ty,
        t: f,
        v: def.value,
        h: def.proof,
    };
    let (motive, identity) = (tm!(st, [pi at_g outer]), tm!(st, [fun goal {0}]));
    let back = along.forward(st, motive, identity);
    let at_value = apps(st, def.value, args);
    let same = result.refl(st, at_value);
    let proof = tm!(st, [back same]);
    Some((subst(st, arm, &at_f), proof))
}
