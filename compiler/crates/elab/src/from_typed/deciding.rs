//! From a proposition to the `bool` that decides it (`logic.decide`): what
//! `decide!(P)` is, and the decider of a logic fn marked `#[decidable]`.
//!
//! The reader works on the Core term of `P`, so that a body opened with
//! `unfold!` and one written in place are read the same way. Two things that
//! it needs are not in that term. The implementation of `DecidableEq` that
//! decides an equation is evidence that the type checker found, and an error
//! is shown at a part of the program. The lowering of a proposition that is
//! to be decided writes them into the term as marks around its parts
//! ([`at`], [`decided_by`], [`named`]), which [`plain`] takes out again. Only
//! the positions that a decider reads have marks: the operands of a
//! connective, the arms of a `match`, the body of a `forall`.
//!
//! Lowering writes a proposition as a tree, and the marks with it. The reader
//! works on the store's terms, and gives its answer as trees again.

use super::deciders::{self, Decider};
use super::decision::{
    After, Constructors, Decision, Into, Open, Recursor, close, close_all, has_hole, names, not,
};
use super::search::same_site;
use super::term::{
    Tm, any, args_of, beta_head, head, head_const, is_const, konst, pi, replace, spine, tm,
};
use super::trees;
use proverb_core::chapter13::TmTree;
use proverb_core::chapter13::snaps::Eliminator;
use proverb_core::chapter13::terms::{Terms, View, instantiate, mk, unshift};
use proverb_core::chapter13::tree::{self, apps, nat};
use proverb_store::terms::Store;
use proverb_typed as t;
use std::sync::Arc;

/// The marks. No program and no prelude has a constant of these names.
const AT: &str = "$at";
const BY: &str = "$decided by";
const NAMED: &str = "$named";

fn mark(kind: &str, what: TmTree, p: TmTree) -> TmTree {
    apps(trees::konst(kind), [what, p])
}

/// `p`, written at `node`.
pub(super) fn at(node: t::NodeId, p: TmTree) -> TmTree {
    mark(AT, nat(u128::from(node.0)), p)
}

/// `p`, which the call `d` of a decider decides.
pub(super) fn decided_by(d: TmTree, p: TmTree) -> TmTree {
    mark(BY, d, p)
}

/// The body `p` of a `forall` whose variable the program calls `x`.
pub(super) fn named(x: &str, p: TmTree) -> TmTree {
    mark(NAMED, trees::konst(x), p)
}

/// The mark at the head of the tree `t`: its kind, and the term in it.
fn marked_tree(t: &TmTree) -> Option<(&str, &TmTree)> {
    let TmTree::App { f, a: p } = t else {
        return None;
    };
    let TmTree::App { f, .. } = &**f else {
        return None;
    };
    match &**f {
        TmTree::Const { name, .. } if [AT, BY, NAMED].contains(&name.as_str()) => Some((name, p)),
        _ => None,
    }
}

/// The mark at the head of `t`: its kind, what it says, and the term in it.
fn marked(st: &Store, t: Tm) -> Option<(&'static str, Tm, Tm)> {
    let name = head_const(st, t)?;
    let kind = [AT, BY, NAMED].into_iter().find(|kind| *kind == name)?;
    let [what, p] = args_of(st, t, kind)?;
    Some((kind, what, p))
}

/// `t` without the marks at its head.
fn bare(st: &Store, mut t: Tm) -> Tm {
    while let Some((_, _, p)) = marked(st, t) {
        t = p;
    }
    t
}

/// `t` without its marks.
pub(super) fn unmarked(st: &mut Store, t: Tm) -> Tm {
    replace(st, t, &|_, _| false, &mut |st, u, _| {
        let (_, _, p) = marked(st, u)?;
        Some(unmarked(st, p))
    })
}

/// `t` without its marks.
pub(super) fn plain(t: &TmTree) -> TmTree {
    without(t, &|_| true)
}

/// `t` as another declaration reads it: without the places that its parts
/// were written at.
pub(super) fn elsewhere(t: &TmTree) -> TmTree {
    without(t, &|kind| kind == AT)
}

/// Whether an equation in `t` is decided by an implementation, or a call by
/// the decider that its fn's proof states: what only a mark tells.
pub(super) fn has_evidence(t: &TmTree) -> bool {
    t.constants().contains(BY)
}

fn without(t: &TmTree, drop: &dyn Fn(&str) -> bool) -> TmTree {
    if let Some((kind, p)) = marked_tree(t)
        && drop(kind)
    {
        return without(p, drop);
    }
    let go = |t: &TmTree| Arc::new(without(t, drop));
    match t {
        TmTree::App { f, a } => TmTree::App { f: go(f), a: go(a) },
        TmTree::Lam { domain, body } => TmTree::Lam {
            domain: go(domain),
            body: go(body),
        },
        TmTree::Pi { domain, body } => TmTree::Pi {
            domain: go(domain),
            body: go(body),
        },
        TmTree::LetE { ty, value, body } => TmTree::LetE {
            ty: go(ty),
            value: go(value),
            body: go(body),
        },
        // the arms of a `matches!` on a snapshot
        TmTree::Cases { s, t, r, u, arms } => TmTree::Cases {
            s: s.clone(),
            t: t.clone(),
            r: r.clone(),
            u: u.clone(),
            arms: arms.iter().map(|arm| without(arm, drop)).collect(),
        },
        // a mark stands under no other form
        _ => t.clone(),
    }
}

/// Why a proposition has no decider, and the innermost part that has none.
#[derive(Debug)]
pub(super) struct Undecided {
    pub node: Option<t::NodeId>,
    pub why: Why,
}

#[derive(Debug)]
pub(super) enum Why {
    /// A `forall` whose variable, of this name, has no upper bound
    /// (`logic.decide.range`).
    Unbounded(Option<String>),
    /// A call of a logic fn that is not marked `#[decidable]`.
    Fn(String),
    /// A call of a logic fn marked `#[decidable(p)]`, and `p`, whose bounds
    /// do not hold there (`logic.decide.fn.proof`).
    Bounds(String, String),
    /// A proposition of a form that has none (`logic.decide.forms`).
    Form,
}

/// The name that a message shows for the item at `path`.
fn last(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or(path)
}

impl Why {
    /// The error it is, in the file `file`.
    pub fn error(self, file: u32) -> super::SourceError {
        let (message, help) = match self {
            Why::Unbounded(Some(x)) => (
                format!("this `forall` has no decider: no upper bound on `{x}`"),
                format!("Bound it with `{x} < e` or `{x} <= e`, as one of the `&&` parts of what the `forall` assumes."),
            ),
            Why::Unbounded(None) => (
                "this `forall` has no decider: no upper bound on its variable".into(),
                "Bound the variable `i` with `i < e` or `i <= e`, as one of the `&&` parts of what the `forall` assumes.".into(),
            ),
            Why::Bounds(path, proof) => {
                let (name, proof) = (last(&path), last(&proof));
                (
                    format!("`{name}` has no decider at these types"),
                    format!("`#[decidable({proof})]` gives it the decider that `{proof}` states, which has the bounds of `{proof}`. They do not hold here."),
                )
            }
            Why::Fn(path) => {
                let name = last(&path);
                (
                    format!("`{name}` has no decider"),
                    format!("Mark it `#[decidable]`, or decide its body with `unfold!({name}(..))`."),
                )
            }
            Why::Form => (
                "this proposition has no decider".into(),
                "`decide!` decides comparisons of numbers and `bool`s, `===` at a type with `DecidableEq`, `&&`, `||`, `!`, `==>`, `<==>`, `if`, `match` and `matches!` of those, a `forall` over a `Nat` with an upper bound, and logic fns marked `#[decidable]`. `classical!` takes any proposition, and does not compute.".into(),
            ),
        };
        super::SourceError {
            file,
            code: crate::codes::NO_DECIDER.0,
            message: super::SourceMessage::Text(message.into()),
            help,
        }
    }
}

impl From<Why> for Undecided {
    fn from(why: Why) -> Undecided {
        Undecided { node: None, why }
    }
}

type R = Result<Decision, Undecided>;

/// What the declarations tell a reader.
pub(super) trait Declarations {
    /// The constructors of the inductive type `name`, as case analysis `by`
    /// this takes them.
    fn constructors(&self, name: &str, by: Eliminator) -> Option<Constructors>;
    /// Whether `name` is a logic fn whose decider is written from its body.
    fn decidable(&self, name: &str) -> bool;
    /// The proof that states the decider of the logic fn `name`.
    fn decided_by(&self, name: &str) -> Option<&str>;
    /// Whether `name` is a logic fn of the program.
    fn logic_fn(&self, name: &str) -> bool;
}

/// The name of the decider of the logic fn `path`.
pub(super) fn decider_name(path: &str) -> String {
    format!("{path}.decide")
}

/// `path` as a message shows it: the decider of `f` as `decide!(f(..))`, and
/// a proof in the signature of `f` as `f`.
pub(super) fn shown(path: &str) -> String {
    match path.strip_suffix(".decide") {
        Some(f) => format!("decide!({f}(..))"),
        None => super::holes::signature_of(path).to_string(),
    }
}

/// The decision of the proposition `p`, which may have marks.
pub(super) fn decide(env: &dyn Declarations, p: &TmTree) -> Result<Decision<TmTree>, Undecided> {
    let st = &mut Store::new();
    let p = tree::id(st, p);
    let (p, outside) = Open::outside(st, p);
    let d = Reader { env, st }.decide(p, &mut Open::default())?;
    Ok(written(st, d, &outside))
}

/// The decision of the proposition `p`, in which the variable `h` stands for
/// the calls of the fn that states `p` in its own body. The decision names the
/// versions of `h` ([`super::decision::version`]).
pub(super) fn decide_with(
    env: &dyn Declarations,
    p: &TmTree,
    h: &str,
) -> Result<Decision<TmTree>, Undecided> {
    let st = &mut Store::new();
    let p = tree::id(st, p);
    let mut open = Open::with(st, h);
    let d = Reader { env, st }.decide(p, &mut open)?;
    // a use of `h` that is no decision
    let h = mk::var(st, h);
    if [d.prop, d.bool, d.proof].iter().any(|t| names(st, *t, h)) {
        return Err(Why::Form.into());
    }
    Ok(written(st, d, &[]))
}

/// The decision `d` as trees, under the binders of `outside`.
fn written(st: &mut Store, d: Decision, outside: &[Tm]) -> Decision<TmTree> {
    let mut write = |t: Tm| {
        let t = close_all(st, outside, t);
        tree::tree(st, t)
    };
    Decision {
        prop: write(d.prop),
        bool: write(d.bool),
        proof: write(d.proof),
    }
}

struct Reader<'e, 's> {
    env: &'e dyn Declarations,
    st: &'s mut Store,
}

impl Reader<'_, '_> {
    fn decide(&mut self, p: Tm, open: &mut Open) -> R {
        match marked(self.st, p) {
            Some((AT, node, p)) => {
                let node = match self.st.tm_view(node) {
                    View::Nat { n } => self.st.digits(n).parse().ok().map(t::NodeId),
                    _ => None,
                };
                return self.decide(p, open).map_err(|e| Undecided {
                    node: e.node.or(node),
                    ..e
                });
            }
            Some((BY, d, p)) => {
                let by = Decider::call(self.st, d).ok_or(Why::Form)?;
                let p = unmarked(self.st, p);
                return Ok(self.leaf(by, p));
            }
            Some((_, _, p)) => return self.decide(p, open),
            None => {}
        }
        match self.st.tm_view(p) {
            View::Pi { domain, body } => self.pi(domain, body, open),
            View::LetE { ty, value, body } => {
                let x = open.var(self.st);
                let body = instantiate(self.st, body, x);
                let decided = self.decide(body, open)?;
                Ok(Decision::after_let(self.st, x, ty, value, decided))
            }
            View::App { .. } => {
                let f = head(self.st, p);
                if matches!(self.st.tm_view(f), View::Lam { .. }) {
                    let p = beta_head(self.st, p);
                    return self.decide(p, open);
                }
                self.applied(p, open)
            }
            View::Const { .. } | View::Var { .. } => self.applied(p, open),
            _ => Err(Why::Form.into()),
        }
    }

    /// `Π _: domain. body`: `!p`, `p ==> q`, or `forall |i: Nat| q`.
    fn pi(&mut self, domain: Tm, body: Tm, open: &mut Open) -> R {
        if let Some((NAMED, x, body)) = marked(self.st, body) {
            let x = mk::as_const(self.st, x).map(str::to_owned);
            return self.forall(domain, x, body, open);
        }
        if is_const(self.st, domain, "Nat") {
            return self.forall(domain, None, body, open);
        }
        let p = self.decide(domain, open)?;
        let q = bare(self.st, body);
        if is_const(self.st, q, "False") {
            return Ok(Decision::not(self.st, p));
        }
        if !has_hole(self.st, body)
            && let Some(q) = unshift(self.st, body, 1)
        {
            let q = self.decide(q, open)?;
            return Ok(Decision::implies(self.st, p, q));
        }
        self.after(After::Implies, p, body, open)
    }

    /// The connective `form` of `left` and `body`, the right side under a
    /// proof of what the left leaves it to know.
    fn after(&mut self, form: After, left: Decision, body: Tm, open: &mut Open) -> R {
        let x = open.var(self.st);
        let right = instantiate(self.st, body, x);
        let right = self.decide(right, open)?;
        Ok(Decision::after(self.st, form, left, x, right))
    }

    fn forall(&mut self, domain: Tm, name: Option<String>, body: Tm, open: &mut Open) -> R {
        if !is_const(self.st, domain, "Nat") {
            return Err(Why::Form.into());
        }
        let x = open.var(self.st);
        let body = instantiate(self.st, body, x);
        let bound = Bound::of(self.st, x, body, open).ok_or(Why::Unbounded(name))?;
        let p = self.decide(body, open)?;
        Ok(Decision::below(self.st, bound.end, x, p, bound.out))
    }

    /// A constant or a variable at its arguments.
    fn applied(&mut self, p: Tm, open: &mut Open) -> R {
        if let Some(d) = open.hypothesis(self.st, p) {
            return Ok(d);
        }
        let (name, levels, args) = spine(self.st, p).ok_or(Why::Form)?;
        match (name, &args[..]) {
            ("True", []) => return Ok(Decision::known(self.st, true)),
            ("False", []) => return Ok(Decision::known(self.st, false)),
            ("And", &[p, q]) => {
                return match both_ways(self.st, p, q) {
                    Some((p, q)) => {
                        let (p, q) = (self.decide(p, open)?, self.decide(q, open)?);
                        Ok(Decision::iff(self.st, p, q))
                    }
                    None => self.two(After::And, p, q, open),
                };
            }
            ("Or", &[p, q]) => return self.two(After::Or, p, q, open),
            ("Eq", &[ty, a, b]) if levels == [1] && is_const(self.st, ty, "Bool") => {
                return Ok(Decision::same(self.st, a, b));
            }
            _ => {}
        }
        let name = name.to_owned();
        if let Some(by) = deciders::of(self.st, p) {
            return Ok(self.leaf(by, p));
        }
        if self.env.decidable(&name) {
            let d = konst(self.st, &decider_name(&name));
            let d = mk::apps(self.st, d, args);
            let by = Decider::call(self.st, d).ok_or(Why::Form)?;
            return Ok(self.leaf(by, p));
        }
        let env = self.env;
        if let Some(rec) = Recursor::read(self.st, p, Into::Prop, |name, by| {
            env.constructors(name, by)
        }) {
            let decided = rec.decision(self.st, open, |st, open, body| {
                Reader { env, st }.decide(body, open)
            })?;
            return decided.ok_or(Why::Form.into());
        }
        let why = match env.decided_by(&name) {
            Some(proof) => Why::Bounds(name, proof.to_string()),
            None if env.logic_fn(&name) => Why::Fn(name),
            None => Why::Form,
        };
        Err(why.into())
    }

    /// `And p q` or `Or p q`. A right side that may use what `p` leaves it to
    /// know is one under a proof of that.
    fn two(&mut self, form: After, p: Tm, q: Tm, open: &mut Open) -> R {
        let left = self.decide(p, open)?;
        let known = left.said(self.st, form.at());
        if let Some((domain, body)) = pi(self.st, bare(self.st, q))
            && unmarked(self.st, domain) == known
        {
            return self.after(form, left, body, open);
        }
        let right = self.decide(q, open)?;
        Ok(match form {
            After::Or => Decision::or(self.st, left, right),
            _ => Decision::and(self.st, left, right),
        })
    }

    /// The decision by a decider that has lemmas.
    fn leaf(&mut self, by: Decider, prop: Tm) -> Decision {
        let sound = |st: &mut Store, h| by.sound(st, h);
        let refute = |st: &mut Store, h| by.refute(st, h);
        Decision::of(self.st, by.term(), prop, sound, refute)
    }
}

/// `p` and `q` of `p <==> q`, which is `(p ==> q) && (q ==> p)`.
fn both_ways(st: &mut Store, to: Tm, back: Tm) -> Option<(Tm, Tm)> {
    let (p, q) = pi(st, bare(st, to))?;
    let (domain, body) = pi(st, bare(st, back))?;
    let q = unshift(st, q, 1)?;
    let body = unshift(st, body, 1)?;
    let mut same = |a: Tm, b: Tm| {
        let (a, b) = (unmarked(st, a), unmarked(st, b));
        same_site(st, a, b)
    };
    (same(q, domain) && same(p, body)).then_some((p, q))
}

/// The bound of a `forall |x: Nat| p` (`logic.decide.range`).
pub(super) struct Bound {
    /// Every `x` for which `p` says anything is below it.
    pub end: Tm,
    /// The proof of `(x < end -> False) -> p`.
    pub out: Tm,
}

impl Bound {
    /// The bound of `x`, a named variable, in the body `p` of its `forall`:
    /// the first `&&` part of the premise that is `x < e` or `x <= e` for an
    /// `e` that names neither `x` nor what is bound after it.
    pub fn of(st: &mut Store, x: Tm, p: Tm, open: &mut Open) -> Option<Bound> {
        // each with its type
        let mut binders: Vec<(Tm, Tm)> = vec![];
        let mut p = bare(st, p);
        loop {
            let (premise, body) = pi(st, p)?;
            let y = open.var(st);
            let rest = instantiate(st, body, y);
            let ty = unmarked(st, premise);
            binders.push((y, ty));
            p = bare(st, rest);
            if is_const(st, ty, "Nat") {
                continue;
            }
            let within = Part {
                x,
                later: binders.iter().map(|(y, _)| *y).collect(),
            };
            let (end, below) = within.of(st, premise, y, open)?;
            // `x < end` is false, so the premise is
            let no = open.var(st);
            let p = unmarked(st, p);
            let falsity = mk::app(st, no, below);
            let mut out = tm!(st, ["False.elim" @[0] p falsity]);
            for &(y, ty) in binders.iter().rev() {
                let body = close(st, y, out);
                out = mk::lam(st, ty, body);
            }
            let less = tm!(st, ["Nat.le" ["Nat.succ" x] end]);
            let outside = not(st, less);
            let out = close(st, no, out);
            return Some(Bound {
                out: mk::lam(st, outside, out),
                end,
            });
        }
    }
}

/// Where a premise is searched for the bound of `x`.
struct Part {
    x: Tm,
    /// The variables bound after it, which the bound does not name.
    later: Vec<Tm>,
}

impl Part {
    /// The bound that `p` gives, and the proof of `x < end` from `proof`, one
    /// of `p`.
    fn of(&self, st: &mut Store, p: Tm, proof: Tm, open: &mut Open) -> Option<(Tm, Tm)> {
        let p = bare(st, p);
        let x = self.x;
        match spine(st, p)? {
            ("Nat.le", _, args) => {
                let &[a, e] = &args[..] else {
                    return None;
                };
                if any(st, e, &mut |y| y == x || self.later.contains(&y)) {
                    return None;
                }
                if a == tm!(st, ["Nat.succ" x]) {
                    return Some((e, proof));
                }
                (a == x).then(|| {
                    let below = tm!(st, ["Nat.succ_le_succ" x e proof]);
                    (tm!(st, ["Nat.succ" e]), below)
                })
            }
            ("And", _, args) => {
                let &[p, q] = &args[..] else {
                    return None;
                };
                let (left, right) = (unmarked(st, p), unmarked(st, q));
                let first = tm!(st, ["And.left" left right proof]);
                let second = tm!(st, ["And.right" left right proof]);
                if let Some(found) = self.of(st, p, first, open) {
                    return Some(found);
                }
                // a right side that may use the left one
                if let Some((domain, body)) = pi(st, bare(st, q))
                    && unmarked(st, domain) == left
                {
                    let y = open.var(st);
                    let inner = Part {
                        x,
                        later: self.later.iter().copied().chain([y]).collect(),
                    };
                    let body = instantiate(st, body, y);
                    let proof = mk::app(st, second, first);
                    // a proof that the bound still needs may use the left
                    // side
                    return inner
                        .of(st, body, proof, open)
                        .filter(|(end, _)| !has_hole(st, *end));
                }
                self.of(st, q, second, open)
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::decisions;
    use super::super::holes::unshift;
    use super::super::search::{self, has_type};
    use super::super::trees::{bool_const, konst, prop};
    use super::{Constructors, Declarations, at, decide, named, t};
    use proverb_core::chapter13 as c;
    use proverb_core::chapter13::TmTree as Tm;
    use proverb_core::chapter13::snaps::Eliminator;
    use proverb_core::chapter13::tree::{
        app, apps, bool_ty, bound, eq, lam, nat, nat_le, nat_lt, not_prop, pi, var,
    };
    use std::sync::Arc;

    /// `test::Tree`, a leaf or a node of two trees and a number.
    struct Program;

    impl Declarations for Program {
        fn constructors(&self, name: &str, _: Eliminator) -> Option<Constructors> {
            match name {
                "Bool" => Some(Constructors::bool()),
                "test::Tree" => Some(Constructors {
                    params: 0,
                    fields: vec![vec![], vec![true, false, true]],
                }),
                _ => None,
            }
        }
        fn decidable(&self, _: &str) -> bool {
            false
        }
        fn decided_by(&self, _: &str) -> Option<&str> {
            None
        }
        fn logic_fn(&self, name: &str) -> bool {
            name == "test::opaque"
        }
    }

    fn program() -> c::Program {
        let lower = |t: &Tm| c::tree::lower_closed(t).expect("a closed term");
        let tree = || konst("test::Tree");
        let node = pi(tree(), pi(konst("Nat"), pi(tree(), tree())));
        let ctor = |name: &str, ty: Tm| proverb_core::proof_kernel::Ctor {
            name: format!("test::Tree.{name}"),
            r#type: lower(&ty),
        };
        let mut program = c::prelude().clone();
        program
            .inductives
            .push(proverb_core::proof_kernel::Inductive {
                group: vec![],
                level_params: 0,
                name: "test::Tree".into(),
                params: 0,
                after: None,
                r#type: lower(&Tm::Sort { u: 1.into() }),
                ctors: vec![ctor("Leaf", tree()), ctor("Node", node)],
            });
        program
    }

    fn and(p: Tm, q: Tm) -> Tm {
        apps(konst("And"), [p, q])
    }

    /// `d === value`.
    fn is(d: &Tm, value: bool) -> Tm {
        eq(bool_ty(), d.clone(), bool_const(value))
    }

    fn or(p: Tm, q: Tm) -> Tm {
        apps(konst("Or"), [p, q])
    }

    fn into_prop(of: Tm, taken: Option<Tm>) -> Tm {
        let sort = Tm::Sort { u: 0.into() };
        lam(
            of,
            match taken {
                Some(ty) => pi(ty, sort),
                None => sort,
            },
        )
    }

    /// `below(n, h)`, a number that needs its proof `h : n < m` to be one.
    fn less_than(n: Tm, h: Tm) -> Tm {
        // `(fun _: n < m => n) h`, so that `h` is used
        app(
            lam(
                nat_lt(n.clone(), var("m")),
                super::super::holes::shift(&n, 1),
            ),
            h,
        )
    }

    /// Every form, alone and nested: the reader gives the proposition back,
    /// and the kernel accepts the proof that the `bool` decides it.
    #[test]
    fn a_decision_is_of_the_proposition_read_and_its_proof_checks() {
        let program = program();
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, &program);
        assert!(k.admission_error().is_none(), "{:?}", k.admission_error());
        let (n, m, b, t) = (|| var("n"), || var("m"), || var("b"), || var("t"));
        let is_b = || eq(bool_ty(), b(), c::tree::c("Bool.true", &[]));
        let within = || nat_lt(n(), m());
        // `n < m && below(n, _) <= 3`, and its like
        let small = |h: Tm| nat_le(less_than(n(), h), nat(3));
        let implies = |p: Tm, q: Tm| pi(p, super::super::holes::shift(&q, 1));
        let forms = |p: Tm, q: Tm| {
            vec![
                not_prop(p.clone()),
                and(p.clone(), q.clone()),
                or(p.clone(), q.clone()),
                implies(p.clone(), q.clone()),
                and(implies(p.clone(), q.clone()), implies(q, p)),
            ]
        };
        let mut props = vec![
            konst("True"),
            konst("False"),
            is_b(),
            eq(bool_ty(), b(), var("d")),
            and(within(), pi(within(), small(bound(0)))),
            pi(within(), small(bound(0))),
            // `!(n < m) || ..`: the right side is under a proof of `!!(n < m)`
            or(
                not_prop(within()),
                pi(not_prop(not_prop(within())), nat_le(n(), nat(4))),
            ),
            Tm::LetE {
                ty: Arc::new(konst("Nat")),
                value: Arc::new(n()),
                body: Arc::new(nat_le(bound(0), m())),
            },
            // `if b { n < m } else { false }`, each branch under its fact
            apps(
                c::tree::c("Bool.rec", &[1]),
                [
                    into_prop(bool_ty(), Some(eq(bool_ty(), b(), bound(0)))),
                    lam(is(&b(), false), konst("False")),
                    lam(is(&b(), true), within()),
                    b(),
                    apps(c::tree::c("Eq.refl", &[1]), [bool_ty(), b()]),
                ],
            ),
            // `all(t)`: `match t { Leaf => true, Node(l, x, r) => all(l) && x <= 3 && all(r) }`
            apps(
                c::tree::c("test::Tree.rec", &[1]),
                [
                    into_prop(konst("test::Tree"), None),
                    konst("True"),
                    [konst("test::Tree"), konst("Nat"), konst("test::Tree")]
                        .into_iter()
                        .chain([Tm::Sort { u: 0.into() }, Tm::Sort { u: 0.into() }])
                        .rev()
                        .fold(
                            and(and(bound(1), nat_le(bound(3), nat(3))), bound(0)),
                            |b, ty| lam(ty, b),
                        ),
                    t(),
                ],
            ),
        ];
        let nested: Vec<_> = props
            .iter()
            .flat_map(|p| [forms(p.clone(), within()), forms(within(), p.clone())])
            .flatten()
            .collect();
        props.extend(nested);
        let ranges = [
            // `forall |i| i < n ==> P`, `i <= n`, and `a <= i < n`
            |p: Tm| implies_at(nat_lt(bound(0), var("n")), p),
            |p: Tm| implies_at(nat_le(bound(0), var("n")), p),
            |p: Tm| {
                implies_at(
                    and(nat_le(var("m"), bound(0)), nat_lt(bound(0), var("n"))),
                    p,
                )
            },
        ];
        fn implies_at(premise: Tm, p: Tm) -> Tm {
            pi(konst("Nat"), pi(premise, p))
        }
        for range in ranges {
            props.push(range(nat_le(bound(1), nat(5))));
            props.push(range(and(nat_le(bound(1), nat(5)), within())));
            let inner = range(nat_le(bound(1), nat(5)));
            props.push(range(super::super::holes::shift(&inner, 2)));
        }
        // `forall |i, j| i < n && j <= i ==> j < n`
        props.push(pi(
            konst("Nat"),
            pi(
                konst("Nat"),
                pi(
                    and(nat_lt(bound(1), n()), nat_le(bound(0), bound(1))),
                    nat_lt(bound(1), n()),
                ),
            ),
        ));
        // the bound in the right side of a `&&` that may use its left one
        props.push(pi(
            konst("Nat"),
            pi(
                and(within(), pi(within(), nat_lt(bound(1), n()))),
                nat_le(bound(1), nat(5)),
            ),
        ));
        let context: Vec<_> = [
            ("n", konst("Nat")),
            ("m", konst("Nat")),
            ("b", bool_ty()),
            ("d", bool_ty()),
            ("t", konst("test::Tree")),
        ]
        .into_iter()
        .map(|(x, ty)| (x.to_string(), prop(st, &ty)))
        .collect();
        for p in &props {
            let d = decide(&Program, p).unwrap_or_else(|e| panic!("{p:?}: {e:?}"));
            assert_eq!(d.prop, *p);
            assert!(!d.bool.any_var(&|x| x.starts_with('$')), "{p:?}");
            // the same where the variables are those of binders around it
            let around: Vec<_> = (0..)
                .zip(&context)
                .map(|(i, (x, _))| (x.clone(), i))
                .collect();
            let inner = decide(&Program, &p.bind_names(&around, 0)).expect("a decider");
            assert_eq!(inner.bool, d.bool.bind_names(&around, 0), "{p:?}");
            assert_eq!(inner.proof, d.proof.bind_names(&around, 0), "{p:?}");
            let ty = apps(konst("Bool.Decides"), [d.bool.clone(), d.prop]);
            let ty = prop(st, &ty);
            let proof = c::tree::id(st, &d.proof);
            assert!(has_type(&k, st, &context, proof, &ty), "{p:?}");
            // the `bool` of any form is read back as the proposition, known
            // or to be proved
            let bool = c::tree::id(st, &d.bool);
            if !decisions::is_connective(&k, st, bool) {
                continue;
            }
            let h = c::tree::id(st, &var("h"));
            for value in [true, false] {
                let given = prop(st, &is(&d.bool, value));
                let mut l = context.clone();
                l.push(("h".to_string(), given.clone()));
                let facts = decisions::facts(&k, st, bool, value, h);
                assert!(!facts.is_empty(), "{p:?} is {value}");
                let says = if value {
                    p.clone()
                } else {
                    not_prop(p.clone())
                };
                let says = c::tree::id(st, &says);
                assert!(
                    facts.iter().any(|(_, u)| *u == says) || through_not(p),
                    "{p:?} is {value}"
                );
                for (proof, u) in facts {
                    let u = search::prop(u);
                    assert!(has_type(&k, st, &l, proof, &u), "{p:?} is {value}");
                }
                let goal = decisions::to_prove(&k, st, bool, value).expect("a decider");
                l.last_mut().expect("the fact").1 = search::prop(goal.said(st, value));
                let proof = goal.goal(st, value, h);
                assert!(has_type(&k, st, &l, proof, &given), "{p:?} from {value}");
            }
        }
    }

    /// Whether what a fact says of `p` is written another way: `!q` is `true`
    /// where `q` is `false`, and `p ==> q` is also `!p || q`.
    fn through_not(p: &Tm) -> bool {
        match p {
            Tm::Pi { domain, body } => {
                **body == konst("False")
                    || **domain != konst("Nat") && unshift(body, 1).is_some()
                    || through_not(body)
            }
            Tm::App { f, a } => through_not(f) || through_not(a),
            Tm::Lam { body, .. } => through_not(body),
            _ => false,
        }
    }

    /// What has no decider, and the part that is named for it.
    #[test]
    fn what_is_undecided_is_named() {
        let at = |i: u32, p: Tm| at(t::NodeId(i), p);
        let n = || var("n");
        let forall = |premise: Tm, p: Tm| {
            let body = pi(at(2, premise), at(3, p));
            at(1, pi(konst("Nat"), named("i", body)))
        };
        let le = |a: Tm, b: Tm| nat_le(a, b);
        let unbounded = |x: &str| format!("Unbounded(Some({x:?}))");
        let cases = [
            (at(7, var("p")), 7, "Form".to_string()),
            (
                at(
                    1,
                    and(
                        at(2, le(n(), nat(3))),
                        at(3, app(konst("test::opaque"), n())),
                    ),
                ),
                3,
                "Fn(\"test::opaque\")".to_string(),
            ),
            (
                forall(le(n(), bound(0)), le(bound(1), n())),
                1,
                unbounded("i"),
            ),
            // the bound mentions the variable
            (
                forall(le(bound(0), bound(0)), le(bound(1), n())),
                1,
                unbounded("i"),
            ),
            (
                forall(le(bound(0), n()), at(4, var("p"))),
                4,
                "Form".to_string(),
            ),
        ];
        for (p, node, why) in cases {
            let Err(e) = decide(&Program, &p) else {
                panic!("{p:?} has a decider");
            };
            assert_eq!(e.node, Some(t::NodeId(node)), "{p:?}");
            assert_eq!(format!("{:?}", e.why), why, "{p:?}");
        }
    }
}
