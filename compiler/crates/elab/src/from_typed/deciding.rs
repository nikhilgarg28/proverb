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

use super::decision::{
    After, Constructors, Decision, Into, Open, Recursor, close, has_hole, names, not,
};
use super::holes::{instantiate, unshift};
use super::opening::same_site;
use super::trees::{Decider, beta_head, konst, spine};
use proverb_core::chapter13::TmTree as Tm;
use proverb_core::chapter13::tree::{app, apps, c, lam, nat, var};
use proverb_typed as t;

/// The marks. No program and no prelude has a constant of these names.
const AT: &str = "$at";
const BY: &str = "$decided by";
const NAMED: &str = "$named";

fn mark(kind: &str, what: Tm, p: Tm) -> Tm {
    apps(konst(kind), [what, p])
}

/// `p`, written at `node`.
pub(super) fn at(node: t::NodeId, p: Tm) -> Tm {
    mark(AT, nat(u128::from(node.0)), p)
}

/// `p`, which the call `d` of a decider decides.
pub(super) fn decided_by(d: Tm, p: Tm) -> Tm {
    mark(BY, d, p)
}

/// The body `p` of a `forall` whose variable the program calls `x`.
pub(super) fn named(x: &str, p: Tm) -> Tm {
    mark(NAMED, konst(x), p)
}

/// The mark at the head of `t`: its kind, what it says, and the term in it.
fn marked(t: &Tm) -> Option<(&str, &Tm, &Tm)> {
    let Tm::App { f, a: p } = t else { return None };
    let Tm::App { f, a: what } = &**f else {
        return None;
    };
    match &**f {
        Tm::Const { name, .. } if [AT, BY, NAMED].contains(&name.as_str()) => Some((name, what, p)),
        _ => None,
    }
}

/// `t` without the marks at its head.
fn bare(mut t: &Tm) -> &Tm {
    while let Some((_, _, p)) = marked(t) {
        t = p;
    }
    t
}

/// `t` without its marks.
pub(super) fn plain(t: &Tm) -> Tm {
    without(t, &|_| true)
}

/// `t` as another declaration reads it: without the places that its parts
/// were written at.
pub(super) fn elsewhere(t: &Tm) -> Tm {
    without(t, &|kind| kind == AT)
}

/// Whether an equation in `t` is decided by an implementation, or a call by
/// the decider that its fn's proof states: what only a mark tells.
pub(super) fn has_evidence(t: &Tm) -> bool {
    super::holes::constants(t).contains(BY)
}

fn without(t: &Tm, drop: &dyn Fn(&str) -> bool) -> Tm {
    if let Some((kind, _, p)) = marked(t)
        && drop(kind)
    {
        return without(p, drop);
    }
    let go = |t: &Tm| Box::new(without(t, drop));
    match t {
        Tm::App { f, a } => Tm::App { f: go(f), a: go(a) },
        Tm::Lam { domain, body } => Tm::Lam {
            domain: go(domain),
            body: go(body),
        },
        Tm::Pi { domain, body } => Tm::Pi {
            domain: go(domain),
            body: go(body),
        },
        Tm::LetE { ty, value, body } => Tm::LetE {
            ty: go(ty),
            value: go(value),
            body: go(body),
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
    /// The constructors of the inductive type `name`.
    fn constructors(&self, name: &str) -> Option<Constructors>;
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
        None => super::lifted::stated_by(path).unwrap_or(path).to_string(),
    }
}

/// The decision of the proposition `p`, which may have marks.
pub(super) fn decide(env: &dyn Declarations, p: &Tm) -> R {
    let (p, outside) = Open::outside(p);
    let d = Reader(env).decide(&p, &mut Open::default())?;
    let bind = |t: Tm| match outside.as_slice() {
        [] => t,
        outside => t.bind_names(outside, 0),
    };
    Ok(Decision {
        prop: bind(d.prop),
        bool: bind(d.bool),
        proof: bind(d.proof),
    })
}

/// The decision of the proposition `p`, in which the variable `h` stands for
/// the calls of the fn that states `p` in its own body. The decision names the
/// versions of `h` ([`super::decision::version`]).
pub(super) fn decide_with(env: &dyn Declarations, p: &Tm, h: &str) -> R {
    let d = Reader(env).decide(p, &mut Open::with(h))?;
    // a use of `h` that is no decision
    if [&d.prop, &d.bool, &d.proof].iter().any(|t| names(t, h)) {
        return Err(Why::Form.into());
    }
    Ok(d)
}

struct Reader<'e>(&'e dyn Declarations);

impl Reader<'_> {
    fn decide(&self, p: &Tm, open: &mut Open) -> R {
        match marked(p) {
            Some((AT, node, p)) => {
                let node = match node {
                    Tm::Nat { n } => n.parse().ok().map(t::NodeId),
                    _ => None,
                };
                return self.decide(p, open).map_err(|e| Undecided {
                    node: e.node.or(node),
                    ..e
                });
            }
            Some((BY, d, p)) => {
                let by = Decider::call(d).ok_or(Why::Form)?;
                return Ok(leaf(by, plain(p)));
            }
            Some((_, _, p)) => return self.decide(p, open),
            None => {}
        }
        match p {
            Tm::Pi { domain, body } => self.pi(domain, body, open),
            Tm::LetE { ty, value, body } => {
                let x = open.name();
                let decided = self.decide(&instantiate(body, &var(&x)), open)?;
                Ok(Decision::after_let(&x, ty, value, decided))
            }
            Tm::App { .. } if matches!(head(p), Tm::Lam { .. }) => {
                self.decide(&beta_head(p.clone()), open)
            }
            Tm::App { .. } | Tm::Const { .. } | Tm::Var { .. } => self.applied(p, open),
            _ => Err(Why::Form.into()),
        }
    }

    /// `Π _: domain. body`: `!p`, `p ==> q`, or `forall |i: Nat| q`.
    fn pi(&self, domain: &Tm, body: &Tm, open: &mut Open) -> R {
        if let Some((NAMED, x, body)) = marked(body) {
            let x = match x {
                Tm::Const { name, .. } => Some(name.clone()),
                _ => None,
            };
            return self.forall(domain, x, body, open);
        }
        if *domain == konst("Nat") {
            return self.forall(domain, None, body, open);
        }
        let p = self.decide(domain, open)?;
        if *bare(body) == konst("False") {
            return Ok(Decision::not(p));
        }
        if !has_hole(body)
            && let Some(q) = unshift(body, 1)
        {
            return Ok(Decision::implies(p, self.decide(&q, open)?));
        }
        self.after(After::Implies, p, body, open)
    }

    /// The connective `form` of `left` and `body`, the right side under a
    /// proof of what the left leaves it to know.
    fn after(&self, form: After, left: Decision, body: &Tm, open: &mut Open) -> R {
        let x = open.name();
        let right = self.decide(&instantiate(body, &var(&x)), open)?;
        Ok(Decision::after(form, left, &x, right))
    }

    fn forall(&self, domain: &Tm, name: Option<String>, body: &Tm, open: &mut Open) -> R {
        if *domain != konst("Nat") {
            return Err(Why::Form.into());
        }
        let x = open.name();
        let body = instantiate(body, &var(&x));
        let bound = Bound::of(&x, &body, open).ok_or(Why::Unbounded(name))?;
        let p = self.decide(&body, open)?;
        Ok(Decision::below(&bound.end, &x, p, &bound.out))
    }

    /// A constant or a variable at its arguments.
    fn applied(&self, p: &Tm, open: &mut Open) -> R {
        if let Some(d) = open.hypothesis(p) {
            return Ok(d);
        }
        let (name, levels, args) = spine(p).ok_or(Why::Form)?;
        match (name, args.as_slice()) {
            ("True", []) => return Ok(Decision::known(true)),
            ("False", []) => return Ok(Decision::known(false)),
            ("And", &[p, q]) => {
                return match both_ways(p, q) {
                    Some((p, q)) => {
                        Ok(Decision::iff(self.decide(p, open)?, self.decide(&q, open)?))
                    }
                    None => self.two(After::And, p, q, open),
                };
            }
            ("Or", &[p, q]) => return self.two(After::Or, p, q, open),
            ("Eq", &[ty, a, b]) if levels == [1] && *ty == konst("Bool") => {
                return Ok(Decision::same(a, b));
            }
            _ => {}
        }
        if let Some(by) = Decider::of(p) {
            return Ok(leaf(by, p.clone()));
        }
        if self.0.decidable(name) {
            let args = args.iter().map(|a| (*a).clone());
            let d = apps(konst(&decider_name(name)), args);
            let by = Decider::call(&d).ok_or(Why::Form)?;
            return Ok(leaf(by, p.clone()));
        }
        if let Some(rec) = Recursor::read(p, Into::Prop, |name| self.0.constructors(name)) {
            let decided = rec.decision(open, |open, body| self.decide(body, open))?;
            return decided.ok_or(Why::Form.into());
        }
        let why = match self.0.decided_by(name) {
            Some(proof) => Why::Bounds(name.to_string(), proof.to_string()),
            None if self.0.logic_fn(name) => Why::Fn(name.to_string()),
            None => Why::Form,
        };
        Err(why.into())
    }

    /// `And p q` or `Or p q`. A right side that may use what `p` leaves it to
    /// know is one under a proof of that.
    fn two(&self, form: After, p: &Tm, q: &Tm, open: &mut Open) -> R {
        let left = self.decide(p, open)?;
        if let Tm::Pi { domain, body } = bare(q)
            && plain(domain) == left.said(form.at())
        {
            return self.after(form, left, body, open);
        }
        let right = self.decide(q, open)?;
        Ok(match form {
            After::Or => Decision::or(left, right),
            _ => Decision::and(left, right),
        })
    }
}

/// `p` and `q` of `p <==> q`, which is `(p ==> q) && (q ==> p)`.
fn both_ways<'t>(to: &'t Tm, back: &Tm) -> Option<(&'t Tm, Tm)> {
    let (Tm::Pi { domain: p, body: q }, Tm::Pi { domain, body }) = (bare(to), bare(back)) else {
        return None;
    };
    let q = unshift(q, 1)?;
    let same = |a: &Tm, b: &Tm| same_site(&plain(a), &plain(b));
    (same(&q, domain) && same(p, &unshift(body, 1)?)).then_some((p, q))
}

/// The head of an application.
fn head(mut t: &Tm) -> &Tm {
    while let Tm::App { f, .. } = t {
        t = f;
    }
    t
}

/// The decision by a decider that has lemmas.
fn leaf(by: Decider<'_>, prop: Tm) -> Decision {
    Decision::of(by.term(), prop, |h| by.sound(h), |h| by.refute(h))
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
    pub fn of(x: &str, p: &Tm, open: &mut Open) -> Option<Bound> {
        let mut binders: Vec<(String, Tm)> = vec![];
        let mut p = bare(p).clone();
        loop {
            let Tm::Pi { domain, body } = &p else {
                return None;
            };
            let y = open.name();
            let (premise, rest) = ((**domain).clone(), instantiate(body, &var(&y)));
            let ty = plain(&premise);
            binders.push((y.clone(), ty.clone()));
            p = bare(&rest).clone();
            if ty == konst("Nat") {
                continue;
            }
            let within = Part {
                x,
                later: binders.iter().map(|(y, _)| y.clone()).collect(),
            };
            let (end, below) = within.of(&premise, var(&y), open)?;
            // `x < end` is false, so the premise is
            let no = open.name();
            let out = apps(c("False.elim", &[0]), [plain(&p), app(var(&no), below)]);
            let out = binders
                .iter()
                .rev()
                .fold(out, |t, (y, ty)| lam(ty.clone(), close(y, &t)));
            let outside = not(&less(x, &end));
            return Some(Bound {
                out: lam(outside, close(&no, &out)),
                end,
            });
        }
    }
}

/// `x < end`.
fn less(x: &str, end: &Tm) -> Tm {
    apps(
        konst("Nat.le"),
        [app(konst("Nat.succ"), var(x)), end.clone()],
    )
}

/// Where a premise is searched for the bound of `x`.
struct Part<'x> {
    x: &'x str,
    /// The variables bound after it, which the bound does not name.
    later: Vec<String>,
}

impl Part<'_> {
    /// The bound that `p` gives, and the proof of `x < end` from `proof`, one
    /// of `p`.
    fn of(&self, p: &Tm, proof: Tm, open: &mut Open) -> Option<(Tm, Tm)> {
        match spine(bare(p))? {
            ("Nat.le", _, args) => {
                let &[a, e] = args.as_slice() else {
                    return None;
                };
                if e.any_var(&|y| y == self.x || self.later.iter().any(|z| y == z)) {
                    return None;
                }
                let x = var(self.x);
                if *a == app(konst("Nat.succ"), x.clone()) {
                    return Some((e.clone(), proof));
                }
                (*a == x).then(|| {
                    let below = apps(konst("Nat.succ_le_succ"), [x, e.clone(), proof]);
                    (app(konst("Nat.succ"), e.clone()), below)
                })
            }
            ("And", _, args) => {
                let &[p, q] = args.as_slice() else {
                    return None;
                };
                let props = [plain(p), plain(q)];
                let side = |side: &str| app(apps(konst(side), props.clone()), proof.clone());
                if let Some(found) = self.of(p, side("And.left"), open) {
                    return Some(found);
                }
                match bare(q) {
                    // a right side that may use the left one
                    Tm::Pi { domain, body } if plain(domain) == props[0] => {
                        let y = open.name();
                        let inner = Part {
                            x: self.x,
                            later: self.later.iter().cloned().chain([y.clone()]).collect(),
                        };
                        let proof = app(side("And.right"), side("And.left"));
                        // a proof that the bound still needs may use the left
                        // side
                        inner
                            .of(&instantiate(body, &var(&y)), proof, open)
                            .filter(|(end, _)| !has_hole(end))
                    }
                    q => self.of(q, side("And.right"), open),
                }
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::decisions;
    use super::super::search::{self, has_type};
    use super::super::trees::prop;
    use super::*;
    use proverb_core::chapter13 as c;
    use proverb_core::chapter13::tree::{bool_ty, bound, eq, nat_le, nat_lt, not_prop, pi};

    /// `test::Tree`, a leaf or a node of two trees and a number.
    struct Program;

    impl Declarations for Program {
        fn constructors(&self, name: &str) -> Option<Constructors> {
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
                name: "test::Tree".into(),
                params: 0,
                after: None,
                r#type: lower(&Tm::Sort { u: 1 }),
                ctors: vec![ctor("Leaf", tree()), ctor("Node", node)],
            });
        program
    }

    fn and(p: Tm, q: Tm) -> Tm {
        apps(konst("And"), [p, q])
    }

    fn or(p: Tm, q: Tm) -> Tm {
        apps(konst("Or"), [p, q])
    }

    fn into_prop(of: Tm, taken: Option<Tm>) -> Tm {
        let sort = Tm::Sort { u: 0 };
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
                ty: Box::new(konst("Nat")),
                value: Box::new(n()),
                body: Box::new(nat_le(bound(0), m())),
            },
            // `if b { n < m } else { false }`, each branch under its fact
            apps(
                c("Bool.rec", &[1]),
                [
                    into_prop(bool_ty(), Some(eq(bool_ty(), b(), bound(0)))),
                    lam(super::super::decision::is(&b(), false), konst("False")),
                    lam(super::super::decision::is(&b(), true), within()),
                    b(),
                    apps(c("Eq.refl", &[1]), [bool_ty(), b()]),
                ],
            ),
            // `all(t)`: `match t { Leaf => true, Node(l, x, r) => all(l) && x <= 3 && all(r) }`
            apps(
                c("test::Tree.rec", &[1]),
                [
                    into_prop(konst("test::Tree"), None),
                    konst("True"),
                    [konst("test::Tree"), konst("Nat"), konst("test::Tree")]
                        .into_iter()
                        .chain([Tm::Sort { u: 0 }, Tm::Sort { u: 0 }])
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
                let given = prop(st, &super::super::decision::is(&d.bool, value));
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
                let proof = goal.goal(st, value, h).expect("a proof");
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
