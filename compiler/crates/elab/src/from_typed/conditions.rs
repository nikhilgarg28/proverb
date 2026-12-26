//! The conditions of run-time code: every `if`, `while`, link of a `let`
//! chain and match guard puts what its condition came to in scope here, and
//! nowhere else (`logic.facts.flow`).
//!
//! `if a && b { T } else { E }` is elaborated as the tests that decide it,
//! `a` and then `b`, and not as a case on the `bool` they come to, which
//! would keep no fact of either. `T`, which one path reaches, stands on that
//! path and knows `a` and `b`. `E`, which a path reaches from each test, is a
//! join point, so that its code is written once; each path to it passes the
//! proof of what the whole condition came to there, `!(a && b)`. `a || b` is
//! the same with the branches exchanged. Of a single test, one path reaches
//! each branch.

use super::logic::Sort;
use super::*;
use proverb_core::chapter13::TmTree;
use proverb_core::chapter13::terms::mk;
use proverb_core::chapter13::tree as tr;

/// The operands of a condition's outermost `!`, or its outermost `&&` or
/// `||`.
enum Parts<'e> {
    Not(&'e t::Expr),
    Pair {
        and: bool,
        first: &'e t::Expr,
        /// `(h: a) && b`: `h` proves in `b` what `a` came to
        /// (`logic.facts.flow.named`).
        name: Option<t::LocalId>,
        second: &'e t::Expr,
    },
}

/// `e` taken apart; none for a single test. The typed tree writes `a && b`
/// as `if a { b } else { false }` and `a || b` as `if a { true } else { b }`.
fn parts(e: &t::Expr) -> Option<Parts<'_>> {
    let literal = |e: &t::Expr| match &e.kind {
        t::ExprKind::Lit(t::Lit::Bool(v)) => Some(*v),
        _ => None,
    };
    match &e.kind {
        t::ExprKind::Prim {
            op: t::PrimOp::Not,
            args,
            ..
        } => match &args[..] {
            [a] => Some(Parts::Not(a)),
            _ => None,
        },
        t::ExprKind::If {
            cond,
            then,
            els: Some(els),
            name,
        } if then.stmts.is_empty() => {
            let tail = then.tail.as_deref()?;
            let (and, second) = if literal(els) == Some(false) {
                (true, tail)
            } else if literal(tail) == Some(true) {
                (false, &**els)
            } else {
                return None;
            };
            Some(Parts::Pair {
                and,
                first: cond,
                name: *name,
                second,
            })
        }
        _ => None,
    }
}

/// Whether more than one test decides `e`.
fn compound(e: &t::Expr) -> bool {
    match parts(e) {
        Some(Parts::Not(a)) => compound(a),
        Some(Parts::Pair { .. }) => true,
        None => false,
    }
}

/// The value a condition has on one path only, every test of it having gone
/// one way: `true` for `a && b`, `false` for `a || b`, and either for a single
/// test.
fn one_way(e: &t::Expr) -> bool {
    match parts(e) {
        Some(Parts::Not(a)) => !one_way(a),
        Some(Parts::Pair { and, .. }) => and,
        None => true,
    }
}

/// Whether a condition comes to `value` on one path, whose tests are all
/// known there. Elsewhere paths meet, and what they know of it is what it
/// states.
fn on_one_path(e: &t::Expr, value: bool) -> bool {
    match parts(e) {
        Some(Parts::Not(a)) => on_one_path(a, !value),
        Some(Parts::Pair {
            and, first, second, ..
        }) => and == value && on_one_path(first, value) && on_one_path(second, value),
        None => true,
    }
}

/// A fact that a path has where a condition stands on it: `x`, a proof of `p`.
type Known = (String, c::Tm);

/// A condition with what it states. The propositions and proofs of a long
/// condition repeat those of its parts, which the store holds once.
struct Condition<'e> {
    /// The proposition, as a name of the condition proves it
    /// (`ops.match.named`); none when the condition reads a value that is
    /// not a place, such as a call's.
    states: Option<c::Tm>,
    form: Form<'e>,
}

enum Form<'e> {
    /// A `matches!` that states a proposition: a `match` that branches on it
    /// ([`Body::test_pattern`]).
    Matches(&'e t::Expr),
    /// A single test and the proposition it states; its value, where that
    /// is made already ([`Body::first_test`]).
    Test(&'e t::Expr, Option<c::Tm>, Option<c::Operand>),
    Not(Box<Condition<'e>>),
    Pair {
        and: bool,
        first: Box<Condition<'e>>,
        name: Option<(t::LocalId, t::NodeId)>,
        second: Box<Condition<'e>>,
        /// What `second` calls the proof of what `first` came to, where it
        /// states nothing without one: in `i < v.len() && v[i] < 5`, the
        /// index is in bounds by it.
        by: Option<String>,
    },
}

impl Condition<'_> {
    /// The proposition that it came to `value`.
    fn outcome(&self, st: &mut Store, value: bool) -> Option<c::Tm> {
        let p = self.states?;
        Some(if value { p } else { not(st, p) })
    }

    /// Whether it can fail to come to `on` in more than one way, each a path
    /// of its own.
    fn often_not(&self, on: bool) -> bool {
        match &self.form {
            Form::Test(..) | Form::Matches(_) => false,
            Form::Not(a) => a.often_not(!on),
            Form::Pair { and, second, .. } => *and == on || second.often_not(on),
        }
    }

    /// Of a pair, its connective and what its operands state. An operand
    /// `b` that states something only by what `a` came to is `a -> b` there,
    /// and `!a -> b` in `a || b`, as logic writes it (`logic.facts.flow`).
    fn stated_pair(&self, st: &mut Store) -> Option<Stated> {
        let Form::Pair {
            and,
            first,
            second,
            by,
            ..
        } = &self.form
        else {
            return None;
        };
        let (a, b) = (first.states?, second.states?);
        let Some(x) = by else {
            return Some(Stated {
                and: *and,
                a,
                b,
                given: None,
            });
        };
        let given = if *and { a } else { not(st, a) };
        let x = st.sym(x);
        let under = c::terms::bind_names(st, b, &[(x, 0)], 0);
        Some(Stated {
            and: *and,
            a,
            b: mk::pi(st, given, under),
            given: Some(given),
        })
    }

    /// This condition where the proof `x` is `p`; without what it states,
    /// where there is none.
    fn by(&self, st: &mut Store, x: &str, p: Option<c::Tm>) -> Self {
        let sym = st.sym(x);
        let at = |st: &mut Store, t: Option<c::Tm>| Some(c::terms::subst(st, t?, &[(sym, p?)]));
        let states = at(st, self.states);
        let form = match &self.form {
            Form::Matches(e) if states.is_none() => Form::Test(e, None, None),
            Form::Matches(e) => Form::Matches(e),
            Form::Test(e, states, value) => Form::Test(e, at(st, *states), value.clone()),
            Form::Not(a) => Form::Not(Box::new(a.by(st, x, p))),
            Form::Pair {
                and,
                first,
                name,
                second,
                by,
            } => Form::Pair {
                and: *and,
                first: Box::new(first.by(st, x, p)),
                name: *name,
                second: Box::new(second.by(st, x, p)),
                by: by.clone(),
            },
        };
        Self { states, form }
    }

    /// The second operand of a pair, on a path where `p` proves what the
    /// first came to.
    fn second_by(&self, st: &mut Store, p: Option<c::Tm>) -> Option<Self> {
        match &self.form {
            Form::Pair {
                second,
                by: Some(x),
                ..
            } => Some(second.by(st, x, p)),
            _ => None,
        }
    }

    /// `a && b` is false, or `a || b` true, by `p`, the same of one operand.
    fn by_one(&self, st: &mut Store, is_first: bool, p: c::Tm) -> Option<c::Tm> {
        let Stated { and, a, b, given } = self.stated_pair(st)?;
        Some(if and {
            let side = if is_first { "And.left" } else { "And.right" };
            let pair = pair(st, "And", a, b);
            let whole = mk::bound(st, 0);
            let mut operand = lemma(st, side, &[a, b, whole]);
            if given.is_some() && !is_first {
                let first = lemma(st, "And.left", &[a, b, whole]);
                operand = mk::app(st, operand, first);
            }
            let never = mk::app(st, p, operand);
            mk::lam(st, pair, never)
        } else {
            let side = if is_first { "Or.inl" } else { "Or.inr" };
            let p = match given {
                Some(given) if !is_first => mk::lam(st, given, p),
                _ => p,
            };
            lemma(st, side, &[a, b, p])
        })
    }

    /// `a && b` is true, or `a || b` false, by the same of both operands.
    fn by_both(&self, st: &mut Store, p: c::Tm, q: c::Tm) -> Option<c::Tm> {
        let Stated { and, a, b, given } = self.stated_pair(st)?;
        Some(if and {
            let q = match given {
                Some(given) => mk::lam(st, given, q),
                None => q,
            };
            lemma(st, "And.intro", &[a, b, p, q])
        } else {
            let q = match given {
                Some(_) => {
                    let second = mk::bound(st, 0);
                    let second = mk::app(st, second, p);
                    let never = mk::app(st, q, second);
                    mk::lam(st, b, never)
                }
                None => q,
            };
            let either = pair(st, "Or", a, b);
            let never = mk::c(st, "False", &[]);
            let whole = mk::bound(st, 0);
            let never = lemma(st, "Or.elim", &[a, b, never, whole, p, q]);
            mk::lam(st, either, never)
        })
    }

    /// That `!a` came to `value`, by `p`, that `a` came to the other.
    fn by_negated(&self, st: &mut Store, value: bool, p: c::Tm) -> Option<c::Tm> {
        let Form::Not(a) = &self.form else {
            return None;
        };
        if value {
            return Some(p);
        }
        let denied = not(st, a.states?);
        let whole = mk::bound(st, 0);
        let never = mk::app(st, whole, p);
        Some(mk::lam(st, denied, never))
    }

    /// That a single test came to `value`, by `h`, the fact that its `bool`
    /// did, which its branch gives.
    fn by_test(&self, st: &mut Store, value: bool, h: &str) -> Option<c::Tm> {
        let Form::Test(_, Some(states), _) = &self.form else {
            return None;
        };
        let h = mk::var(st, h);
        tested(st, *states, value, h)
    }
}

/// What the operands of a pair state.
struct Stated {
    and: bool,
    a: c::Tm,
    /// As it stands in the pair, a function of a proof of `given` where that
    /// is some.
    b: c::Tm,
    given: Option<c::Tm>,
}

/// That the single test which states `states` came to `value`, by `h`, that
/// its `bool` did.
pub(super) fn tested(st: &mut Store, states: c::Tm, value: bool, h: c::Tm) -> Option<c::Tm> {
    // `x != y` states `!(x === y)`, and its `bool` is `!` of the one of `x == y`
    let (compared, negated) = match term::pi(st, states) {
        Some((equal, never)) if term::is_const(st, never, "False") => (equal, true),
        _ => (states, false),
    };
    let Some(decider) = deciders::of(st, compared) else {
        let [_, b, _] = term::eq_parts(st, states)?;
        return Some(match value {
            true => h,
            false => lemma(st, "Bool.eq_false.ne", &[b, h]),
        });
    };
    if !negated {
        return Some(match value {
            true => decider.sound(st, h),
            false => decider.refute(st, h),
        });
    }
    let h = lemma(st, &format!("Bool.not.{value}"), &[decider.term(), h]);
    Some(match value {
        true => decider.refute(st, h),
        // `!(x != y)` is `!!(x === y)`
        false => {
            let whole = mk::bound(st, 0);
            let equal = decider.sound(st, h);
            let never = mk::app(st, whole, equal);
            mk::lam(st, states, never)
        }
    })
}

pub(super) fn lemma(st: &mut Store, name: &str, args: &[c::Tm]) -> c::Tm {
    let lemma = mk::c(st, name, &[]);
    mk::apps(st, lemma, args.iter().copied())
}

/// `a && b` or `a || b`, as `connective`.
fn pair(st: &mut Store, connective: &str, a: c::Tm, b: c::Tm) -> c::Tm {
    lemma(st, connective, &[a, b])
}

pub(super) fn not(st: &mut Store, p: c::Tm) -> c::Tm {
    let never = mk::c(st, "False", &[]);
    mk::pi(st, p, never)
}

/// What the paths to a join point prove of the condition they tested.
enum Carried {
    /// A condition's [`Condition::outcome`]. It reads places that no test of
    /// it writes, so it is the same term on every path.
    Came(c::Tm),
    /// What a name proves of a condition that states no proposition, read
    /// again on each path, where the places it reads may differ.
    Named(TmTree),
}

/// Where a path has got to, for one that goes on from there.
struct Standing {
    flow: Flow,
    /// The current name of each kept binding (`logic.kept`).
    proofs: Vec<(t::LocalId, String)>,
    /// The scoped facts it has over those of the path it left.
    facts: Vec<(String, usize)>,
}

/// The tests of a condition, a path of their own that the current one goes
/// on as ([`Body::go_on`]).
struct Tests {
    path: Seg,
    end: Standing,
}

impl Tests {
    fn ended(&self) -> bool {
        self.path.tail.is_some()
    }
}

/// A condition to branch on, its first test's value made.
struct Asked<'e> {
    node: t::NodeId,
    cond: Condition<'e>,
    /// The value it has where its tests' own path goes on.
    on: bool,
    /// Proves in each branch what the condition came to there.
    name: Option<t::LocalId>,
    /// The branch for the other value is written on each path that reaches
    /// it, and not once at a join point.
    in_place: bool,
    /// What that branch knows at a join point, besides what `name` proves.
    knows: Knows,
    /// Whether the branches use a proof of what the condition came to.
    proved: bool,
}

/// What the branch at the join point of a condition's paths knows of it.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Knows {
    /// What the condition came to, and what every path to it knows.
    Outcome,
    Nothing,
}

/// The tests of a condition, with the branch that is not theirs to go on as.
struct Decided<T> {
    tests: Tests,
    /// That branch, where it is written once for several paths.
    shared: Option<Shared>,
    /// What each writing of it gave.
    outs: Vec<T>,
    /// The proof, where the tests go on, of what the condition came to.
    proof: Option<c::Tm>,
}

/// The branch of a compound condition that more than one path reaches.
struct Shared {
    j: String,
    listed: Vec<c::Listed>,
    params: Vec<(String, c::LogicalTy)>,
    /// What is saved for the kept bindings before its code, and where that
    /// starts.
    saved: Vec<(t::NodeId, Frame)>,
    start: Standing,
    path: Seg,
}

impl Shared {
    /// Its statement, which goes before the tests that jump to it, and what
    /// it writes.
    fn frame(self) -> (Frame, Writes) {
        let (arm, written) = self.path.arm();
        let mut code = self.saved;
        code.extend(arm.frames);
        let frame = Frame::Shared {
            j: self.j,
            listed: self.listed,
            params: self.params,
            body: close(code, arm.tail),
        };
        (frame, written)
    }
}

/// Whether `e` is a local or a part of one. An index that is given its proof
/// is not read again: the proof is written for where it stands.
fn place(e: &t::Expr) -> bool {
    use t::ExprKind as K;
    match &e.kind {
        K::Local(_) => true,
        K::Use { place: p, .. } | K::Field { base: p, .. } | K::Deref { base: p, via: None } => {
            place(p)
        }
        K::Index {
            base, proof: None, ..
        } => place(base),
        _ => false,
    }
}

impl Types<'_> {
    /// The proposition a condition states: of a single test, a comparison of
    /// numbers that the code computes from places ([`Self::number`]), a `bool`
    /// place, or that a place matches a pattern. Reading it runs nothing, so
    /// it says the same wherever those places keep their values.
    fn states(&self, e: &t::Expr, s: &mut logic::Scope) -> Option<TmTree> {
        use t::PrimOp as P;
        match parts(e) {
            Some(Parts::Not(a)) => return Some(tr::not_prop(self.states(a, s)?)),
            Some(Parts::Pair {
                and, first, second, ..
            }) => {
                let operands = [self.states(first, s)?, self.states(second, s)?];
                let connective = if and { "And" } else { "Or" };
                return Some(tr::apps(tr::c(connective, &[]), operands));
            }
            None => {}
        }
        match &e.kind {
            t::ExprKind::Prim {
                op: op @ (P::Eq | P::Ne | P::Lt | P::Le | P::Gt | P::Ge),
                args,
                ..
            } => {
                let [a, b] = &args[..] else { return None };
                let (sort, a) = self.number(a, s)?;
                let (other, b) = self.number(b, s)?;
                (sort == other).then(|| logic::compared(*op, sort, a, b))?
            }
            t::ExprKind::Matches {
                scrutinee,
                pat,
                guard,
            } if place(scrutinee) => {
                let ty = self.model_type(scrutinee.node, scrutinee.ty).ok()?;
                let value = self.model(scrutinee, s).ok()?;
                let prop = TmTree::Sort { u: 0 };
                let guard = &mut |s: &mut logic::Scope| match guard {
                    None => Ok(tr::c("True", &[])),
                    Some(g) => match self.states(g, s) {
                        Some(states) => Ok(states),
                        None => unsupported(g.node, "what this guard states"),
                    },
                };
                self.matched_prop(ty, value, pat, prop, s, guard).ok()
            }
            _ => {
                let (sort, b) = self.number(e, s)?;
                (sort == Sort::Bool).then(|| tr::eq(tr::bool_ty(), b, tr::c("Bool.true", &[])))
            }
        }
    }

    /// The model of a literal, of a local or a part of one, of a length, and
    /// of what primitive operations and casts make of those. Core gives the
    /// result of each as the term that logic writes for it, so a test of these
    /// values proves what it states by conversion. Two do not: a `-` of
    /// unsigned numbers, which in logic is an `Int`, and a cast from a signed
    /// type to an unsigned one.
    pub(super) fn number(&self, e: &t::Expr, s: &mut logic::Scope) -> Option<(Sort, TmTree)> {
        use t::ExprKind as K;
        let sort = self.model_sort(e.node, e.ty).ok()?;
        if !matches!(sort, Sort::Nat | Sort::Int | Sort::Bool) {
            return None;
        }
        let model = match &e.kind {
            K::Lit(l) => self.lit_at(e.node, e.ty, l).ok()?,
            K::Len { base } if place(base) => self.term(e, s).ok()?,
            K::Prim { op, args, .. } => match &args[..] {
                [a] if *op == t::PrimOp::Neg && sort == Sort::Int => {
                    let (_, a) = self.number(a, s)?;
                    tr::app(tr::c("Int.neg", &[]), a)
                }
                [a, b] => {
                    let ((_, a), (_, b)) = (self.number(a, s)?, self.number(b, s)?);
                    logic::arithmetic(op.in_logic()?, sort, a, b)?
                }
                _ => return None,
            },
            K::Cast { value, .. } => match (self.number(value, s)?, sort) {
                ((from, x), _) if from == sort => x,
                ((Sort::Nat, x), Sort::Int) => tr::int_of_nat(x),
                _ => return None,
            },
            _ if place(e) => self.model(e, s).ok()?,
            _ => return None,
        };
        Some((sort, model))
    }
}

/// What stands where a condition came to a value, given the value and, where
/// asked for, the proof of that.
type Branch<'b, 'f> = dyn FnMut(&mut Body<'b>, bool, Option<c::Tm>) -> R<()> + 'f;

impl<'b> Body<'b> {
    /// The condition `e`, with what it states where a proof of that is
    /// `wanted`. It stands where the facts `known` are.
    fn condition<'e>(
        &mut self,
        e: &'e t::Expr,
        wanted: bool,
        known: &mut Vec<Known>,
    ) -> Condition<'e> {
        let Some(parts) = parts(e) else {
            // a pattern's branches know nothing of it but what it states
            let pattern = matches!(e.kind, t::ExprKind::Matches { .. });
            let states = (wanted || pattern).then(|| self.states(e, known)).flatten();
            let form = match pattern && states.is_some() {
                true => Form::Matches(e),
                false => Form::Test(e, states, None),
            };
            return Condition { states, form };
        };
        match parts {
            Parts::Not(a) => {
                let a = self.condition(a, wanted, known);
                Condition {
                    states: a.states.map(|a| not(self.st, a)),
                    form: Form::Not(Box::new(a)),
                }
            }
            Parts::Pair {
                and,
                first,
                name,
                second,
            } => {
                let name = name.map(|h| (h, first.node));
                let a = self.condition(first, wanted || name.is_some(), known);
                let x = format!("left.{}", known.len());
                let b = match a.states {
                    Some(p) => {
                        let p = if and { p } else { not(self.st, p) };
                        known.push((x.clone(), p));
                        let b = self.condition(second, wanted, known);
                        known.pop();
                        b
                    }
                    // the pair states nothing then
                    None => self.condition(second, false, known),
                };
                let by = b
                    .states
                    .is_some_and(|b| c::terms::any_var(self.st, b, &|y| y == x));
                let mut whole = Condition {
                    states: None,
                    form: Form::Pair {
                        and,
                        first: Box::new(a),
                        name,
                        second: Box::new(b),
                        by: by.then_some(x),
                    },
                };
                let stated = whole.stated_pair(self.st);
                let connective = if and { "And" } else { "Or" };
                whole.states = stated.map(|s| pair(self.st, connective, s.a, s.b));
                whole
            }
        }
    }

    /// Make the value of a single test before its paths part, so that what it
    /// needs is made and ended once.
    fn first_test(&mut self, cond: &mut Condition<'_>) -> R<()> {
        match &mut cond.form {
            Form::Test(e, _, value) => {
                *value = Some(self.operand(e)?);
                Ok(())
            }
            Form::Not(a) => self.first_test(a),
            Form::Matches(_) | Form::Pair { .. } => Ok(()),
        }
    }

    /// The proposition that `e` is true, over the places as they are here,
    /// where it states one.
    pub(super) fn stated(&mut self, e: &t::Expr) -> Option<c::Tm> {
        self.condition(e, true, &mut vec![]).states
    }

    /// What `e` states ([`Types::states`]), over the places as they are here.
    /// What it needs, as an index in bounds, is proved here too, before the
    /// first test: from the facts `known` where `e` stands, whose names are
    /// free in what it states.
    fn states(&mut self, e: &t::Expr, known: &[Known]) -> Option<c::Tm> {
        let read = self.read(|tys, s| match tys.states(e, s) {
            Some(states) => Ok(states),
            None => unsupported(e.node, "what this condition states"),
        });
        let mut read = read.ok()?;
        // the only needs of a condition that states something are bounds
        let left = read.needs.iter().filter_map(|need| need.left);
        self.bounds.extend(left);
        if known.is_empty() || read.needs.is_empty() {
            let states = self.settle(read).0;
            return Some(self.id(&states));
        }
        // each need is a function of the facts, and applied to them
        let facts: Vec<_> = known.iter().map(|(x, _)| mk::var(self.st, x)).collect();
        let mut made = vec![];
        let mut quotients = vec![];
        let free = |x: &str| known.iter().any(|(y, _)| x == y);
        for need in mem::take(&mut read.needs) {
            let prop = self.id(&need.prop);
            let mut prop = c::terms::subst(self.st, prop, &made);
            self.quotients_in(prop, &mut quotients, &free);
            for (x, p) in known.iter().rev() {
                let x = self.st.sym(x);
                let body = c::terms::bind_names(self.st, prop, &[(x, 0)], 0);
                prop = mk::pi(self.st, *p, body);
            }
            let proof = self.id(&need.proof);
            let name = mk::var(self.st, &need.name);
            let here = mk::apps(self.st, name, facts.iter().copied());
            made.push((self.st.sym(&need.name), here));
            self.let_known(need.name, prop, proof);
        }
        let states = self.id(&read.term);
        let states = c::terms::subst(self.st, states, &made);
        self.quotients_in(states, &mut quotients, &free);
        Some(states)
    }

    /// Go on along the current path where `cond` comes to `on`; each path on
    /// which it does not runs `other`, which ends it. Gives the proof that
    /// `cond` came to `on`, where `cond` states a proposition, and `other` the
    /// proof that it did not, where that is `refuted`: `other` has a use for it.
    fn test(
        &mut self,
        cond: &Condition<'_>,
        on: bool,
        refuted: bool,
        other: &mut dyn FnMut(&mut Self, Option<c::Tm>) -> R<()>,
    ) -> R<Option<c::Tm>> {
        let (and, first, name, second) = match &cond.form {
            Form::Test(e, _, value) => {
                let o = match value {
                    Some(o) => o.clone(),
                    None => self.operand(e)?,
                };
                if self.ended() {
                    return Ok(None);
                }
                let h = self.fresh("h");
                let exit = self.path(|fx| {
                    let proof = match refuted {
                        true => cond.by_test(fx.st, !on, &h),
                        false => None,
                    };
                    other(fx, proof)
                })?;
                let holds = cond.by_test(self.st, on, &h);
                let at = mem::replace(&mut self.at, e.node);
                self.push(Frame::Guard {
                    o,
                    h,
                    continues_on_true: on,
                    exit,
                });
                self.at = at;
                return Ok(holds);
            }
            Form::Matches(e) => return self.test_pattern(cond, e, on, other),
            Form::Not(a) => {
                let p = self.test(a, !on, refuted, &mut |fx, p| {
                    let proof = p.and_then(|p| cond.by_negated(fx.st, !on, p));
                    other(fx, proof)
                })?;
                return Ok(p.and_then(|p| cond.by_negated(self.st, on, p)));
            }
            Form::Pair {
                and,
                first,
                name,
                second,
                ..
            } => (*and, first, *name, second),
        };
        if and == on {
            // both operands come to `on`, and either one failing decides it
            let mut first_fails = |fx: &mut Self, p: Option<c::Tm>| {
                let proof = p.and_then(|p| cond.by_one(fx.st, true, p));
                other(fx, proof)
            };
            let p = match first.outcome(self.st, !on) {
                // each of several paths would write the rest of the proof
                Some(failed) if refuted && first.often_not(on) => {
                    let carried = Some(Carried::Came(failed));
                    let params = self.carry(carried.as_ref());
                    let (p, failed) =
                        self.gather(first, on, carried, params, false, &mut first_fails)?;
                    self.push_shared(failed.shared);
                    self.go_on(failed.tests);
                    p
                }
                _ => self.test(first, on, refuted, &mut first_fails)?,
            };
            if self.ended() {
                return Ok(None);
            }
            if let Some((h, at)) = name {
                self.named_fact_by(h, at, on, p)?;
            }
            let by = cond.second_by(self.st, p);
            let second = by.as_ref().unwrap_or(second);
            let q = self.test(second, on, refuted, &mut |fx, q| {
                let proof = q.and_then(|q| cond.by_one(fx.st, false, q));
                other(fx, proof)
            })?;
            return Ok(p.zip(q).and_then(|(p, q)| cond.by_both(self.st, p, q)));
        }
        // either operand coming to `on` decides it: what follows is a join
        let j = self.fresh("j");
        let base = self.seg.flow.clone();
        let depth = base.scope.len();
        let carried = cond.outcome(self.st, on).map(Carried::Came);
        let ((rest, written), entries) = self.with_drops(&j, &base.scope, |fx| {
            let mut entries = vec![];
            let mut enter = |fx: &mut Self, first: bool, p: Option<c::Tm>| {
                let proof = p.and_then(|p| cond.by_one(fx.st, first, p));
                fx.enter_join(&j, depth, carried.as_ref(), proof, &mut entries)
            };
            let path = fx.path_w(|fx| {
                let p = fx.test(first, !on, carried.is_some(), &mut |fx, p| {
                    enter(fx, true, p)
                })?;
                if fx.ended() {
                    return Ok(());
                }
                if let Some((h, at)) = name {
                    fx.named_fact_by(h, at, !on, p)?;
                }
                let by = cond.second_by(fx.st, p);
                let second = by.as_ref().unwrap_or(second);
                let q = fx.test(second, on, refuted, &mut |fx, q| {
                    let both = p.zip(q);
                    let proof = both.and_then(|(p, q)| cond.by_both(fx.st, p, q));
                    other(fx, proof)
                })?;
                enter(fx, false, q)
            })?;
            Ok((path, entries))
        })?;
        if entries.is_empty() {
            self.seg.tail = Some(rest);
            return Ok(None);
        }
        let params = self.carry(carried.as_ref());
        let proof = params.first().map(|(x, _)| mk::var(self.st, x));
        self.join_with(j, &base.scope, &entries, &written, params, rest)?;
        Ok(proof)
    }

    /// [`Self::test`] of a `matches!` that states a proposition. Several
    /// paths of the `match` can reach each side, so each is a join point, with
    /// what the `matches!` came to.
    fn test_pattern<'e>(
        &mut self,
        cond: &Condition<'_>,
        e: &'e t::Expr,
        on: bool,
        other: &mut dyn FnMut(&mut Self, Option<c::Tm>) -> R<()>,
    ) -> R<Option<c::Tm>> {
        let t::ExprKind::Matches {
            scrutinee,
            pat,
            guard,
        } = &e.kind
        else {
            return unsupported(e.node, "this test of a pattern");
        };
        let sides = [on, !on].map(|value| (value, self.fresh("j")));
        let arm = |value: bool, matched: &Matched<'e>| ArmRef {
            commit: None,
            node: pat.node,
            pat: value.then_some(pat),
            guard: guard.as_deref().filter(|_| value),
            code: ArmCode::Tested,
            fact: cond.states.map(|prop| ArmFact {
                states: States::Came(prop),
                holds: value,
                matched: matched.clone(),
            }),
        };
        let exit = |value: bool| {
            let (_, j) = sides.iter().find(|(v, _)| *v == value).expect("a side");
            ArmExit::Join(j.clone())
        };
        let exits = [exit(true), exit(false)];
        let scope = self.seg.flow.scope.clone();
        let [(_, goes_on), (_, leaves)] = &sides;
        let ((tree, written, left), went_on) = self.with_drops(goes_on, &scope, |fx| {
            let ((tree, written, went_on), left) = fx.with_drops(leaves, &scope, |fx| {
                let mut arrivals = vec![];
                let (tree, written) = fx.path_w(|fx| {
                    let (place, by_value) = fx.matched(scrutinee)?;
                    let matched = fx.matched_value(pat, 0, &place);
                    let arms = [arm(true, &matched), arm(false, &matched)];
                    let tested = Col {
                        place,
                        by_value,
                        ty: scrutinee.ty,
                        pat,
                        known: None,
                        copied: false,
                    };
                    let row = |cols, arm| Row {
                        cols,
                        binds: vec![],
                        arm,
                    };
                    let rows = fx.normalize(vec![row(vec![tested], 0), row(vec![], 1)])?;
                    let rows = fx.hoist(rows)?;
                    let depth = scope.len();
                    fx.tree(
                        rows,
                        &arms,
                        &exits,
                        "",
                        depth,
                        &Dest::Discard,
                        &mut arrivals,
                    )
                })?;
                let to = |side: &String| {
                    let there = arrivals.iter().filter(|(j, _)| j == side);
                    there.map(|(_, flow)| flow.clone()).collect::<Vec<Flow>>()
                };
                Ok(((tree, written, to(goes_on)), to(leaves)))
            })?;
            Ok(((tree, written, left), went_on))
        })?;
        let came = |fx: &mut Self, value: bool| {
            let outcome = cond.outcome(fx.st, value);
            let outcome = outcome.map(|p| Carried::Came(fx.read_again(p)));
            let params = fx.carry(outcome.as_ref());
            let proof = params.first().map(|(x, _)| mk::var(fx.st, x));
            (params, proof)
        };
        let mut rest = tree;
        if !left.is_empty() {
            let (params, proof) = came(self, !on);
            let (joined, wrote) = self.join_path(
                leaves.clone(),
                &scope,
                &left,
                &written,
                params,
                rest,
                |fx| other(fx, proof),
            )?;
            rest = joined;
            self.seg.written.extend(&wrote);
        }
        self.seg.written.extend(&written);
        if went_on.is_empty() {
            self.seg.tail = Some(rest);
            return Ok(None);
        }
        let (params, proof) = came(self, on);
        self.join_with(goes_on.clone(), &scope, &went_on, &written, params, rest)?;
        Ok(proof)
    }

    /// The parameter by which a join point has what is carried to it.
    fn carry(&mut self, carried: Option<&Carried>) -> Vec<(String, c::LogicalTy)> {
        let Some(carried) = carried else {
            return vec![];
        };
        let r#type = self.carried(carried);
        vec![(self.fresh("came"), c::LogicalTy::Ty { r#type })]
    }

    fn carried(&mut self, carried: &Carried) -> c::Tm {
        match carried {
            Carried::Came(p) => *p,
            Carried::Named(p) => {
                let here = self.renumber_now(p, &mut BTreeMap::new());
                self.id(&here)
            }
        }
    }

    /// Jump to the join point `j`, made where `depth` locals were in scope,
    /// with the proposition it carries, by `proof` or what the search finds.
    fn enter_join(
        &mut self,
        j: &str,
        depth: usize,
        carried: Option<&Carried>,
        proof: Option<c::Tm>,
        entries: &mut Vec<Flow>,
    ) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        // the proof is made where the tests' facts and the places it reads
        // still stand, before the path ends what it declared
        let mut args = vec![];
        if let Some(prop) = carried {
            let prop = self.carried(prop);
            let proof = proof.unwrap_or_else(|| self.hole());
            let x = self.fresh("came");
            self.let_known(x.clone(), prop, proof);
            args.push(c::LArg::Term {
                t: mk::var(self.st, &x),
            });
        }
        self.drop_doomed(j)?;
        self.end_to(depth)?;
        entries.push(self.seg.flow.clone());
        let jump = self.jump_with(j.to_string(), args);
        self.end_with(jump, vec![]);
        Ok(())
    }

    /// Ask whether `e` holds, to go on where it comes to `on`: its first
    /// test's value is made here, which may end the path. `small` is whether
    /// the branch for the other value is little enough code to write on every
    /// path that reaches it, where it knows each test of that path.
    fn ask<'e>(
        &mut self,
        e: &'e t::Expr,
        on: bool,
        name: Option<t::LocalId>,
        small: bool,
        knows: Knows,
        proved: bool,
    ) -> R<Asked<'e>> {
        let in_place = !compound(e) || (small && name.is_none());
        let met = !on_one_path(e, on) || (knows == Knows::Outcome && !on_one_path(e, !on));
        let wanted = proved || name.is_some() || met;
        let mut cond = self.condition(e, wanted, &mut vec![]);
        self.first_test(&mut cond)?;
        Ok(Asked {
            node: e.node,
            cond,
            on,
            name,
            in_place,
            knows,
            proved: proved || name.is_some(),
        })
    }

    /// The tests of a condition, a path that goes on where it comes to its
    /// `on`. `other` writes the branch for the other value, given the proof of
    /// it where the branches use one, and ends it.
    fn decide<T>(
        &mut self,
        asked: &Asked<'_>,
        other: &mut dyn FnMut(&mut Self, Option<c::Tm>) -> R<T>,
    ) -> R<Decided<T>> {
        let &Asked {
            node,
            on,
            name,
            proved,
            ..
        } = asked;
        if asked.in_place {
            let mut outs = vec![];
            let (proof, tests) = self.aside(|fx| {
                let proof = fx.test(&asked.cond, on, proved, &mut |fx, p| {
                    if let Some(h) = name {
                        fx.named_fact_by(h, node, !on, p)?;
                    }
                    outs.push(other(fx, p)?);
                    Ok(())
                })?;
                if let Some(h) = name
                    && !fx.ended()
                {
                    fx.named_fact_by(h, node, on, proof)?;
                }
                Ok(proof)
            })?;
            return Ok(Decided {
                tests,
                shared: None,
                outs,
                proof,
            });
        }
        let (mut cond, mut to) = (&asked.cond, on);
        let carried = match (cond.outcome(self.st, !on), name) {
            (Some(p), _) if proved => Some(Carried::Came(p)),
            (None, Some(h)) => Some(Carried::Named(self.named_prop(h, node, !on)?)),
            _ if asked.knows == Knows::Nothing => None,
            _ => {
                // `!c` is false where `c` is true, which says more than `!!c`
                while let Form::Not(c) = &cond.form {
                    (cond, to) = (c, !to);
                }
                cond.outcome(self.st, !to).map(Carried::Came)
            }
        };
        let params = self.carry(carried.as_ref());
        let common = asked.knows == Knows::Outcome;
        let (proof, mut decided) =
            self.gather(cond, to, carried, params, common, &mut |fx, came| {
                if let Some(h) = name {
                    fx.named_fact_by(h, node, !on, came)?;
                }
                other(fx, came)
            })?;
        decided.proof = proof;
        if let Some(h) = name
            && !decided.tests.ended()
        {
            ((), decided.tests) = self.aside(|fx| {
                fx.go_on(decided.tests);
                fx.named_fact_by(h, node, on, proof)
            })?;
        }
        Ok(decided)
    }

    /// [`Self::test`] on a path of its own, where the paths on which `cond`
    /// does not come to `on` meet at a join point with `params`, what is
    /// `carried` there, and with `common` the facts they all know. `other`
    /// writes its code, given the proof it has; nothing where no path does.
    fn gather<T>(
        &mut self,
        cond: &Condition<'_>,
        on: bool,
        carried: Option<Carried>,
        mut params: Vec<(String, c::LogicalTy)>,
        common: bool,
        other: &mut dyn FnMut(&mut Self, Option<c::Tm>) -> R<T>,
    ) -> R<(Option<c::Tm>, Decided<T>)> {
        let j = self.fresh("j");
        let scope = self.seg.flow.scope.clone();
        let ((proof, tests), entries) = self.with_drops(&j, &scope, |fx| {
            let mut entries = vec![];
            let tests = fx.aside(|fx| {
                fx.test(cond, on, carried.is_some(), &mut |fx, p| {
                    fx.enter_join(&j, scope.len(), carried.as_ref(), p, &mut entries)
                })
            })?;
            Ok((tests, entries))
        })?;
        if entries.is_empty() {
            let decided = Decided {
                tests,
                shared: None,
                outs: vec![],
                proof: None,
            };
            return Ok((proof, decided));
        }
        let (flow, listed) = self.merge(&scope, &entries, &tests.path.written)?;
        let came = params.first().map(|(x, _)| mk::var(self.st, x));
        let known = self.scoped_facts.len();
        let ((saved, start, out), path) = self.on_path(flow, |fx| {
            let kept = fx.join_kept(&j, &mut params)?;
            if common {
                fx.keep_common(&mut params);
            }
            fx.after_kept(kept)?;
            let saved = mem::take(&mut fx.seg.frames);
            let start = fx.standing(known);
            Ok((saved, start, other(fx, came)?))
        })?;
        let shared = Shared {
            j,
            listed,
            params,
            saved,
            start,
            path,
        };
        let decided = Decided {
            tests,
            shared: Some(shared),
            outs: vec![out],
            proof: None,
        };
        Ok((proof, decided))
    }

    /// `if e { then } else { els }`.
    pub(super) fn if_test(
        &mut self,
        e: &t::Expr,
        then: &t::Block,
        els: Option<&t::Expr>,
        name: Option<t::LocalId>,
        dest: Dest,
    ) -> R<()> {
        let never = |ty: t::TyId| *self.tys.d.ty(ty) == t::Ty::Never;
        let then_ends = never(then.ty);
        let else_ends = els.is_some_and(|e| never(e.ty));
        // Go on as the branch that finishes, for the code after the `if`.
        let on = match compound(e) {
            true => one_way(e),
            false => else_ends && !then_ends,
        };
        // Where the branch written at several places is the only one that
        // finishes, it is written once, and the code after stands in it. A
        // form that gives the body's result has no code after it.
        let is_result = matches!(&dest, Dest::Place(c::Place::Loc { x }, _)
            if self.result_temp.as_ref() == Some(x));
        let outcome_follows = !is_result && if on { then_ends } else { else_ends };
        let small = !outcome_follows
            && match on {
                true => els.is_none_or(plain_expr),
                false => plain_block(then),
            };
        let asked = self.ask(e, on, name, small, Knows::Outcome, false)?;
        if self.ended() {
            return Ok(());
        }
        let j = self.fresh("j");
        self.result_join(&j, &dest);
        let scope = self.seg.flow.scope.clone();
        // a branch, on a path of its own that began with `depth` locals
        let branch = |fx: &mut Self, value: bool, depth: usize| {
            match els {
                _ if value => fx.block(then, dest.clone())?,
                Some(e) => fx.expr_into(e, dest.clone())?,
                None => fx.unit_into(dest.clone()),
            }
            fx.leave_arm(depth, Exit::Jump(j.clone()))
        };
        let ((decided, single), arrivals) = self.with_drops(&j, &scope, |fx| {
            let mut decided = fx.decide(&asked, &mut |fx, _| branch(fx, !on, scope.len()))?;
            let mut arrivals: Vec<Flow> = decided.outs.drain(..).flatten().collect();
            let end = &decided.tests.end;
            // Where the other branch does not finish, the code after the `if`
            // stands inside this one, where its tests still hold.
            let depth = match arrivals.is_empty() {
                true => end.flow.scope.len(),
                false => scope.len(),
            };
            let single = match decided.tests.ended() {
                true => None,
                false => Some(fx.on_path(end.flow.clone(), |fx| {
                    fx.stand(end);
                    branch(fx, on, depth)
                })?),
            };
            arrivals.extend(single.iter().filter_map(|(ends, _)| ends.clone()));
            Ok(((decided, single), arrivals))
        })?;
        let Decided { tests, shared, .. } = decided;
        let (single_ends, single) = match single {
            Some((ends, path)) => (ends.is_some(), Some(path.arm())),
            None => (false, None),
        };
        match (shared, arrivals.as_slice()) {
            // the code after the `if` stands in the shared branch
            (Some(shared), [arrival]) if !single_ends => {
                self.seg.written.extend(&tests.path.written);
                let tail = match single {
                    Some((arm, writes)) => {
                        self.seg.written.extend(&writes);
                        arm.close()
                    }
                    None => tests.path.tail.expect("the tests end"),
                };
                let join = Frame::Join {
                    j: shared.j,
                    listed: shared.listed,
                    params: shared.params,
                    rest: close(tests.path.frames, tail),
                };
                self.seg.frames.push((self.at, join));
                self.seg.frames.extend(shared.saved);
                self.stand(&shared.start);
                let (arm, writes) = shared.path.arm();
                self.seg.written.extend(&writes);
                self.only_branch(j, arm, arrival, &writes)
            }
            // it stands in the one branch that finishes, or nowhere
            (shared, arrivals) if arrivals.len() <= usize::from(single_ends) => {
                self.push_shared(shared);
                self.go_on(tests);
                let Some((arm, writes)) = single else {
                    return Ok(());
                };
                self.seg.written.extend(&writes);
                match arrivals {
                    [arrival] => self.only_branch(j, arm, arrival, &writes),
                    _ => {
                        self.seg.tail = Some(arm.close());
                        Ok(())
                    }
                }
            }
            (shared, arrivals) => {
                let mut path = tests.path;
                if let Some((frame, writes)) = shared.map(Shared::frame) {
                    path.frames.insert(0, (self.at, frame));
                    path.written.extend(&writes);
                }
                if let Some((arm, writes)) = single {
                    path.tail = Some(arm.close());
                    path.written.extend(&writes);
                }
                let (arm, written) = path.arm();
                self.seg.written.extend(&written);
                self.join(j, &scope, arrivals, &written, arm.close())
            }
        }
    }

    /// The tests of the condition `e`, then what `branch` writes for each
    /// value of it, which ends the path. `name` proves in each what `e` came
    /// to, and where `proved` it is given a proof of that, if `e` states a
    /// proposition. `when_not` is what else `branch` knows of a compound `e`
    /// where that is false.
    pub(super) fn branches(
        &mut self,
        e: &t::Expr,
        name: Option<t::LocalId>,
        when_not: Knows,
        proved: bool,
        branch: &mut Branch<'b, '_>,
    ) -> R<()> {
        // the branch at the join point is the one that may know nothing
        let on = compound(e) && (when_not == Knows::Nothing || one_way(e));
        let asked = self.ask(e, on, name, false, when_not, proved)?;
        if self.ended() {
            return Ok(());
        }
        let decided = self.decide(&asked, &mut |fx, came| branch(fx, !on, came))?;
        self.push_shared(decided.shared);
        self.go_on(decided.tests);
        if self.ended() {
            return Ok(());
        }
        branch(self, on, decided.proof)
    }

    /// A link of a condition on the current path: it goes on where `e`
    /// holds, and `name` proves it there. Each path on which it fails runs
    /// `fail`, which ends it.
    pub(super) fn test_link(
        &mut self,
        e: &t::Expr,
        name: Option<t::LocalId>,
        fail: &mut dyn FnMut(&mut Self) -> R<()>,
    ) -> R<()> {
        let cond = self.condition(e, name.is_some() || !on_one_path(e, true), &mut vec![]);
        let proof = self.test(&cond, true, false, &mut |fx, _| fail(fx))?;
        match name {
            Some(h) if !self.ended() => self.named_fact_by(h, e.node, true, proof),
            _ => Ok(()),
        }
    }

    /// Run `f` on a path of its own from where the current one is, which may
    /// go on as it.
    fn aside<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<(T, Tests)> {
        let known = self.scoped_facts.len();
        let ((out, end), path) = self.on_path(self.seg.flow.clone(), |fx| {
            let out = f(fx)?;
            Ok((out, fx.standing(known)))
        })?;
        Ok((out, Tests { path, end }))
    }

    /// Where the current path is, which left another where it had `known`
    /// scoped facts.
    fn standing(&self, known: usize) -> Standing {
        Standing {
            flow: self.seg.flow.clone(),
            proofs: self.kept_now(),
            facts: self.scoped_facts[known..].to_vec(),
        }
    }

    /// Go on from `at`, which a path from here got to.
    fn stand(&mut self, at: &Standing) {
        self.seg.flow = at.flow.clone();
        for (h, x) in &at.proofs {
            self.names[h.0 as usize] = x.clone();
        }
        self.scoped_facts.extend(at.facts.iter().cloned());
    }

    /// Go on as the path of `tests`.
    fn go_on(&mut self, tests: Tests) {
        self.stand(&tests.end);
        self.seg.frames.extend(tests.path.frames);
        self.seg.written.extend(&tests.path.written);
        self.seg.tail = tests.path.tail;
    }

    /// Write the code of the join point `shared`, before the tests that jump
    /// to it.
    fn push_shared(&mut self, shared: Option<Shared>) {
        if let Some(shared) = shared {
            let (frame, written) = shared.frame();
            self.seg.written.extend(&written);
            self.push(frame);
        }
    }
}
