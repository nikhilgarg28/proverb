//! A `bool` that decides a proposition, read as that proposition
//! (`logic.decide`, `logic.hole.fact`): from `decide!(p || q) === true` the
//! fact `p || q`, from `=== false` the fact `!(p || q)`, and back for a goal.
//! So a proof on a branch of `if decide!(p || q)` uses the condition as it
//! is written, and takes no case of it.
//!
//! [`facts`] and [`to_prove`] read one `bool`. Both start from [`read`],
//! which gives, for a `bool` term `d` made of connectives, the proposition
//! `P` it decides and a proof of
//! `(P && d === true) || (!P && d === false)`, by the values of its
//! operands. The four directions come from that one proof. A decider alone
//! keeps its own lemmas ([`deciders`]).

use super::search::{decided, decided_as};
use super::term::{Along, Tm, bind_var, bool_const, bool_eq, konst, spine, tm};
use super::{deciders, equations};
use proverb_core::chapter13::kernel::Kernel;
use proverb_core::chapter13::terms::{mk, shift};
use proverb_store::terms::Store;

/// A `bool` term and the proposition it decides.
#[derive(Clone, Copy)]
struct Claim {
    prop: Tm,
    bool: Tm,
}

/// A claim and the proof of it, [`Claim::either`].
#[derive(Clone, Copy)]
pub(super) struct Decision {
    of: Claim,
    proof: Tm,
}

/// A connective of `bool`, as `decide!` and the operators of runtime code
/// lower to them.
#[derive(Clone, Copy)]
enum Form {
    Not(Tm),
    And(Tm, Tm),
    Or(Tm, Tm),
    /// `!a || b`, which `a ==> b` lowers to, where it is to be proved.
    Implies(Tm, Tm),
    /// `a === b` on `bool`, which is also `<==>` of what they decide.
    Same(Tm, Tm),
    /// The same by `!(a ^ b)`, which `a == b` on `bool` is in runtime code.
    NotDiffer(Tm, Tm),
    Differ(Tm, Tm),
}

/// Whether a proposition is known or is to be proved. `a ==> b` and
/// `!a || b` are one `bool`: the second says more as a fact, and the first
/// asks less as a goal.
#[derive(Clone, Copy)]
enum Role {
    Fact,
    Goal,
}

impl Role {
    /// The role of `d`'s proposition where `d === value` has this one:
    /// proving `!p` makes `p` a fact.
    fn at(self, value: bool) -> Role {
        match (self, value) {
            (role, true) => role,
            (Role::Fact, false) => Role::Goal,
            (Role::Goal, false) => Role::Fact,
        }
    }
}

impl Form {
    /// The connective at the operands `x` and `y`; `!` has the first alone.
    fn term(self, st: &mut Store, x: Tm, y: Tm) -> Tm {
        match self {
            Form::Not(_) => tm!(st, ["Bool.not" x]),
            Form::And(..) => tm!(st, ["Bool.and" x y]),
            Form::Or(..) => tm!(st, ["Bool.or" x y]),
            Form::Implies(..) => tm!(st, ["Bool.or" ["Bool.not" x] y]),
            // `b` when `a`, else `!b` (`logic::bool_eq`)
            Form::Same(..) => {
                tm!(st, ["Bool.rec" @[1] [fun ["Bool"] ["Bool"]] ["Bool.not" y] y x])
            }
            Form::NotDiffer(..) => tm!(st, ["Bool.not" ["Bool.xor" x y]]),
            Form::Differ(..) => tm!(st, ["Bool.xor" x y]),
        }
    }

    /// Its value at theirs.
    fn value(self, x: bool, y: bool) -> bool {
        match self {
            Form::Not(_) => !x,
            Form::And(..) => x && y,
            Form::Or(..) => x || y,
            Form::Implies(..) => !x || y,
            Form::Same(..) | Form::NotDiffer(..) => x == y,
            Form::Differ(..) => x != y,
        }
    }

    fn operands(self) -> impl Iterator<Item = Tm> {
        let (a, b) = match self {
            Form::Not(a) => (a, None),
            Form::And(a, b)
            | Form::Or(a, b)
            | Form::Implies(a, b)
            | Form::Same(a, b)
            | Form::NotDiffer(a, b)
            | Form::Differ(a, b) => (a, Some(b)),
        };
        std::iter::once(a).chain(b)
    }
}

fn form(st: &Store, d: Tm, role: Role) -> Option<Form> {
    let (head, _, args) = spine(st, d)?;
    Some(match (head, &args[..]) {
        ("Bool.not", &[a]) => match form(st, a, role) {
            Some(Form::Differ(a, b)) => Form::NotDiffer(a, b),
            _ => Form::Not(a),
        },
        ("Bool.and", &[a, b]) => Form::And(a, b),
        ("Bool.or", &[a, b]) => match (role, spine(st, a)) {
            (Role::Goal, Some(("Bool.not", _, not))) => Form::Implies(*not.first()?, b),
            _ => Form::Or(a, b),
        },
        ("Bool.xor", &[a, b]) => Form::Differ(a, b),
        // `b` when `a`, else `!b`
        ("Bool.rec", &[_, no, b, a]) => match spine(st, no)? {
            ("Bool.not", _, not) if not == [b] => Form::Same(a, b),
            _ => return None,
        },
        _ => return None,
    })
}

/// Whether [`facts`] and [`to_prove`] read `d`.
pub(super) fn is_connective(st: &Store, d: Tm) -> bool {
    form(st, d, Role::Fact).is_some()
}

/// Whether `d` is written with a decider, which only a proposition has:
/// `a === b` between two such is written `<==>`.
fn has_decider(k: &Kernel<'_>, st: &mut Store, d: Tm) -> bool {
    match form(st, d, Role::Fact) {
        Some(form) => form.operands().any(|a| has_decider(k, st, a)),
        None => deciders::read(k, st, d).is_some(),
    }
}

/// Whether `d` has a part that reads as `a ==> b` and as `!a || b`.
fn has_implication(st: &Store, d: Tm) -> bool {
    matches!(form(st, d, Role::Goal), Some(Form::Implies(..)))
        || form(st, d, Role::Fact)
            .is_some_and(|form| form.operands().any(|a| has_implication(st, a)))
}

fn not(st: &mut Store, p: Tm) -> Tm {
    tm!(st, [pi p ["False"]])
}

fn implies(st: &mut Store, p: Tm, q: Tm) -> Tm {
    let q = shift(st, q, 1);
    mk::pi(st, p, q)
}

/// `fun x: ty => body`, where `body` names `x`.
fn fun(st: &mut Store, x: &str, ty: Tm, body: Tm) -> Option<Tm> {
    let body = bind_var(st, body, x)?;
    Some(mk::lam(st, ty, body))
}

/// The parts of a proof `h` of `p && q`.
fn parts(st: &mut Store, p: Tm, q: Tm, h: Tm) -> (Tm, Tm) {
    (tm!(st, ["And.left" p q h]), tm!(st, ["And.right" p q h]))
}

fn from_false(st: &mut Store, goal: Tm, falsity: Tm) -> Tm {
    tm!(st, ["False.elim" @[0] goal falsity])
}

/// `False` from `yes : d === true` and `no : d === false`.
fn both_values(st: &mut Store, d: Tm, yes: Tm, no: Tm) -> Tm {
    tm!(st, ["Bool.eq_true.ne" d yes no])
}

/// One value of a `bool` term `d`: what `x`, a proof for that value in
/// [`Decision::proof`], says of its proposition and of `d`.
#[derive(Clone, Copy)]
struct Case {
    value: bool,
    /// Of `P`, or of `!P`.
    prop: Tm,
    /// Of `d === value`.
    equation: Tm,
}

impl Claim {
    /// What `d === value` says: `P`, or `!P`.
    fn said(self, st: &mut Store, value: bool) -> Tm {
        if value { self.prop } else { not(st, self.prop) }
    }

    /// What the case `value` says: `P && d === true`, or `!P && d === false`.
    fn side(self, st: &mut Store, value: bool) -> Tm {
        let (p, is) = (self.said(st, value), bool_eq(st, self.bool, value));
        tm!(st, ["And" p is])
    }

    /// `(P && d === true) || (!P && d === false)`.
    fn either(self, st: &mut Store) -> Tm {
        let (yes, no) = (self.side(st, true), self.side(st, false));
        tm!(st, ["Or" yes no])
    }

    /// The case `value` of the decision: from `p` of its proposition, or of
    /// its negation, and `equation` of `d === value`.
    fn conclude(self, st: &mut Store, value: bool, p: Tm, equation: Tm) -> Tm {
        let is = bool_eq(st, self.bool, value);
        let said = self.said(st, value);
        let both = tm!(st, ["And.intro" said is p equation]);
        let (yes, no) = (self.side(st, true), self.side(st, false));
        if value {
            tm!(st, ["Or.inl" yes no both])
        } else {
            tm!(st, ["Or.inr" yes no both])
        }
    }
}

impl Decision {
    /// `goal` in each of the two cases that `proof` proves, whose proof is
    /// bound as `x`.
    fn cases(
        &self,
        st: &mut Store,
        proof: Tm,
        x: &str,
        goal: Tm,
        case: &mut dyn FnMut(&mut Store, Case) -> Option<Tm>,
    ) -> Option<Tm> {
        let (yes, no) = (self.of.side(st, true), self.of.side(st, false));
        let mut side = |st: &mut Store, value: bool, ty: Tm| {
            let (p, is) = (self.of.said(st, value), bool_eq(st, self.of.bool, value));
            let h = mk::var(st, x);
            let (prop, equation) = parts(st, p, is, h);
            let known = Case {
                value,
                prop,
                equation,
            };
            let body = case(st, known)?;
            fun(st, x, ty, body)
        };
        let (at_true, at_false) = (side(st, true, yes)?, side(st, false, no)?);
        Some(tm!(st, ["Or.elim" yes no goal proof at_true at_false]))
    }

    /// What `d === value` says ([`Claim::said`]).
    pub fn said(&self, st: &mut Store, value: bool) -> Tm {
        self.of.said(st, value)
    }

    /// The proof of [`Self::said`] from `h : d === value`, and that
    /// proposition.
    fn fact(&self, st: &mut Store, value: bool, h: Tm) -> Option<(Tm, Tm)> {
        let goal = self.of.said(st, value);
        let proof = self.cases(st, self.proof, "$decided", goal, &mut |st, case| {
            if case.value == value {
                return Some(case.prop);
            }
            let (yes, no) = if value {
                (h, case.equation)
            } else {
                (case.equation, h)
            };
            let falsity = both_values(st, self.of.bool, yes, no);
            Some(from_false(st, goal, falsity))
        })?;
        Some((proof, goal))
    }

    /// `d === value` from `p`, a proof of `P`, or of `!P`.
    pub fn goal(&self, st: &mut Store, value: bool, p: Tm) -> Option<Tm> {
        let goal = bool_eq(st, self.of.bool, value);
        self.cases(st, self.proof, "$decided", goal, &mut |st, case| {
            if case.value == value {
                return Some(case.equation);
            }
            let falsity = if value {
                mk::app(st, case.prop, p)
            } else {
                mk::app(st, p, case.prop)
            };
            Some(from_false(st, goal, falsity))
        })
    }
}

/// What a fact `h : d === value` says of a connective `d`, with its proof:
/// one proposition, or two where a part of `d` reads as `a ==> b` and as
/// `!a || b`.
pub(super) fn facts(k: &Kernel<'_>, st: &mut Store, d: Tm, value: bool, h: Tm) -> Vec<(Tm, Tm)> {
    let Some(form) = form(st, d, Role::Fact) else {
        return vec![];
    };
    let first = match form {
        // `!a === v` is `a === !v`
        Form::Not(_) => {
            let is = bool_eq(st, d, value);
            equations::through_not(st, h, is)
        }
        // `a ^ b === false` is `!(a ^ b) === true`, so that the two are the
        // same and not that they do not differ
        Form::Differ(..) if !value => {
            let refl = decided_as(st, true);
            let not = |st: &mut Store, t: Tm| tm!(st, ["Bool.not" t]);
            let h = at_operand(st, d, false, h, &not, true, refl);
            let same = not(st, d);
            read(k, st, same, Role::Fact).and_then(|d| d.fact(st, true, h))
        }
        _ => read(k, st, d, Role::Fact.at(value)).and_then(|d| d.fact(st, value, h)),
    };
    let second = has_implication(st, d)
        .then(|| read(k, st, d, Role::Goal.at(value))?.fact(st, value, h))
        .flatten();
    first.into_iter().chain(second).collect()
}

/// What a connective or a decider `d` decides, for the goal `d === value`:
/// a proof of what that says ([`Decision::said`]) proves the goal
/// ([`Decision::goal`]).
pub(super) fn to_prove(k: &Kernel<'_>, st: &mut Store, d: Tm, value: bool) -> Option<Decision> {
    if !is_connective(st, d) && !has_decider(k, st, d) {
        return None;
    }
    operand(k, st, d, Role::Goal.at(value))
}

/// What `d` decides, where it is a connective of `bool`s.
fn read(k: &Kernel<'_>, st: &mut Store, d: Tm, role: Role) -> Option<Decision> {
    let form = form(st, d, role)?;
    match form {
        Form::Not(a) => {
            let a = operand(k, st, a, role.at(false))?;
            let prop = not(st, a.of.prop);
            // `!P` from its proof, and `!!P` from a proof of `P`
            unary(st, d, prop, &a, &|st, case| {
                if case.value {
                    let no = mk::var(st, "$no");
                    let falsity = mk::app(st, no, case.prop);
                    fun(st, "$no", prop, falsity)
                } else {
                    Some(case.prop)
                }
            })
        }
        Form::And(a, b) => {
            let (a, b) = (operand(k, st, a, role)?, operand(k, st, b, role)?);
            let (p, q) = (a.of.prop, b.of.prop);
            let prop = tm!(st, ["And" p q]);
            binary(st, form, d, prop, &a, &b, &|st, x, y| {
                let (hp, hq) = (x.prop, y.prop);
                if x.value && y.value {
                    return Some(tm!(st, ["And.intro" p q hp hq]));
                }
                let both = mk::var(st, "$both");
                let (left, right) = parts(st, p, q, both);
                let falsity = if x.value {
                    mk::app(st, hq, right)
                } else {
                    mk::app(st, hp, left)
                };
                fun(st, "$both", prop, falsity)
            })
        }
        Form::Or(a, b) => {
            let (a, b) = (operand(k, st, a, role)?, operand(k, st, b, role)?);
            let (p, q) = (a.of.prop, b.of.prop);
            let prop = tm!(st, ["Or" p q]);
            binary(st, form, d, prop, &a, &b, &|st, x, y| {
                let (hp, hq) = (x.prop, y.prop);
                if x.value {
                    return Some(tm!(st, ["Or.inl" p q hp]));
                }
                if y.value {
                    return Some(tm!(st, ["Or.inr" p q hq]));
                }
                let either = mk::var(st, "$either");
                let falsity = tm!(st, ["Or.elim" p q ["False"] either hp hq]);
                fun(st, "$either", prop, falsity)
            })
        }
        Form::Implies(a, b) => {
            let (a, b) = (operand(k, st, a, role.at(false))?, operand(k, st, b, role)?);
            let prop = implies(st, a.of.prop, b.of.prop);
            binary(st, form, d, prop, &a, &b, &|st, x, y| {
                if x.value && !y.value {
                    let implies = mk::var(st, "$implies");
                    let conclusion = mk::app(st, implies, x.prop);
                    let falsity = mk::app(st, y.prop, conclusion);
                    return fun(st, "$implies", prop, falsity);
                }
                step(st, a.of.prop, b.of.prop, x, y)
            })
        }
        // an equation of propositions both uses and proves each of them
        Form::Same(a, b) | Form::NotDiffer(a, b) => {
            let (a, b) = (
                operand(k, st, a, Role::Fact)?,
                operand(k, st, b, Role::Fact)?,
            );
            let same = Same::of(k, st, a, b);
            binary(st, form, d, same.prop, &a, &b, &|st, x, y| {
                same.at(st, x, y)
            })
        }
        Form::Differ(a, b) => {
            let (a, b) = (
                operand(k, st, a, Role::Fact)?,
                operand(k, st, b, Role::Fact)?,
            );
            let same = Same::of(k, st, a, b);
            let prop = not(st, same.prop);
            binary(st, form, d, prop, &a, &b, &|st, x, y| {
                let p = same.at(st, x, y)?;
                if x.value != y.value {
                    return Some(p);
                }
                let differ = mk::var(st, "$differ");
                let falsity = mk::app(st, differ, p);
                fun(st, "$differ", prop, falsity)
            })
        }
    }
}

/// `p` from `h : !!p`, where a decider or a `bool` decides `p`.
pub(super) fn undenied(k: &Kernel<'_>, st: &mut Store, p: Tm, h: Tm) -> Option<Tm> {
    if let Some((d, value)) = decided(st, p) {
        return Some(by_value(st, d, p, &mut |st, is, equation| {
            if is == value {
                return equation;
            }
            let no = not_value(st, d, value, equation);
            let falsity = mk::app(st, h, no);
            from_false(st, p, falsity)
        }));
    }
    let d = deciders::of(st, p)?.term();
    let decision = operand(k, st, d, Role::Fact)?;
    decision.cases(st, decision.proof, "$decided", p, &mut |st, case| {
        if case.value {
            return Some(case.prop);
        }
        let falsity = mk::app(st, h, case.prop);
        Some(from_false(st, p, falsity))
    })
}

/// `d === !value` from `no : !(d === value)`.
pub(super) fn other_value(st: &mut Store, d: Tm, value: bool, no: Tm) -> Tm {
    let goal = bool_eq(st, d, !value);
    by_value(st, d, goal, &mut |st, is, equation| {
        if is != value {
            return equation;
        }
        let falsity = mk::app(st, no, equation);
        from_false(st, goal, falsity)
    })
}

/// `!(d === value)` from `other : d === !value`.
pub(super) fn not_value(st: &mut Store, d: Tm, value: bool, other: Tm) -> Tm {
    if value {
        tm!(st, ["Bool.eq_false.ne" d other])
    } else {
        tm!(st, ["Bool.eq_true.ne" d other])
    }
}

/// `goal` in each of the two values of the `bool` term `d`, from the proof
/// that `d` has it.
fn by_value(st: &mut Store, d: Tm, goal: Tm, at: &mut dyn FnMut(&mut Store, bool, Tm) -> Tm) -> Tm {
    // `fun x: Bool => d === x -> goal`, at `d` and reflexivity
    let motive = tm!(st, [fun ["Bool"] [pi ["Eq" @[1] ["Bool"] d {0}] goal]]);
    let mut side = |value: bool| {
        let ty = bool_eq(st, d, value);
        let is = mk::bound(st, 0);
        let body = at(st, value, is);
        mk::lam(st, ty, body)
    };
    let (no, yes) = (side(false), side(true));
    tm!(st, ["Bool.rec" @[0] motive no yes d ["Eq.refl" @[1] ["Bool"] d]])
}

/// What an operand of a connective decides: a connective or a decider its
/// proposition, any other `bool` term `b` that `b === true`.
fn operand(k: &Kernel<'_>, st: &mut Store, d: Tm, role: Role) -> Option<Decision> {
    if is_connective(st, d) {
        return read(k, st, d, role);
    }
    let is = mk::var(st, "$is");
    let (prop, sound, refute) = match deciders::read(k, st, d) {
        Some((by, prop)) => (prop, by.sound(st, is), by.refute(st, is)),
        // `!(d === true)` from `d === false`
        None => (bool_eq(st, d, true), is, tm!(st, ["Bool.eq_false.ne" d is])),
    };
    let claim = Claim { prop, bool: d };
    // `fun x: Bool => d === x -> ..`, at `d` and reflexivity
    let motive = {
        let result = claim.either(st);
        let result = shift(st, result, 2);
        let d = shift(st, d, 1);
        tm!(st, [fun ["Bool"] [pi ["Eq" @[1] ["Bool"] d {0}] result]])
    };
    let mut at = |value: bool, p: Tm| {
        let body = claim.conclude(st, value, p, is);
        let ty = bool_eq(st, d, value);
        fun(st, "$is", ty, body)
    };
    let (no, yes) = (at(false, refute)?, at(true, sound)?);
    let proof = tm!(st, ["Bool.rec" @[0] motive no yes d ["Eq.refl" @[1] ["Bool"] d]]);
    Some(Decision { of: claim, proof })
}

/// `f(d) = f(v)`'s value, `result`, from `equation : d = v`: the
/// connective computes at the values of its operands.
fn at_operand(
    st: &mut Store,
    d: Tm,
    v: bool,
    equation: Tm,
    f: &dyn Fn(&mut Store, Tm) -> Tm,
    result: bool,
    p: Tm,
) -> Tm {
    let x = mk::bound(st, 1);
    let at = f(st, x);
    let body = bool_eq(st, at, result);
    let (ty, v) = (konst(st, "Bool"), bool_const(st, v));
    Along::new(ty, d, v, equation).transport(st, body, p)
}

/// The decision of `d`, `!a`, from `prop`'s proof in each case of `a`.
fn unary(
    st: &mut Store,
    d: Tm,
    prop: Tm,
    a: &Decision,
    by: &dyn Fn(&mut Store, Case) -> Option<Tm>,
) -> Option<Decision> {
    let claim = Claim { prop, bool: d };
    let goal = claim.either(st);
    let proof = a.cases(st, a.proof, "$first", goal, &mut |st, x| {
        let value = !x.value;
        let refl = decided_as(st, value);
        let at = |st: &mut Store, t: Tm| tm!(st, ["Bool.not" t]);
        let equation = at_operand(st, a.of.bool, x.value, x.equation, &at, value, refl);
        let p = by(st, x)?;
        Some(claim.conclude(st, value, p, equation))
    })?;
    Some(Decision { of: claim, proof })
}

/// The decision of `d`, a connective of `a` and `b`, from `prop`'s proof
/// in each of the four cases. Each operand's proof is bound once, so a
/// long chain of connectives has a proof as long as itself.
fn binary(
    st: &mut Store,
    form: Form,
    d: Tm,
    prop: Tm,
    a: &Decision,
    b: &Decision,
    by: &dyn Fn(&mut Store, Case, Case) -> Option<Tm>,
) -> Option<Decision> {
    let claim = Claim { prop, bool: d };
    let goal = claim.either(st);
    let other = mk::var(st, "$other");
    let body = a.cases(st, a.proof, "$first", goal, &mut |st, x| {
        b.cases(st, other, "$second", goal, &mut |st, y| {
            let value = form.value(x.value, y.value);
            let refl = decided_as(st, value);
            let second = |st: &mut Store, t: Tm| {
                let first = bool_const(st, x.value);
                form.term(st, first, t)
            };
            let p = at_operand(st, b.of.bool, y.value, y.equation, &second, value, refl);
            let first = |st: &mut Store, t: Tm| form.term(st, t, b.of.bool);
            let equation = at_operand(st, a.of.bool, x.value, x.equation, &first, value, p);
            let p = by(st, x, y)?;
            Some(claim.conclude(st, value, p, equation))
        })
    })?;
    let either = b.of.either(st);
    let body = fun(st, "$other", either, body)?;
    let proof = mk::app(st, body, b.proof);
    Some(Decision { of: claim, proof })
}

/// `p ==> q` from `q`, or else from `!p`.
fn step(st: &mut Store, p: Tm, q: Tm, x: Case, y: Case) -> Option<Tm> {
    let body = if y.value {
        y.prop
    } else {
        let given = mk::var(st, "$given");
        let falsity = mk::app(st, x.prop, given);
        from_false(st, q, falsity)
    };
    fun(st, "$given", p, body)
}

/// What `a === b` says of two `bool`s.
struct Same {
    a: Decision,
    b: Decision,
    prop: Tm,
    /// `p ==> q` and `q ==> p` for the propositions they decide, where a
    /// decider is among them: `prop` is then `<==>`, else the equation.
    both_ways: Option<(Tm, Tm)>,
}

impl Same {
    fn of(k: &Kernel<'_>, st: &mut Store, a: Decision, b: Decision) -> Same {
        let (x, y) = (a.of.bool, b.of.bool);
        let both_ways = (has_decider(k, st, x) || has_decider(k, st, y)).then(|| {
            (
                implies(st, a.of.prop, b.of.prop),
                implies(st, b.of.prop, a.of.prop),
            )
        });
        let prop = match both_ways {
            Some((there, back)) => tm!(st, ["And" there back]),
            None => tm!(st, ["Eq" @[1] ["Bool"] x y]),
        };
        Same {
            a,
            b,
            prop,
            both_ways,
        }
    }

    /// `prop` at equal values of `a` and `b`, and its negation at different
    /// ones.
    fn at(&self, st: &mut Store, x: Case, y: Case) -> Option<Tm> {
        let (a, b) = (&self.a, &self.b);
        let equal = x.value == y.value;
        let same = mk::var(st, "$same");
        if let Some((there, back)) = self.both_ways {
            if equal {
                let first = step(st, a.of.prop, b.of.prop, x, y)?;
                let second = step(st, b.of.prop, a.of.prop, y, x)?;
                return Some(tm!(st, ["And.intro" there back first second]));
            }
            let (forth, back) = parts(st, there, back, same);
            let falsity = if x.value {
                let q = mk::app(st, forth, x.prop);
                mk::app(st, y.prop, q)
            } else {
                let p = mk::app(st, back, y.prop);
                mk::app(st, x.prop, p)
            };
            return fun(st, "$same", self.prop, falsity);
        }
        let ty = konst(st, "Bool");
        if equal {
            // both are the value `v`: `a === b` along `a === v` from `v === b`
            let v = bool_const(st, x.value);
            let from_v = Along::new(ty, b.of.bool, v, y.equation).back(st).h;
            let body = {
                let b = shift(st, b.of.bool, 2);
                tm!(st, ["Eq" @[1] ty {1} b])
            };
            return Some(Along::new(ty, a.of.bool, v, x.equation).transport(st, body, from_v));
        }
        // `a === y` from `a === b` and `b === y`, the value of `b`
        let along = {
            let at = mk::bound(st, 1);
            let body = bool_eq(st, at, y.value);
            Along::new(ty, a.of.bool, b.of.bool, same).transport(st, body, y.equation)
        };
        let falsity = if x.value {
            both_values(st, a.of.bool, x.equation, along)
        } else {
            both_values(st, a.of.bool, along, x.equation)
        };
        fun(st, "$same", self.prop, falsity)
    }
}

#[cfg(test)]
mod tests {
    use super::super::search::{has_type, prop};
    use super::*;
    use proverb_core::chapter13 as c;

    /// Every connective, alone and nested, at both values, over `bool`s and
    /// over comparisons: the kernel accepts the proposition's proof from
    /// the `bool`, and the `bool`'s value from the proposition.
    #[test]
    fn a_connective_and_what_it_decides_prove_each_other() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let [a, b, x, y, h] = ["a", "b", "x", "y", "h"].map(|x| mk::var(st, x));
        let xy = tm!(st, ["Nat.ble" x y]);
        let yx = tm!(st, ["Nat.ble" y x]);
        let forms = |st: &mut Store, a: Tm, b: Tm| {
            vec![
                tm!(st, ["Bool.not" a]),
                tm!(st, ["Bool.or" ["Bool.not" a] b]),
                tm!(st, ["Bool.and" a b]),
                tm!(st, ["Bool.or" a b]),
                tm!(st, ["Bool.xor" a b]),
                tm!(st, ["Bool.not" ["Bool.xor" a b]]),
                Form::Same(a, b).term(st, a, b),
            ]
        };
        let mut terms = forms(st, a, b);
        terms.extend(forms(st, xy, yx));
        terms.extend(forms(st, xy, b));
        for inner in forms(st, a, xy) {
            terms.extend(forms(st, inner, b));
            terms.extend(forms(st, b, inner));
        }
        let mut scope: Vec<(String, c::LogicalTy)> = vec![];
        for (name, ty) in [("a", "Bool"), ("b", "Bool"), ("x", "Nat"), ("y", "Nat")] {
            scope.push((name.into(), prop(konst(st, ty))));
        }
        let with = |ty: Tm| {
            let mut l = scope.clone();
            l.push(("h".into(), prop(ty)));
            l
        };
        for d in terms {
            for value in [true, false] {
                let is = bool_eq(st, d, value);
                let facts = facts(&k, st, d, value, h);
                assert!(!facts.is_empty(), "{d:?} is {value}");
                for (proof, says) in facts {
                    assert!(
                        has_type(&k, st, &with(is), proof, &prop(says)),
                        "{d:?} is {value}"
                    );
                }
                let decision = to_prove(&k, st, d, value).expect("a connective");
                let l = with(decision.said(st, value));
                let proof = decision.goal(st, value, h).expect("a proof");
                assert!(has_type(&k, st, &l, proof, &prop(is)), "{d:?} from {value}");
            }
        }
        // a decider alone, whose facts are its own lemmas
        let le = tm!(st, ["Nat.le" x y]);
        for value in [true, false] {
            let says = if value { le } else { not(st, le) };
            let decision = to_prove(&k, st, xy, value).expect("a decider");
            assert_eq!(decision.said(st, value), says);
            let proof = decision.goal(st, value, h).expect("a proof");
            let ty = prop(bool_eq(st, xy, value));
            assert!(has_type(&k, st, &with(says), proof, &ty));
        }
        assert!(to_prove(&k, st, a, false).is_none());
        assert!(!is_connective(st, a));
        assert!(!is_connective(st, xy));
    }

    /// [`Form::Same`] is `a === b` on `bool` as `decide!` lowers it.
    #[test]
    fn the_same_bools_are_written_as_lowering_writes_them() {
        let st = &mut c::new_store();
        let [a, b] = ["a", "b"].map(c::tree::var);
        let lowered = super::super::logic::bool_eq(a.clone(), b.clone());
        let lowered = c::tree::id(st, &lowered);
        let [a, b] = [a, b].map(|t| c::tree::id(st, &t));
        assert_eq!(Form::Same(a, b).term(st, a, b), lowered);
    }
}
