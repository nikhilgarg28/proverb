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

use super::search::{bool_const, konst};
use super::trees::{spine, transport};
use super::{binding, deciders, equations};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::TmTree as Tm;
use proverb_core::chapter13::tree::{app, apps, bool_ty, eq, var};
use proverb_store::terms::Store;

/// What a `bool` term decides: its proposition, and the proof that it does.
pub(super) struct Decision {
    prop: Tm,
    bool: Tm,
    proof: Tm,
}

/// A connective of `bool`, as `decide!` and the operators of runtime code
/// lower to them.
#[derive(Clone, Copy)]
enum Form<'t> {
    Not(&'t Tm),
    And(&'t Tm, &'t Tm),
    Or(&'t Tm, &'t Tm),
    /// `!a || b`, which `a ==> b` lowers to, where it is to be proved.
    Implies(&'t Tm, &'t Tm),
    /// `a === b` on `bool`, which is also `<==>` of what they decide.
    Same(&'t Tm, &'t Tm),
    /// The same by `!(a ^ b)`, which `a == b` on `bool` is in runtime code.
    NotDiffer(&'t Tm, &'t Tm),
    Differ(&'t Tm, &'t Tm),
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

impl Form<'_> {
    /// The connective at the operands `x` and `y`; `!` has the first alone.
    fn term(self, x: Tm, y: Tm) -> Tm {
        let not = |t: Tm| app(konst("Bool.not"), t);
        let of = |name: &str, x: Tm| apps(konst(name), [x, y.clone()]);
        match self {
            Form::Not(_) => not(x),
            Form::And(..) => of("Bool.and", x),
            Form::Or(..) => of("Bool.or", x),
            Form::Implies(..) => of("Bool.or", not(x)),
            Form::Same(..) => super::logic::bool_eq(x, y),
            Form::NotDiffer(..) => not(of("Bool.xor", x)),
            Form::Differ(..) => of("Bool.xor", x),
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
}

fn form(d: &Tm, role: Role) -> Option<Form<'_>> {
    let (head, _, args) = spine(d)?;
    Some(match (head, args.as_slice()) {
        ("Bool.not", &[a]) => match form(a, role) {
            Some(Form::Differ(a, b)) => Form::NotDiffer(a, b),
            _ => Form::Not(a),
        },
        ("Bool.and", &[a, b]) => Form::And(a, b),
        ("Bool.or", &[a, b]) => match (role, spine(a)) {
            (Role::Goal, Some(("Bool.not", _, not))) => Form::Implies(not.first()?, b),
            _ => Form::Or(a, b),
        },
        ("Bool.xor", &[a, b]) => Form::Differ(a, b),
        // `b` when `a`, else `!b`
        ("Bool.rec", &[_, no, b, a]) => match spine(no)? {
            ("Bool.not", _, not) if not.as_slice() == [b] => Form::Same(a, b),
            _ => return None,
        },
        _ => return None,
    })
}

/// Whether [`facts`] and [`to_prove`] read `d`.
pub(super) fn is_connective(d: &Tm) -> bool {
    form(d, Role::Fact).is_some()
}

/// The operands of a connective.
fn operands<'t>(form: Form<'t>) -> impl Iterator<Item = &'t Tm> {
    let (a, b) = match form {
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

/// Whether `d` is written with a decider, which only a proposition has:
/// `a === b` between two such is written `<==>`.
fn has_decider(k: &c::kernel::Kernel<'_>, st: &mut Store, d: &Tm) -> bool {
    match form(d, Role::Fact) {
        Some(form) => operands(form).any(|d| has_decider(k, st, d)),
        None => deciders::read(k, st, d).is_some(),
    }
}

/// Whether `d` has a part that reads as `a ==> b` and as `!a || b`.
fn has_implication(d: &Tm) -> bool {
    matches!(form(d, Role::Goal), Some(Form::Implies(..)))
        || form(d, Role::Fact).is_some_and(|form| operands(form).any(has_implication))
}

fn is(d: &Tm, value: bool) -> Tm {
    eq(bool_ty(), d.clone(), bool_const(value))
}

fn not(p: &Tm) -> Tm {
    implies(p, &konst("False"))
}

fn implies(p: &Tm, q: &Tm) -> Tm {
    Tm::Pi {
        domain: Box::new(p.clone()),
        body: Box::new(super::holes::shift(q, 1)),
    }
}

fn and(p: &Tm, q: &Tm) -> Tm {
    apps(konst("And"), [p.clone(), q.clone()])
}

fn or(p: &Tm, q: &Tm) -> Tm {
    apps(konst("Or"), [p.clone(), q.clone()])
}

/// `fun x: ty => body`, where `body` names `x`.
fn fun(x: &str, ty: Tm, body: Tm) -> Option<Tm> {
    Some(Tm::Lam {
        domain: Box::new(ty),
        body: Box::new(binding::var(body, x)?),
    })
}

/// The parts of a proof `h` of `p && q`.
fn parts(p: &Tm, q: &Tm, h: Tm) -> (Tm, Tm) {
    let part = |side: &str| apps(konst(side), [p.clone(), q.clone(), h.clone()]);
    (part("And.left"), part("And.right"))
}

fn from_false(goal: &Tm, falsity: Tm) -> Tm {
    apps(c::tree::c("False.elim", &[0]), [goal.clone(), falsity])
}

/// `False` from `yes : d === true` and `no : d === false`.
fn both_values(d: &Tm, yes: Tm, no: Tm) -> Tm {
    apps(konst("Bool.eq_true.ne"), [d.clone(), yes, no])
}

/// One value of a `bool` term `d`: what `x`, a proof for that value in
/// [`Decision::proof`], says of its proposition and of `d`.
struct Case {
    value: bool,
    /// Of `P`, or of `!P`.
    prop: Tm,
    /// Of `d === value`.
    equation: Tm,
}

impl Decision {
    fn yes(&self) -> Tm {
        and(&self.prop, &is(&self.bool, true))
    }

    fn no(&self) -> Tm {
        and(&not(&self.prop), &is(&self.bool, false))
    }

    /// `goal` in each of the two cases, whose proof is bound as `x`.
    fn cases(
        &self,
        proof: Tm,
        x: &str,
        goal: &Tm,
        case: &dyn Fn(Case) -> Option<Tm>,
    ) -> Option<Tm> {
        let side = |value: bool| {
            let p = self.said(value);
            let (prop, equation) = parts(&p, &is(&self.bool, value), var(x));
            let body = case(Case {
                value,
                prop,
                equation,
            })?;
            fun(x, if value { self.yes() } else { self.no() }, body)
        };
        Some(apps(
            konst("Or.elim"),
            [
                self.yes(),
                self.no(),
                goal.clone(),
                proof,
                side(true)?,
                side(false)?,
            ],
        ))
    }

    /// What `d === value` says: `P`, or `!P`.
    pub fn said(&self, value: bool) -> Tm {
        if value {
            self.prop.clone()
        } else {
            not(&self.prop)
        }
    }

    /// The proof of [`Decision::said`] from `h : d === value`, and that
    /// proposition.
    pub fn fact(&self, value: bool, h: &Tm) -> Option<(Tm, Tm)> {
        let goal = self.said(value);
        let proof = self.cases(self.proof.clone(), "$decided", &goal, &|case| {
            Some(if case.value == value {
                case.prop
            } else if value {
                from_false(&goal, both_values(&self.bool, h.clone(), case.equation))
            } else {
                from_false(&goal, both_values(&self.bool, case.equation, h.clone()))
            })
        })?;
        Some((proof, goal))
    }

    /// `d === value` from `p`, a proof of `P`, or of `!P`.
    pub fn goal(&self, value: bool, p: &Tm) -> Option<Tm> {
        let goal = is(&self.bool, value);
        self.cases(self.proof.clone(), "$decided", &goal, &|case| {
            Some(if case.value == value {
                case.equation
            } else if value {
                from_false(&goal, app(case.prop, p.clone()))
            } else {
                from_false(&goal, app(p.clone(), case.prop))
            })
        })
    }
}

/// What a fact `h : d === value` says of a connective `d`, with its proof:
/// one proposition, or two where a part of `d` reads as `a ==> b` and as
/// `!a || b`.
pub(super) fn facts(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    d: &Tm,
    value: bool,
    h: &Tm,
) -> Vec<(Tm, Tm)> {
    let first = read_fact(k, st, d, value, h);
    let second = has_implication(d)
        .then(|| read(k, st, d, Role::Goal.at(value))?.fact(value, h))
        .flatten();
    first.into_iter().chain(second).collect()
}

/// What `h : d === value` says of a connective `d`, as a fact.
fn read_fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    d: &Tm,
    value: bool,
    h: &Tm,
) -> Option<(Tm, Tm)> {
    match form(d, Role::Fact)? {
        // `!a === v` is `a === !v`
        Form::Not(_) => equations::through_not(h, &is(d, value)),
        // `a ^ b === false` is `!(a ^ b) === true`, so that the two are the
        // same and not that they do not differ
        Form::Differ(..) if !value => {
            let not = |t: Tm| app(konst("Bool.not"), t);
            let h = at_operand(d, false, h, &not, true, refl(true));
            read(k, st, &not(d.clone()), Role::Fact)?.fact(true, &h)
        }
        _ => read(k, st, d, Role::Fact.at(value))?.fact(value, h),
    }
}

/// What a connective or a decider `d` decides, for the goal `d === value`:
/// a proof of what that says ([`Decision::said`]) proves the goal
/// ([`Decision::goal`]).
pub(super) fn to_prove(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    d: &Tm,
    value: bool,
) -> Option<Decision> {
    if !is_connective(d) && !has_decider(k, st, d) {
        return None;
    }
    operand(k, st, d, Role::Goal.at(value))
}

/// What `d` decides, where it is a connective of `bool`s.
fn read(k: &c::kernel::Kernel<'_>, st: &mut Store, d: &Tm, role: Role) -> Option<Decision> {
    let form = form(d, role)?;
    match form {
        Form::Not(a) => {
            let a = operand(k, st, a, role.at(false))?;
            let prop = not(&a.prop);
            // `!P` from its proof, and `!!P` from a proof of `P`
            unary(d, prop.clone(), &a, &|case| {
                if case.value {
                    let no = app(var("$no"), case.prop);
                    fun("$no", prop.clone(), no)
                } else {
                    Some(case.prop)
                }
            })
        }
        Form::And(a, b) => {
            let (a, b) = (operand(k, st, a, role)?, operand(k, st, b, role)?);
            let prop = and(&a.prop, &b.prop);
            binary(form, d, prop.clone(), &a, &b, &|x, y| {
                if x.value && y.value {
                    return Some(apps(
                        konst("And.intro"),
                        [a.prop.clone(), b.prop.clone(), x.prop, y.prop],
                    ));
                }
                let (left, right) = parts(&a.prop, &b.prop, var("$both"));
                let falsity = if x.value {
                    app(y.prop, right)
                } else {
                    app(x.prop, left)
                };
                fun("$both", prop.clone(), falsity)
            })
        }
        Form::Or(a, b) => {
            let (a, b) = (operand(k, st, a, role)?, operand(k, st, b, role)?);
            let prop = or(&a.prop, &b.prop);
            binary(form, d, prop.clone(), &a, &b, &|x, y| {
                let side =
                    |name: &str, p: Tm| apps(konst(name), [a.prop.clone(), b.prop.clone(), p]);
                if x.value {
                    return Some(side("Or.inl", x.prop));
                }
                if y.value {
                    return Some(side("Or.inr", y.prop));
                }
                let falsity = apps(
                    konst("Or.elim"),
                    [
                        a.prop.clone(),
                        b.prop.clone(),
                        konst("False"),
                        var("$either"),
                        x.prop,
                        y.prop,
                    ],
                );
                fun("$either", prop.clone(), falsity)
            })
        }
        Form::Implies(a, b) => {
            let (a, b) = (operand(k, st, a, role.at(false))?, operand(k, st, b, role)?);
            let prop = implies(&a.prop, &b.prop);
            binary(form, d, prop.clone(), &a, &b, &|x, y| {
                if x.value && !y.value {
                    let conclusion = app(var("$implies"), x.prop);
                    return fun("$implies", prop.clone(), app(y.prop, conclusion));
                }
                step(&a.prop, &b.prop, &x, &y)
            })
        }
        // an equation of propositions both uses and proves each of them
        Form::Same(a, b) | Form::NotDiffer(a, b) => {
            let (a, b) = (
                operand(k, st, a, Role::Fact)?,
                operand(k, st, b, Role::Fact)?,
            );
            let prop = same_prop(k, st, &a, &b);
            binary(form, d, prop.clone(), &a, &b, &|x, y| {
                same(&a, &b, &prop, x, y)
            })
        }
        Form::Differ(a, b) => {
            let (a, b) = (
                operand(k, st, a, Role::Fact)?,
                operand(k, st, b, Role::Fact)?,
            );
            let same_ = same_prop(k, st, &a, &b);
            let prop = not(&same_);
            binary(form, d, prop.clone(), &a, &b, &|x, y| {
                let equal = x.value == y.value;
                let p = same(&a, &b, &same_, x, y)?;
                if equal {
                    fun("$differ", prop.clone(), app(var("$differ"), p))
                } else {
                    Some(p)
                }
            })
        }
    }
}

/// What an operand of a connective decides: a connective or a decider its
/// proposition, any other `bool` term `b` that `b === true`.
fn operand(k: &c::kernel::Kernel<'_>, st: &mut Store, d: &Tm, role: Role) -> Option<Decision> {
    if is_connective(d) {
        return read(k, st, d, role);
    }
    let (prop, sound, refute) = match deciders::read(k, st, d) {
        Some((by, prop)) => (prop, by.sound(var("$is")), by.refute(var("$is"))),
        None => (
            is(d, true),
            var("$is"),
            // `!(d === true)` from `d === false`
            apps(konst("Bool.eq_false.ne"), [d.clone(), var("$is")]),
        ),
    };
    let known = Decision {
        prop,
        bool: d.clone(),
        proof: konst("True.intro"),
    };
    let result = or(&known.yes(), &known.no());
    // `fun x: Bool => d === x -> ..`, at `d` and reflexivity
    let motive = Tm::Lam {
        domain: Box::new(bool_ty()),
        body: Box::new(Tm::Pi {
            domain: Box::new(eq(bool_ty(), d.clone(), Tm::Bound { i: 0 })),
            body: Box::new(result),
        }),
    };
    let at = |value: bool, p: Tm| fun("$is", is(d, value), conclude(&known, value, p, var("$is")));
    let refl = apps(c::tree::c("Eq.refl", &[1]), [bool_ty(), d.clone()]);
    let proof = apps(
        c::tree::c("Bool.rec", &[0]),
        [
            motive,
            at(false, refute)?,
            at(true, sound)?,
            d.clone(),
            refl,
        ],
    );
    Some(Decision { proof, ..known })
}

/// The case `value` of a decision: `p` of its proposition, or of its
/// negation, and `equation` of `d === value`.
fn conclude(of: &Decision, value: bool, p: Tm, equation: Tm) -> Tm {
    let q = is(&of.bool, value);
    let side = if value { "Or.inl" } else { "Or.inr" };
    let both = apps(konst("And.intro"), [of.said(value), q, p, equation]);
    apps(konst(side), [of.yes(), of.no(), both])
}

/// `f(d) = f(v)`'s value, `result`, from `equation : d = v`: the
/// connective computes at the values of its operands.
fn at_operand(d: &Tm, v: bool, equation: &Tm, f: &dyn Fn(Tm) -> Tm, result: bool, p: Tm) -> Tm {
    let body = eq(bool_ty(), f(Tm::Bound { i: 1 }), bool_const(result));
    transport(&bool_ty(), d, &bool_const(v), equation, body, p)
}

fn refl(value: bool) -> Tm {
    apps(c::tree::c("Eq.refl", &[1]), [bool_ty(), bool_const(value)])
}

/// The decision of `d`, `!a`, from `prop`'s proof in each case of `a`.
fn unary(d: &Tm, prop: Tm, a: &Decision, by: &dyn Fn(Case) -> Option<Tm>) -> Option<Decision> {
    let known = Decision {
        prop,
        bool: d.clone(),
        proof: konst("True.intro"),
    };
    let goal = or(&known.yes(), &known.no());
    let proof = a.cases(a.proof.clone(), "$first", &goal, &|x| {
        let value = !x.value;
        let at = |t: Tm| app(konst("Bool.not"), t);
        let equation = at_operand(&a.bool, x.value, &x.equation, &at, value, refl(value));
        Some(conclude(&known, value, by(x)?, equation))
    })?;
    Some(Decision { proof, ..known })
}

/// The decision of `d`, a connective of `a` and `b`, from `prop`'s proof
/// in each of the four cases. Each operand's proof is bound once, so a
/// long chain of connectives has a proof as long as itself.
fn binary(
    form: Form<'_>,
    d: &Tm,
    prop: Tm,
    a: &Decision,
    b: &Decision,
    by: &dyn Fn(Case, Case) -> Option<Tm>,
) -> Option<Decision> {
    let known = Decision {
        prop,
        bool: d.clone(),
        proof: konst("True.intro"),
    };
    let goal = or(&known.yes(), &known.no());
    let body = a.cases(a.proof.clone(), "$first", &goal, &|x| {
        b.cases(var("$other"), "$second", &goal, &|y| {
            let x = Case {
                value: x.value,
                prop: x.prop.clone(),
                equation: x.equation.clone(),
            };
            let value = form.value(x.value, y.value);
            let first = |t: Tm| form.term(t, b.bool.clone());
            let second = |t: Tm| form.term(bool_const(x.value), t);
            let p = at_operand(&b.bool, y.value, &y.equation, &second, value, refl(value));
            let equation = at_operand(&a.bool, x.value, &x.equation, &first, value, p);
            Some(conclude(&known, value, by(x, y)?, equation))
        })
    })?;
    let proof = app(fun("$other", or(&b.yes(), &b.no()), body)?, b.proof.clone());
    Some(Decision { proof, ..known })
}

/// What `a === b` says of two `bool`s: the equation, or `<==>` of the
/// propositions they decide where a decider is among them.
fn same_prop(k: &c::kernel::Kernel<'_>, st: &mut Store, a: &Decision, b: &Decision) -> Tm {
    if has_decider(k, st, &a.bool) || has_decider(k, st, &b.bool) {
        and(&implies(&a.prop, &b.prop), &implies(&b.prop, &a.prop))
    } else {
        eq(bool_ty(), a.bool.clone(), b.bool.clone())
    }
}

/// `p ==> q` from `q`, or else from `!p`.
fn step(p: &Tm, q: &Tm, x: &Case, y: &Case) -> Option<Tm> {
    let body = if y.value {
        y.prop.clone()
    } else {
        from_false(q, app(x.prop.clone(), var("$given")))
    };
    fun("$given", p.clone(), body)
}

/// [`same_prop`], `prop`, at equal values of `a` and `b`, and its negation
/// at different ones.
fn same(a: &Decision, b: &Decision, prop: &Tm, x: Case, y: Case) -> Option<Tm> {
    let equal = x.value == y.value;
    if let Some(("And", _, args)) = spine(prop) {
        let &[there, back] = args.as_slice() else {
            return None;
        };
        if equal {
            let first = step(&a.prop, &b.prop, &x, &y)?;
            let second = step(&b.prop, &a.prop, &y, &x)?;
            return Some(apps(
                konst("And.intro"),
                [there.clone(), back.clone(), first, second],
            ));
        }
        let (forth, back) = parts(there, back, var("$same"));
        let falsity = if x.value {
            app(y.prop, app(forth, x.prop))
        } else {
            app(x.prop, app(back, y.prop))
        };
        return fun("$same", prop.clone(), falsity);
    }
    // `a === y` from `h : a === b` and `b === y`, the value of `b`
    let along = |h: &Tm| {
        let body = eq(bool_ty(), Tm::Bound { i: 1 }, bool_const(y.value));
        transport(&bool_ty(), &a.bool, &b.bool, h, body, y.equation.clone())
    };
    if equal {
        // both are the value `v`: `a === b` along `a === v` from `v === b`
        let v = bool_const(x.value);
        let turned = eq(bool_ty(), v.clone(), Tm::Bound { i: 1 });
        let from_v = transport(&bool_ty(), &b.bool, &v, &y.equation, turned, refl(x.value));
        let body = eq(bool_ty(), Tm::Bound { i: 1 }, b.bool.clone());
        return Some(transport(
            &bool_ty(),
            &a.bool,
            &v,
            &x.equation,
            body,
            from_v,
        ));
    }
    let h = var("$same");
    let falsity = if x.value {
        both_values(&a.bool, x.equation.clone(), along(&h))
    } else {
        both_values(&a.bool, along(&h), x.equation.clone())
    };
    fun("$same", prop.clone(), falsity)
}

#[cfg(test)]
mod tests {
    use super::super::search::{has_type, prop};
    use super::*;

    /// Every connective, alone and nested, at both values, over `bool`s and
    /// over comparisons: the kernel accepts the proposition's proof from
    /// the `bool`, and the `bool`'s value from the proposition.
    #[test]
    fn a_connective_and_what_it_decides_prove_each_other() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let (nat, bool) = (prop(st, &konst("Nat")), prop(st, &bool_ty()));
        let ble = |x: &str, y: &str| apps(konst("Nat.ble"), [var(x), var(y)]);
        let le = apps(konst("Nat.le"), [var("x"), var("y")]);
        let op = |name: &str, a: &Tm, b: &Tm| apps(konst(name), [a.clone(), b.clone()]);
        let no = |a: Tm| app(konst("Bool.not"), a);
        let forms = |a: &Tm, b: &Tm| {
            vec![
                no(a.clone()),
                op("Bool.or", &no(a.clone()), b),
                op("Bool.and", a, b),
                op("Bool.or", a, b),
                op("Bool.xor", a, b),
                no(op("Bool.xor", a, b)),
                super::super::logic::bool_eq(a.clone(), b.clone()),
            ]
        };
        let mut terms = forms(&var("a"), &var("b"));
        terms.extend(forms(&ble("x", "y"), &ble("y", "x")));
        terms.extend(forms(&ble("x", "y"), &var("b")));
        for inner in forms(&var("a"), &ble("x", "y")) {
            terms.extend(forms(&inner, &var("b")));
            terms.extend(forms(&var("b"), &inner));
        }
        for d in terms {
            for value in [true, false] {
                let ty = prop(st, &is(&d, value));
                let mut l = vec![
                    ("a".to_string(), bool.clone()),
                    ("b".to_string(), bool.clone()),
                    ("x".to_string(), nat.clone()),
                    ("y".to_string(), nat.clone()),
                    ("h".to_string(), ty.clone()),
                ];
                let facts = facts(&k, st, &d, value, &var("h"));
                assert!(!facts.is_empty(), "{d:?} is {value}");
                for (proof, says) in facts {
                    let says = prop(st, &says);
                    assert!(has_type(&k, st, &l, &proof, &says), "{d:?} is {value}");
                }
                let decision = to_prove(&k, st, &d, value).expect("a connective");
                l[4].1 = prop(st, &decision.said(value));
                let proof = decision.goal(value, &var("h")).expect("a proof");
                assert!(has_type(&k, st, &l, &proof, &ty), "{d:?} from {value}");
            }
        }
        // a decider alone, whose facts are its own lemmas
        let alone = ble("x", "y");
        for value in [true, false] {
            let says = |v: bool| if v { le.clone() } else { not(&le) };
            let l = vec![
                ("x".to_string(), nat.clone()),
                ("y".to_string(), nat.clone()),
                ("h".to_string(), prop(st, &says(value))),
            ];
            let decision = to_prove(&k, st, &alone, value).expect("a decider");
            assert_eq!(decision.said(value), says(value));
            let proof = decision.goal(value, &var("h")).expect("a proof");
            let ty = prop(st, &is(&alone, value));
            assert!(has_type(&k, st, &l, &proof, &ty));
        }
        assert!(to_prove(&k, st, &var("a"), false).is_none());
        assert!(!is_connective(&var("a")));
        assert!(!is_connective(&ble("x", "y")));
    }
}
