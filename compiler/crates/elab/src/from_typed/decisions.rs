//! A `bool` that decides a proposition, read as that proposition
//! (`logic.decide.facts`, `logic.hole.fact`): from `decide!(p || q) === true`
//! the fact `p || q`, from `=== false` the fact `!(p || q)`, and back for a
//! goal. So a proof on a branch of `if decide!(p || q)` uses the condition as
//! it is written, and takes no case of it.
//!
//! [`facts`] and [`to_prove`] read one `bool`. Both start from [`Reader`],
//! which gives, for a `bool` term `d` built as `decide!` builds one
//! ([`super::deciding`]), the proposition `P` it decides and a proof of
//! `Bool.Decides d P` ([`Decision`]): `P` and `d === true`, or `!P` and
//! `d === false`. The prelude has a lemma for each form, from the decisions of
//! its parts, and one for each of the four directions. A decider alone keeps
//! its own lemmas ([`deciders`]).

use super::deciding::Bound;
use super::decision::{After, Constructors, Decision, Into, Open, Recursor, is, not};
use super::holes::{instantiate, unshift};
use super::search::{bool_const, konst, spine, transport};
use super::{deciders, equations};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::TmTree as Tm;
use proverb_core::chapter13::tree::{app, apps, bool_ty, eq, var};
use proverb_store::terms::Store;

/// A form of a `bool` that decides a proposition, as `decide!` and the
/// operators of runtime code lower to them.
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
    /// A connective whose right side is under what the left leaves it to
    /// know.
    After(After, &'t Tm, &'t Tm),
    /// `let x: ty = value; body`.
    Let(&'t Tm, &'t Tm, &'t Tm),
    /// A `match`, or an `if`.
    Match(Box<Recursor<'t>>),
    /// A bounded `forall`, `body` under its variable.
    Below(&'t Tm),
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

type Kernel<'k> = c::kernel::Kernel<'k>;

/// The body of `fun _ => body`.
fn body(t: &Tm) -> Option<&Tm> {
    match t {
        Tm::Lam { body, .. } => Some(body),
        _ => None,
    }
}

/// The form of `d`, if it is one. A `match` and a `let` are forms where a
/// decider is in them: any other `bool` that is computed so is what the
/// program wrote, and is known by its value.
fn form<'t>(k: &Kernel<'_>, st: &mut Store, d: &'t Tm, role: Role) -> Option<Form<'t>> {
    let form = shape(k, d, role)?;
    let read = match &form {
        Form::Match(_) | Form::Let(..) => parts(&form).into_iter().any(|d| has_decider(k, st, d)),
        _ => true,
    };
    read.then_some(form)
}

/// The form that `d` is written in.
fn shape<'t>(k: &Kernel<'_>, d: &'t Tm, role: Role) -> Option<Form<'t>> {
    if let Tm::LetE { ty, value, body } = d {
        return Some(Form::Let(ty, value, body));
    }
    let (head, _, args) = spine(d)?;
    if let Some(after) = After::ALL.into_iter().find(|a| a.name() == head) {
        let &[a, b] = args.as_slice() else {
            return None;
        };
        return Some(Form::After(after, a, body(b)?));
    }
    Some(match (head, args.as_slice()) {
        ("Bool.not", &[a]) => match shape(k, a, role) {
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
        ("Bool.rec", &[_, no, b, a]) if matches!(spine(no), Some(("Bool.not", _, not)) if not == [b]) => {
            Form::Same(a, b)
        }
        ("Nat.all_below", &[_, p]) => Form::Below(body(p)?),
        _ => {
            let rec = Recursor::read(d, Into::Bool, |name| constructors(k, name))?;
            // at a constructor it is the arm for it
            if is_constructor(k, rec.name(), rec.value()) {
                return None;
            }
            Form::Match(Box::new(rec))
        }
    })
}

/// Whether `t` is a constructor of the inductive type `name` at its fields.
fn is_constructor(k: &Kernel<'_>, name: &str, t: &Tm) -> bool {
    let Some((head, _, _)) = spine(t) else {
        return false;
    };
    match name {
        "Bool" => ["Bool.true", "Bool.false"].contains(&head),
        _ => (k.inductives().find(|i| i.name == name))
            .is_some_and(|i| i.ctors.iter().any(|ctor| ctor.name == head)),
    }
}

/// The constructors of the inductive type `name`.
fn constructors(k: &Kernel<'_>, name: &str) -> Option<Constructors> {
    use proverb_core::proof_kernel::Term;
    if name == "Bool" {
        return Some(Constructors::bool());
    }
    let ind = k.inductives().find(|i| i.name == name)?;
    let fields = |ctor: &Term| {
        let (mut fields, mut t) = (vec![], ctor);
        while let Term::Pi { domain, body } = t {
            fields.push(&**domain);
            t = body;
        }
        let own = |ty: &&Term| {
            let mut head = *ty;
            while let Term::App { r#fn, .. } = head {
                head = r#fn;
            }
            match head {
                Term::Constant { name: head, .. } if head == name => Some(true),
                // a type inside another type of its own fields has more than
                // one motive
                _ if super::constants(ty).contains(name) => None,
                _ => Some(false),
            }
        };
        fields.iter().skip(ind.params as usize).map(own).collect()
    };
    Some(Constructors {
        params: ind.params as usize,
        fields: ind
            .ctors
            .iter()
            .map(|ctor| fields(&ctor.r#type))
            .collect::<Option<_>>()?,
    })
}

/// Whether [`facts`] and [`to_prove`] read `d`.
pub(super) fn is_connective(k: &Kernel<'_>, st: &mut Store, d: &Tm) -> bool {
    form(k, st, d, Role::Fact).is_some()
}

/// The `bool`s that a form is made of, each where it stands.
fn parts<'t>(form: &Form<'t>) -> Vec<&'t Tm> {
    match form {
        Form::Not(a) | Form::Let(_, _, a) | Form::Below(a) => vec![a],
        Form::And(a, b)
        | Form::Or(a, b)
        | Form::Implies(a, b)
        | Form::Same(a, b)
        | Form::NotDiffer(a, b)
        | Form::Differ(a, b)
        | Form::After(_, a, b) => vec![a, b],
        Form::Match(rec) => rec.arms(),
    }
}

/// Whether `d` is written with a decider, which only a proposition has:
/// `a === b` between two such is written `<==>`.
fn has_decider(k: &Kernel<'_>, st: &mut Store, d: &Tm) -> bool {
    match shape(k, d, Role::Fact) {
        Some(form) => parts(&form).into_iter().any(|d| has_decider(k, st, d)),
        None => deciders::read(k, st, d).is_some(),
    }
}

/// Whether `d` has a part that reads as `a ==> b` and as `!a || b`.
fn has_implication(k: &Kernel<'_>, d: &Tm) -> bool {
    matches!(shape(k, d, Role::Goal), Some(Form::Implies(..)))
        || shape(k, d, Role::Fact)
            .is_some_and(|form| parts(&form).into_iter().any(|d| has_implication(k, d)))
}

/// What a fact `h : d === value` says of `d`, with its proof: one
/// proposition, or two where a part of `d` reads as `a ==> b` and as
/// `!a || b`.
pub(super) fn facts(k: &Kernel<'_>, st: &mut Store, d: &Tm, value: bool, h: &Tm) -> Vec<(Tm, Tm)> {
    let first = read_fact(k, st, d, value, h);
    let second = has_implication(k, d)
        .then(|| Some(read(k, st, d, Role::Goal.at(value))?.fact(value, h)))
        .flatten();
    first.into_iter().chain(second).collect()
}

/// What `h : d === value` says of `d`, as a fact.
fn read_fact(k: &Kernel<'_>, st: &mut Store, d: &Tm, value: bool, h: &Tm) -> Option<(Tm, Tm)> {
    match form(k, st, d, Role::Fact)? {
        // `!a === v` is `a === !v`
        Form::Not(_) => equations::through_not(h, &is(d, value)),
        // `a ^ b === false` is `!(a ^ b) === true`, so that the two are the
        // same and not that they do not differ
        Form::Differ(..) if !value => {
            let not = |t: Tm| app(konst("Bool.not"), t);
            let body = eq(bool_ty(), not(Tm::Bound { i: 1 }), bool_const(true));
            let refl = apps(c::tree::c("Eq.refl", &[1]), [bool_ty(), bool_const(true)]);
            let h = transport(&bool_ty(), d, &bool_const(false), h, body, refl);
            Some(read(k, st, &not(d.clone()), Role::Fact)?.fact(true, &h))
        }
        _ => Some(read(k, st, d, Role::Fact.at(value))?.fact(value, h)),
    }
}

/// What `d` decides, for the goal `d === value`: a proof of what that says
/// ([`Decision::said`]) proves the goal ([`Decision::goal`]).
pub(super) fn to_prove(k: &Kernel<'_>, st: &mut Store, d: &Tm, value: bool) -> Option<Decision> {
    if !is_connective(k, st, d) && !has_decider(k, st, d) {
        return None;
    }
    read(k, st, d, Role::Goal.at(value))
}

/// What `d` decides.
fn read(k: &Kernel<'_>, st: &mut Store, d: &Tm, role: Role) -> Option<Decision> {
    let decision = Reader { k, st }.read(d, role, &mut Open::default())?;
    // the `bool` as it stands, which the decision's is but for the proofs in
    // it
    Some(Decision {
        bool: d.clone(),
        ..decision
    })
}

struct Reader<'r, 'k> {
    k: &'r Kernel<'k>,
    st: &'r mut Store,
}

impl Reader<'_, '_> {
    /// What `d` decides: a form its proposition, a decider its own, and any
    /// other `bool` term `b` that `b === true`.
    fn read(&mut self, d: &Tm, role: Role, open: &mut Open) -> Option<Decision> {
        if let Some(decision) = open.hypothesis(d) {
            return Some(decision);
        }
        if let Some(form) = form(self.k, self.st, d, role) {
            return self.form(form, role, open);
        }
        for value in [true, false] {
            if *d == bool_const(value) {
                return Some(Decision::known(value));
            }
        }
        Some(match deciders::read(self.k, self.st, d) {
            Some((by, prop)) => Decision::of(d.clone(), prop, |h| by.sound(h), |h| by.refute(h)),
            None => Decision::of_bool(d),
        })
    }

    fn form(&mut self, form: Form<'_>, role: Role, open: &mut Open) -> Option<Decision> {
        // an equation of propositions both uses and proves each of them
        let (left, right) = match form {
            Form::Not(_) => (role.at(false), role),
            Form::Implies(..) | Form::After(After::Implies, ..) => (role.at(false), role),
            Form::Same(..) | Form::NotDiffer(..) | Form::Differ(..) => (Role::Fact, Role::Fact),
            _ => (role, role),
        };
        let mut two = |a: &Tm, b: &Tm, open: &mut Open| {
            Some((self.read(a, left, open)?, self.read(b, right, open)?))
        };
        Some(match form {
            Form::Not(a) => Decision::not(self.read(a, left, open)?),
            Form::And(a, b) => {
                let (a, b) = two(a, b, open)?;
                Decision::and(a, b)
            }
            Form::Or(a, b) => {
                let (a, b) = two(a, b, open)?;
                Decision::or(a, b)
            }
            Form::Implies(a, b) => {
                let (a, b) = two(a, b, open)?;
                Decision::implies(a, b)
            }
            Form::Same(a, b) => {
                let (a, b) = two(a, b, open)?;
                self.same(a, b)
            }
            Form::NotDiffer(a, b) | Form::Differ(a, b) => {
                let (a, b) = two(a, b, open)?;
                let args = [a.bool.clone(), b.bool.clone()];
                let xor = apps(konst("Bool.xor"), args.clone());
                let Decision { prop, proof, .. } = self.same(a, b);
                let by = |lemma: &str| {
                    let args = args.iter().chain([&prop, &proof]).cloned();
                    apps(konst(lemma), args)
                };
                match form {
                    Form::Differ(..) => Decision {
                        proof: by("Bool.xor.decides"),
                        bool: xor,
                        prop: not(&prop),
                    },
                    _ => Decision {
                        proof: by("Bool.not_xor.decides"),
                        bool: app(konst("Bool.not"), xor),
                        prop,
                    },
                }
            }
            Form::After(after, a, b) => {
                let a = self.read(a, left, open)?;
                let x = open.name();
                let given = || a.goal(after.at(), &var(&x));
                let b = self.read(&under(b, &x, given), right, open)?;
                Decision::after(after, a, &x, b)
            }
            Form::Let(ty, value, body) => {
                let x = open.name();
                let body = self.read(&instantiate(body, &var(&x)), role, open)?;
                Decision::after_let(&x, ty, value, body)
            }
            Form::Match(rec) => rec
                .decision(open, |open, arm| self.read(arm, role, open).ok_or(()))
                .ok()??,
            Form::Below(p) => {
                let x = open.name();
                // `P ==> Q`, whose premise bounds the variable
                let p = self.read(&instantiate(p, &var(&x)), Role::Goal, open)?;
                let bound = Bound::of(&x, &p.prop, open)?;
                Decision::below(&bound.end, &x, p, &bound.out)
            }
        })
    }

    /// What `a === b` says of two `bool`s: the equation, or `<==>` of the
    /// propositions they decide where a decider is among them.
    fn same(&mut self, a: Decision, b: Decision) -> Decision {
        let mut decides = |d: &Tm| has_decider(self.k, self.st, d);
        if decides(&a.bool) || decides(&b.bool) {
            Decision::iff(a, b)
        } else {
            Decision::same(&a.bool, &b.bool)
        }
    }
}

/// The right side of a connective under what the left leaves it to know, `x`:
/// the body `b` of a function of what the left side's `bool` is. It gives the
/// right side that as `x`, and a proof in it may use the `bool` itself, which
/// `given` proves from `x`.
fn under(b: &Tm, x: &str, given: impl Fn() -> Tm) -> Tm {
    let b = match b {
        Tm::LetE { value, body, .. } if unshift(value, 1).is_none() => instantiate(body, &var(x)),
        _ => b.clone(),
    };
    unshift(&b, 1).unwrap_or_else(|| instantiate(&b, &given()))
}

#[cfg(test)]
mod tests {
    use super::super::search::{has_type, prop};
    use super::*;
    use c::tree::var;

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
                let proof = decision.goal(value, &var("h"));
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
            let proof = decision.goal(value, &var("h"));
            let ty = prop(st, &is(&alone, value));
            assert!(has_type(&k, st, &l, &proof, &ty));
        }
        assert!(to_prove(&k, st, &var("a"), false).is_none());
        assert!(!is_connective(&k, st, &var("a")));
        assert!(!is_connective(&k, st, &ble("x", "y")));
    }
}
