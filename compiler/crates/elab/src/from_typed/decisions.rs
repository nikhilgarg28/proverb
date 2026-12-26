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
use super::decision::{After, Constructors, Decision, Into, Open, Recursor, not};
use super::search::{decided, decided_as};
use super::term::{Along, Tm, bool_const, bool_eq, bool_value, head_const, konst, spine, tm};
use super::{deciders, equations};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{Terms, View, instantiate, mk, unshift};
use proverb_store::terms::Store;

/// A form of a `bool` that decides a proposition, as `decide!` and the
/// operators of runtime code lower to them.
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
    /// A connective whose right side is under what the left leaves it to
    /// know.
    After(After, Tm, Tm),
    /// `let x: ty = value; body`.
    Let {
        ty: Tm,
        value: Tm,
        body: Tm,
    },
    /// A `match`, or an `if`.
    Match(Box<Recursor>),
    /// A bounded `forall`, `body` under its variable.
    Below(Tm),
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
fn body(st: &Store, t: Tm) -> Option<Tm> {
    match st.tm_view(t) {
        View::Lam { body, .. } => Some(body),
        _ => None,
    }
}

/// The form of `d`, if it is one. A `match` and a `let` are forms where a
/// decider is in them: any other `bool` that is computed so is what the
/// program wrote, and is known by its value.
fn form(k: &Kernel<'_>, st: &mut Store, d: Tm, role: Role) -> Option<Form> {
    let form = shape(k, st, d, role)?;
    let read = match &form {
        Form::Match(_) | Form::Let { .. } => {
            (parts(st, &form).into_iter()).any(|d| has_decider(k, st, d))
        }
        _ => true,
    };
    read.then_some(form)
}

/// The form that `d` is written in.
fn shape(k: &Kernel<'_>, st: &Store, d: Tm, role: Role) -> Option<Form> {
    if let View::LetE { ty, value, body } = st.tm_view(d) {
        return Some(Form::Let { ty, value, body });
    }
    let (head, _, args) = spine(st, d)?;
    if let Some(after) = After::ALL.into_iter().find(|a| a.name() == head) {
        let &[a, b] = &args[..] else {
            return None;
        };
        return Some(Form::After(after, a, body(st, b)?));
    }
    Some(match (head, &args[..]) {
        ("Bool.not", &[a]) => match shape(k, st, a, role) {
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
        ("Bool.rec", &[_, no, b, a]) if matches!(spine(st, no), Some(("Bool.not", _, not)) if not == [b]) => {
            Form::Same(a, b)
        }
        ("Nat.all_below", &[_, p]) => Form::Below(body(st, p)?),
        _ => {
            let rec = Recursor::read(st, d, Into::Bool, |name, hypotheses| {
                constructors(k, name, hypotheses)
            })?;
            // at a constructor it is the arm for it
            if is_constructor(k, st, rec.name(), rec.value()) {
                return None;
            }
            Form::Match(Box::new(rec))
        }
    })
}

/// Whether `t` is a constructor of the inductive type `name` at its fields.
fn is_constructor(k: &Kernel<'_>, st: &Store, name: &str, t: Tm) -> bool {
    let Some(head) = head_const(st, t) else {
        return false;
    };
    match name {
        "Bool" => ["Bool.true", "Bool.false"].contains(&head),
        _ => (k.inductives().find(|i| i.name == name))
            .is_some_and(|i| i.ctors.iter().any(|ctor| ctor.name == head)),
    }
}

/// The constructors of the inductive type `name`, as case analysis on it takes
/// them: with `hypotheses` for the fields of the type itself, or with none.
fn constructors(k: &Kernel<'_>, name: &str, hypotheses: bool) -> Option<Constructors> {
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
                _ if !hypotheses => Some(false),
                Term::Constant { name: head, .. } if head == name => Some(true),
                // a type inside another type of its own fields has more than
                // one motive
                _ if ty.constants().contains(name) => None,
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
pub(super) fn is_connective(k: &Kernel<'_>, st: &mut Store, d: Tm) -> bool {
    form(k, st, d, Role::Fact).is_some()
}

/// The `bool`s that a form is made of, each where it stands.
fn parts(st: &Store, form: &Form) -> Vec<Tm> {
    match *form {
        Form::Not(a) | Form::Let { body: a, .. } | Form::Below(a) => vec![a],
        Form::And(a, b)
        | Form::Or(a, b)
        | Form::Implies(a, b)
        | Form::Same(a, b)
        | Form::NotDiffer(a, b)
        | Form::Differ(a, b)
        | Form::After(_, a, b) => vec![a, b],
        Form::Match(ref rec) => rec.arms(st),
    }
}

/// Whether `d` is written with a decider, which only a proposition has:
/// `a === b` between two such is written `<==>`.
fn has_decider(k: &Kernel<'_>, st: &mut Store, d: Tm) -> bool {
    match shape(k, st, d, Role::Fact) {
        Some(form) => (parts(st, &form).into_iter()).any(|d| has_decider(k, st, d)),
        None => deciders::read(k, st, d).is_some(),
    }
}

/// Whether `d` has a part that reads as `a ==> b` and as `!a || b`.
fn has_implication(k: &Kernel<'_>, st: &Store, d: Tm) -> bool {
    matches!(shape(k, st, d, Role::Goal), Some(Form::Implies(..)))
        || shape(k, st, d, Role::Fact)
            .is_some_and(|form| (parts(st, &form).into_iter()).any(|d| has_implication(k, st, d)))
}

/// What a fact `h : d === value` says of `d`, with its proof: one
/// proposition, or two where a part of `d` reads as `a ==> b` and as
/// `!a || b`.
pub(super) fn facts(k: &Kernel<'_>, st: &mut Store, d: Tm, value: bool, h: Tm) -> Vec<(Tm, Tm)> {
    let Some(form) = form(k, st, d, Role::Fact) else {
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
            let body = {
                let not = tm!(st, ["Bool.not" {1}]);
                bool_eq(st, not, true)
            };
            let (ty, no) = (konst(st, "Bool"), bool_const(st, false));
            let refl = decided_as(st, true);
            let h = Along::new(ty, d, no, h).transport(st, body, refl);
            let same = tm!(st, ["Bool.not" d]);
            read(k, st, same, Role::Fact).map(|d| d.fact(st, true, h))
        }
        _ => read(k, st, d, Role::Fact.at(value)).map(|d| d.fact(st, value, h)),
    };
    let second = has_implication(k, st, d)
        .then(|| Some(read(k, st, d, Role::Goal.at(value))?.fact(st, value, h)))
        .flatten();
    first.into_iter().chain(second).collect()
}

/// What `d` decides, for the goal `d === value`: a proof of what that says
/// ([`Decision::said`]) proves the goal ([`Decision::goal`]).
pub(super) fn to_prove(k: &Kernel<'_>, st: &mut Store, d: Tm, value: bool) -> Option<Decision> {
    if !is_connective(k, st, d) && !has_decider(k, st, d) {
        return None;
    }
    read(k, st, d, Role::Goal.at(value))
}

/// What `d` decides.
fn read(k: &Kernel<'_>, st: &mut Store, d: Tm, role: Role) -> Option<Decision> {
    let decision = Reader { k, st }.read(d, role, &mut Open::default())?;
    // the `bool` as it stands, which the decision's is but for the proofs in
    // it
    Some(Decision {
        bool: d,
        ..decision
    })
}

/// `p` from `h : !!p`, where `p` is a comparison of numbers or says which
/// value a `bool` has.
pub(super) fn undenied(st: &mut Store, p: Tm, h: Tm) -> Option<Tm> {
    let (d, value, by) = match decided(st, p) {
        Some((d, value)) => (d, value, None),
        None => {
            let by = deciders::of(st, p)?;
            (by.term(), true, Some(by))
        }
    };
    Some(by_value(st, d, p, &mut |st, is, equation| {
        let no = match (is == value, by) {
            (true, None) => return equation,
            (true, Some(by)) => return by.sound(st, equation),
            (false, None) => not_value(st, d, value, equation),
            (false, Some(by)) => by.refute(st, equation),
        };
        tm!(st, ["False.elim" @[0] p [h no]])
    }))
}

/// `d === !value` from `no : !(d === value)`.
pub(super) fn other_value(st: &mut Store, d: Tm, value: bool, no: Tm) -> Tm {
    let goal = bool_eq(st, d, !value);
    by_value(st, d, goal, &mut |st, is, equation| {
        if is != value {
            return equation;
        }
        tm!(st, ["False.elim" @[0] goal [no equation]])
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

struct Reader<'r, 'k> {
    k: &'r Kernel<'k>,
    st: &'r mut Store,
}

impl Reader<'_, '_> {
    /// What `d` decides: a form its proposition, a decider its own, and any
    /// other `bool` term `b` that `b === true`.
    fn read(&mut self, d: Tm, role: Role, open: &mut Open) -> Option<Decision> {
        if let Some(decision) = open.hypothesis(self.st, d) {
            return Some(decision);
        }
        if let Some(form) = form(self.k, self.st, d, role) {
            return self.form(form, role, open);
        }
        if let Some(value) = bool_value(self.st, d) {
            return Some(Decision::known(self.st, value));
        }
        Some(match deciders::read(self.k, self.st, d) {
            Some((by, prop)) => {
                let (sound, refute) = (
                    |st: &mut _, h| by.sound(st, h),
                    |st: &mut _, h| by.refute(st, h),
                );
                Decision::of(self.st, d, prop, sound, refute)
            }
            None => Decision::of_bool(self.st, d),
        })
    }

    fn form(&mut self, form: Form, role: Role, open: &mut Open) -> Option<Decision> {
        // an equation of propositions both uses and proves each of them
        let (left, right) = match form {
            Form::Not(_) | Form::Implies(..) | Form::After(After::Implies, ..) => {
                (role.at(false), role)
            }
            Form::Same(..) | Form::NotDiffer(..) | Form::Differ(..) => (Role::Fact, Role::Fact),
            _ => (role, role),
        };
        let two = |reader: &mut Self, a: Tm, b: Tm, open: &mut Open| {
            Some((reader.read(a, left, open)?, reader.read(b, right, open)?))
        };
        Some(match form {
            Form::Not(a) => {
                let a = self.read(a, left, open)?;
                Decision::not(self.st, a)
            }
            Form::And(a, b) => {
                let (a, b) = two(self, a, b, open)?;
                Decision::and(self.st, a, b)
            }
            Form::Or(a, b) => {
                let (a, b) = two(self, a, b, open)?;
                Decision::or(self.st, a, b)
            }
            Form::Implies(a, b) => {
                let (a, b) = two(self, a, b, open)?;
                Decision::implies(self.st, a, b)
            }
            Form::Same(a, b) => {
                let (a, b) = two(self, a, b, open)?;
                self.same(a, b)
            }
            Form::NotDiffer(a, b) | Form::Differ(a, b) => {
                let differ = matches!(form, Form::Differ(..));
                let (a, b) = two(self, a, b, open)?;
                let Decision { prop, proof, .. } = self.same(a, b);
                let (st, a, b) = (&mut *self.st, a.bool, b.bool);
                if differ {
                    Decision {
                        prop: not(st, prop),
                        bool: tm!(st, ["Bool.xor" a b]),
                        proof: tm!(st, ["Bool.xor.decides" a b prop proof]),
                    }
                } else {
                    Decision {
                        prop,
                        bool: tm!(st, ["Bool.not" ["Bool.xor" a b]]),
                        proof: tm!(st, ["Bool.not_xor.decides" a b prop proof]),
                    }
                }
            }
            Form::After(after, a, b) => {
                let a = self.read(a, left, open)?;
                let x = open.var(self.st);
                let b = under(self.st, b, x, |st| a.goal(st, after.at(), x));
                let b = self.read(b, right, open)?;
                Decision::after(self.st, after, a, x, b)
            }
            Form::Let { ty, value, body } => {
                let x = open.var(self.st);
                let body = instantiate(self.st, body, x);
                let body = self.read(body, role, open)?;
                Decision::after_let(self.st, x, ty, value, body)
            }
            Form::Match(rec) => {
                let k = self.k;
                rec.decision(self.st, open, |st, open, arm| {
                    Reader { k, st }.read(arm, role, open).ok_or(())
                })
                .ok()??
            }
            Form::Below(p) => {
                let x = open.var(self.st);
                // `P ==> Q`, whose premise bounds the variable
                let p = instantiate(self.st, p, x);
                let p = self.read(p, Role::Goal, open)?;
                let bound = Bound::of(self.st, x, p.prop, open)?;
                Decision::below(self.st, bound.end, x, p, bound.out)
            }
        })
    }

    /// What `a === b` says of two `bool`s: the equation, or `<==>` of the
    /// propositions they decide where a decider is among them.
    fn same(&mut self, a: Decision, b: Decision) -> Decision {
        let mut decides = |d: Tm| has_decider(self.k, self.st, d);
        if decides(a.bool) || decides(b.bool) {
            Decision::iff(self.st, a, b)
        } else {
            Decision::same(self.st, a.bool, b.bool)
        }
    }
}

/// The right side of a connective under what the left leaves it to know, `x`:
/// the body `b` of a function of what the left side's `bool` is. It gives the
/// right side that as `x`, and a proof in it may use the `bool` itself, which
/// `given` proves from `x`.
fn under(st: &mut Store, b: Tm, x: Tm, given: impl FnOnce(&mut Store) -> Tm) -> Tm {
    let b = match st.tm_view(b) {
        View::LetE { value, body, .. } if unshift(st, value, 1).is_none() => {
            instantiate(st, body, x)
        }
        _ => b,
    };
    unshift(st, b, 1).unwrap_or_else(|| {
        let given = given(st);
        instantiate(st, b, given)
    })
}

#[cfg(test)]
mod tests {
    use super::super::decision::same_bool;
    use super::super::search::{has_type, prop};
    use super::*;
    use c::terms::mk;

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
                same_bool(st, a, b),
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
                let proof = decision.goal(st, value, h);
                assert!(has_type(&k, st, &l, proof, &prop(is)), "{d:?} from {value}");
            }
        }
        // a decider alone, whose facts are its own lemmas
        let le = tm!(st, ["Nat.le" x y]);
        for value in [true, false] {
            let says = if value { le } else { not(st, le) };
            let decision = to_prove(&k, st, xy, value).expect("a decider");
            assert_eq!(decision.said(st, value), says);
            let proof = decision.goal(st, value, h);
            let ty = prop(bool_eq(st, xy, value));
            assert!(has_type(&k, st, &with(says), proof, &ty));
        }
        assert!(to_prove(&k, st, a, false).is_none());
        assert!(!is_connective(&k, st, a));
        assert!(!is_connective(&k, st, xy));
    }

    /// [`same_bool`] is `a === b` on `bool` as `decide!` lowers it.
    #[test]
    fn the_same_bools_are_written_as_lowering_writes_them() {
        let st = &mut c::new_store();
        let [a, b] = ["a", "b"].map(c::tree::var);
        let lowered = super::super::logic::bool_eq(a.clone(), b.clone());
        let lowered = c::tree::id(st, &lowered);
        let [a, b] = [a, b].map(|t| c::tree::id(st, &t));
        assert_eq!(same_bool(st, a, b), lowered);
    }
}
