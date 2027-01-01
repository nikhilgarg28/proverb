//! The deciders that a program declares (`logic.decide.decider`), as Core
//! definitions: `D`, and the lemmas `D.sound`, `D.refute` and `D.complete`
//! by whose names proof search reads it ([`super::deciders`]).
//!
//! There are two kinds. [`equality`] is that of the trait `DecidableEq`. A
//! logic fn `f` marked `#[decidable]` has its own, `f.decide`: written from
//! its body ([`of_body`]), or the one that a proof states ([`stated`]). Both
//! give the same definitions after `D`: `D.ok`, that `D xs` decides `f xs`,
//! and the lemmas from it.
//!
//! `D` is as closed as `f` is. So `D.ok` reads neither, but the equations of
//! the two with their bodies.

use super::deciding::{self, Declarations, Undecided};
use super::fuel::{self, Fuel, Shape};
use super::logic::project_interface;
use super::trees::{bool_const, konst};
use super::{Interface, binding, holes};
use proverb_core::chapter13::TmTree as Tm;
use proverb_core::chapter13::tree::{app, apps, bool_ty, c, eq, lam, var};
use proverb_core::proof_kernel::Definition as KernelDefinition;
use proverb_core::proof_kernel::unfold::equation_name;
use std::sync::Arc;

/// The language item `std::logical::DecidableEq` (`gen.std.decidable-eq`).
pub(super) const DECIDABLE_EQ: &str = "logic.decidable_eq";

/// The decider of `a === b` at a type that has the trait `path`,
/// [`DECIDABLE_EQ`]: over the type, its witness, `a` and `b`.
pub(super) fn equality_name(path: &str) -> String {
    format!("{path}.decide")
}

/// A decider to declare. Each part names the binders as variables.
struct Decider {
    name: String,
    binders: Vec<(&'static str, Tm)>,
    /// The `bool` it is, and the proposition that decides.
    value: Tm,
    prop: Tm,
    /// The proposition from `h : D xs === true`, and that from `p`, a proof
    /// of the proposition.
    sound: Tm,
    complete: Tm,
}

/// The premise of a decider's lemma.
const PREMISE: &str = "$premise";

impl Decider {
    /// The definition of `D` and those of its lemmas: name, type, value.
    /// `None` for a term that does not close over the binders.
    fn definitions(self) -> Option<Vec<(String, Tm, Tm)>> {
        let close = |body: Tm, lambda: bool| {
            self.binders
                .iter()
                .rev()
                .try_fold(body, |body, (x, ty)| bind(x, ty.clone(), body, lambda))
        };
        let at = apps(c(&self.name, &[]), self.binders.iter().map(|(x, _)| var(x)));
        let says = |value: bool| eq(bool_ty(), at.clone(), bool_const(value));
        let not = |p: &Tm| bind(PREMISE, p.clone(), c("False", &[]), false);
        let lemma = |which: &str, premise: Tm, conclusion: Tm, proof: Tm| {
            Some((
                format!("{}.{which}", self.name),
                close(bind(PREMISE, premise.clone(), conclusion, false)?, false)?,
                close(bind(PREMISE, premise, proof, true)?, true)?,
            ))
        };
        // `!P` from `D xs === false`: a proof of `P` makes it `true` too
        let (no, p) = ("$no", var(PREMISE));
        let falsity = apps(
            c("Bool.eq_true.ne", &[]),
            [at.clone(), app(self.complete_at()?, p), var(no)],
        );
        let refute = bind(PREMISE, self.prop.clone(), falsity, true)?;
        Some(vec![
            (
                self.name.clone(),
                close(bool_ty(), false)?,
                close(self.value.clone(), true)?,
            ),
            lemma("sound", says(true), self.prop.clone(), self.sound.clone())?,
            lemma(
                "complete",
                self.prop.clone(),
                says(true),
                self.complete.clone(),
            )?,
            (
                format!("{}.refute", self.name),
                close(bind(no, says(false), not(&self.prop)?, false)?, false)?,
                close(bind(no, says(false), refute, true)?, true)?,
            ),
        ])
    }

    /// `fun p: P => complete`, over the binders.
    fn complete_at(&self) -> Option<Tm> {
        bind(PREMISE, self.prop.clone(), self.complete.clone(), true)
    }
}

/// `fun x: ty => body` or `Π x: ty. body`, where `body` names `x`.
fn bind(x: &str, ty: Tm, body: Tm, lambda: bool) -> Option<Tm> {
    let (domain, body) = (Arc::new(ty), Arc::new(binding::var(body, x)?));
    Some(if lambda {
        Tm::Lam { domain, body }
    } else {
        Tm::Pi { domain, body }
    })
}

/// A definition to be admitted: its name, type and value.
pub(super) type Definition = (String, Tm, Tm);

/// The parameters of a logic fn as named variables, over which the terms of
/// its decider are written.
struct Parameters(Vec<(String, Tm)>);

impl Parameters {
    /// Those of a fn of type `ty`, and its result over them.
    fn of(ty: &Tm) -> (Parameters, Tm) {
        let (mut xs, mut ty) = (vec![], ty.clone());
        while let Tm::Pi { domain, body } = ty {
            let x = format!("$x{}", xs.len());
            ty = holes::instantiate(&body, &var(&x));
            xs.push((x, Arc::unwrap_or_clone(domain)));
        }
        (Parameters(xs), ty)
    }

    fn vars(&self) -> impl Iterator<Item = Tm> {
        self.0.iter().map(|(x, _)| var(x))
    }

    /// The constant `name` at the parameters.
    fn at(&self, name: &str) -> Tm {
        apps(konst(name), self.vars())
    }

    /// The body of `fun xs => body`.
    fn enter(&self, value: &Tm) -> Option<Tm> {
        self.0.iter().try_fold(value.clone(), |t, (x, _)| match t {
            Tm::Lam { body, .. } => Some(holes::instantiate(&body, &var(x))),
            _ => None,
        })
    }

    fn over(&self, body: Tm, lambda: bool) -> Option<Tm> {
        let mut binders = self.0.iter().rev();
        binders.try_fold(body, |body, (x, ty)| bind(x, ty.clone(), body, lambda))
    }

    fn fun(&self, body: Tm) -> Option<Tm> {
        self.over(body, true)
    }

    fn all(&self, body: Tm) -> Option<Tm> {
        self.over(body, false)
    }
}

/// `f xs` and its equation with the value that `f` is defined as.
pub(super) struct Opened<'f> {
    pub name: &'f str,
    /// Whether the kernel sees through `f`.
    pub closed: bool,
    /// Whether the equation is one of functions, `f = fun xs => ..`, as that
    /// of a fn that calls itself is, and the universe of its type.
    pub whole: Option<u32>,
}

impl Opened<'_> {
    /// `f xs = body`, for `value`, `fun xs => body`.
    fn equation(&self, xs: &Parameters, ty: &Tm, result: &Tm, value: &Tm, body: &Tm) -> Tm {
        if !self.closed {
            return apps(c("Eq.refl", &[1]), [result.clone(), body.clone()]);
        }
        let equation = equation_name(self.name);
        let Some(level) = self.whole else {
            return xs.at(&equation);
        };
        // `f xs = g xs` along `f = g`
        let bound = |i| Tm::Bound { i };
        let motive = eq(result.clone(), xs.at(self.name), apps(bound(1), xs.vars()));
        let is_f = apps(c("Eq", &[level]), [ty.clone(), konst(self.name), bound(0)]);
        let motive = Tm::Lam {
            domain: Arc::new(ty.clone()),
            body: Arc::new(Tm::Lam {
                domain: Arc::new(is_f),
                body: Arc::new(motive),
            }),
        };
        let refl = apps(c("Eq.refl", &[1]), [result.clone(), xs.at(self.name)]);
        apps(
            c("Eq.rec", &[0, level]),
            [
                ty.clone(),
                konst(self.name),
                motive,
                refl,
                value.clone(),
                konst(&equation),
            ],
        )
    }
}

/// The decider `d` of a logic fn, closed, with its equation: one of functions
/// where that of the fn is, as [`Opened::whole`] says.
pub(super) fn with_equation(
    d: &KernelDefinition,
    whole: Option<u32>,
) -> Result<Vec<KernelDefinition>, String> {
    use proverb_core::proof_kernel::Term;
    // one over a type is in the universe above the types
    let (mut level, mut arity, mut ty): (_, _, &Term) = (1, 0, &d.r#type);
    while let Term::Pi { domain, body } = ty {
        if **domain == (Term::Sort { level: 1.into() }) {
            level = 2;
        }
        (arity, ty) = (arity + 1, body);
    }
    let (result, arity) = whole.map_or((1, arity), |level| (level, 0));
    proverb_core::proof_kernel::unfold::definition(d, level, result, arity)
}

/// `Bool.Decides d p`.
fn decides(d: Tm, p: Tm) -> Tm {
    apps(konst("Bool.Decides"), [d, p])
}

/// The name of the proof that a fn's decider decides it.
fn ok_name(decider: &str) -> String {
    format!("{decider}.ok")
}

/// The lemmas of the decider `d` of the call `prop`, from `d.ok`.
fn lemmas(d: &str, prop: &Tm, xs: &Parameters) -> Option<Vec<Definition>> {
    let bool = xs.at(d);
    let is = |value: bool| eq(bool_ty(), bool.clone(), bool_const(value));
    let not = bind("$p", prop.clone(), konst("False"), false)?;
    let lemma = |which: &str, given: Tm, conclusion: Tm| {
        let by = [&bool, prop, &xs.at(&ok_name(d)), &var(PREMISE)].map(Tm::clone);
        let proof = apps(konst(&format!("Bool.decides.{which}")), by);
        Some((
            format!("{d}.{which}"),
            xs.all(bind(PREMISE, given.clone(), conclusion, false)?)?,
            xs.fun(bind(PREMISE, given, proof, true)?)?,
        ))
    };
    Some(vec![
        lemma("sound", is(true), prop.clone())?,
        lemma("complete", prop.clone(), is(true))?,
        lemma("refute", is(false), not)?,
    ])
}

/// The decider of a logic fn, to be admitted in this order.
pub(super) enum Decides {
    /// `D`, and what is proved of it. `D` is to be closed with its equation
    /// where `f` is.
    Plain {
        decider: Box<Definition>,
        proved: Vec<Definition>,
    },
    /// The same by recursion on `f`'s measure: `D` and `D.ok` from the shape
    /// and the functional of each.
    Measured {
        decider: Box<(String, Fuel, Tm)>,
        ok: Box<(String, Fuel, Tm)>,
        proved: Vec<Definition>,
    },
}

impl Decides {
    /// The `bool`, over the fn's parameters.
    pub fn bool(&self) -> &Tm {
        match self {
            Decides::Plain { decider, .. } => &decider.2,
            Decides::Measured { decider, .. } => &decider.2,
        }
    }
}

/// The variable that the calls of itself in a fn's body call.
const SELF: &str = "$self";

/// The decider of `f` written from its body (`logic.decide.fn`): `value` is
/// `fun xs => P`, with its proofs found and with the marks that a decider
/// reads. `Ok(None)` for a body that the reader's terms do not close over.
pub(super) fn of_body(
    env: &dyn Declarations,
    f: &Opened<'_>,
    ty: &Tm,
    value: &Tm,
    measure: Option<&Fuel>,
) -> Result<Option<Decides>, Undecided> {
    let (xs, prop) = Parameters::of(ty);
    let Some(body) = xs.enter(value) else {
        return Ok(None);
    };
    let d = deciding::decider_name(f.name);
    let Some(shape) = measure else {
        let p = deciding::decide(env, &body)?;
        let equation = f.equation(&xs, ty, &prop, &deciding::plain(value), &p.prop);
        let decider = Opened { name: &d, ..*f };
        return Ok(plain(
            xs.at(f.name),
            &decider,
            &xs,
            p.bool,
            p.prop,
            equation,
            p.proof,
        ));
    };
    let Tm::Lam { body, .. } = body else {
        return Ok(None);
    };
    let p = deciding::decide_with(env, &holes::instantiate(&body, &var(SELF)), SELF)?;
    Ok(measured(f.name, d, &xs, shape, p))
}

/// The decider `opened` of `call`, a call of a fn at some of `xs`, defined as
/// `bool`, from `proof`, that `bool` decides `prop`, and the equation of
/// `call` with `prop`.
fn plain(
    call: Tm,
    opened: &Opened<'_>,
    xs: &Parameters,
    bool: Tm,
    prop: Tm,
    equation: Tm,
    proof: Tm,
) -> Option<Decides> {
    let d = opened.name;
    let (ty, value) = (xs.all(bool_ty())?, xs.fun(bool.clone())?);
    let own = opened.equation(xs, &ty, &bool_ty(), &value, &bool);
    let ok = apps(
        konst("Bool.decides.along"),
        [xs.at(d), bool, call.clone(), prop, own, equation, proof],
    );
    let mut proved = vec![(
        ok_name(d),
        xs.all(decides(xs.at(d), call.clone()))?,
        xs.fun(ok)?,
    )];
    proved.extend(lemmas(d, &call, xs)?);
    Some(Decides::Plain {
        decider: Box::new((d.to_string(), ty, value)),
        proved,
    })
}

/// The decider of `f`, whose body calls [`SELF`] below its measure, from the
/// decision `p` of that body.
fn measured(
    f: &str,
    d: String,
    xs: &Parameters,
    shape: &Fuel,
    p: super::decision::Decision<Tm>,
) -> Option<Decides> {
    let own = shape.own();
    let n = own.domains.len() as u32;
    let at = |name: &str| apps(konst(name), (0..n).rev().map(|i| Tm::Bound { i }));
    let returns = |path: String, ret: Tm, level: u32| {
        Fuel::alone(Shape {
            path,
            ret,
            level,
            ..own.clone()
        })
    };
    let decider = returns(d.clone(), bool_ty(), 1);
    let ok = returns(ok_name(&d), decides(at(&d), at(f)), 0);
    let vars: Vec<Tm> = xs.vars().collect();
    let names: Vec<String> = xs.0.iter().map(|(x, _)| x.clone()).collect();
    // `fun xs (self: ..) => body`, a functional of this shape
    let functional = |shape: &Fuel, body: Tm| {
        let [recursion] = &fuel::rec_domains(shape, &names[..own.generic])[..] else {
            return None;
        };
        let recursion = fuel::named(recursion, &names);
        xs.fun(bind(SELF, recursion, body, true)?)
    };
    // a call of itself in each version of the body: `f`, `d`, and the proof
    // being given
    let calls = |shape: &Fuel| fuel::rec_values(shape, &vars).pop();
    let (calls_f, calls_d) = (calls(shape)?, calls(&decider)?);
    let itself = |which: &str, by: Tm| (super::decision::version(SELF, which), by);
    let body = |name: &str, calls: &Tm| app(xs.at(&fuel::body_name(name)), calls.clone());
    let proof = apps(
        konst("Bool.decides.along"),
        [
            xs.at(&d),
            body(&d, &calls_d),
            xs.at(f),
            body(f, &calls_f),
            xs.at(&fuel::unfold_name(&d)),
            xs.at(&fuel::unfold_name(f)),
            p.proof.subst(&[
                itself("prop", calls_f.clone()),
                itself("bool", calls_d.clone()),
                itself("proof", var(SELF)),
            ]),
        ],
    );
    let bool = p.bool.subst(&[itself("bool", var(SELF))]);
    let proved = lemmas(&d, &xs.at(f), xs)?;
    Some(Decides::Measured {
        ok: Box::new((ok_name(&d), ok.clone(), functional(&ok, proof)?)),
        decider: Box::new((d, decider.clone(), functional(&decider, bool)?)),
        proved,
    })
}

/// The decider of `f` that the proof `p`, of type `ty`, states
/// (`logic.decide.fn.proof`), where `f` and `p` have `own` parameters after
/// those for types and evidence. `None` where `p` does not state
/// `d(xs) === true <==> f(xs)`.
pub(super) fn stated(
    env: &dyn Declarations,
    f: &str,
    closed: bool,
    p: &str,
    ty: &Tm,
    own: usize,
) -> Option<Decides> {
    let (xs, says) = Parameters::of(ty);
    let Some(("And", _, sides)) = super::trees::spine(&says) else {
        return None;
    };
    let &[to, back] = sides.as_slice() else {
        return None;
    };
    let implies = |t: &Tm| match t {
        Tm::Pi { domain, body } => Some(((**domain).clone(), holes::unshift(body, 1)?)),
        _ => None,
    };
    let ((is_true, prop), converse) = (implies(to)?, implies(back)?);
    if converse != (prop.clone(), is_true.clone()) {
        return None;
    }
    let Some(("Eq", _, equation)) = super::trees::spine(&is_true) else {
        return None;
    };
    let &[of, bool, value] = equation.as_slice() else {
        return None;
    };
    if *of != bool_ty() || *value != bool_const(true) {
        return None;
    }
    // a call of a logic fn at the parameters, each once and in order
    let calls = |t: &Tm| {
        let (name, _, args) = super::trees::spine(t)?;
        let mut left = xs.0.iter().enumerate();
        let mut taken = vec![];
        for a in args {
            let Tm::Var { x } = a else { return None };
            taken.push(left.find(|(_, (y, _))| x == y)?.0);
        }
        let first = xs.0.len().checked_sub(own)?;
        let all = (first..xs.0.len()).all(|i| taken.contains(&i));
        (all && env.logic_fn(name)).then(|| name.to_string())
    };
    if calls(&prop)? != f {
        return None;
    }
    calls(bool)?;
    let half = |side: &str, h: Tm| app(apps(konst(side), [to.clone(), back.clone(), xs.at(p)]), h);
    // `P` from `d(xs) === true`, and `!P` from `d(xs) === false`: a proof of
    // `P` makes it `true` too
    let given = Tm::Bound { i: 0 };
    let sound = half("And.left", given.clone());
    let refute = {
        let is_true = half("And.right", given);
        let falsity = apps(
            konst("Bool.eq_true.ne"),
            [bool.clone(), is_true, Tm::Bound { i: 1 }],
        );
        lam(prop.clone(), falsity)
    };
    let is_false = eq(bool_ty(), bool.clone(), bool_const(false));
    let decision = apps(
        konst("Bool.decides"),
        [
            bool.clone(),
            prop.clone(),
            lam(is_true.clone(), sound),
            lam(is_false, refute),
        ],
    );
    let equation = apps(c("Eq.refl", &[1]), [Tm::Sort { u: 0.into() }, prop.clone()]);
    // the fns that `p` relates may call themselves, and this does not
    let opened = Opened {
        name: &deciding::decider_name(f),
        closed,
        whole: None,
    };
    let call = prop.clone();
    plain(call, &opened, &xs, bool.clone(), prop, equation, decision)
}

/// The decider of `a === b` that the trait `path` declares, from its
/// interface: `same` with the two halves of `decides`.
pub(super) fn equality(
    env: &super::Env,
    path: &str,
    interface: &Interface,
) -> Option<Vec<(String, Tm, Tm)>> {
    let (ty, w, a, b) = ("$type", "$witness", "$a", "$b");
    let member = |name: &str| {
        let f = project_interface(env, interface, name, &[var(ty)], var(w))?;
        Some(apps(f, [var(a), var(b)]))
    };
    let value = member("same")?;
    let prop = eq(var(ty), var(a), var(b));
    // `same(a, b) === true <==> a === b`, both ways
    let says = eq(bool_ty(), value.clone(), bool_const(true));
    let half = |side: &str| {
        let implies = |p: &Tm, q: &Tm| bind(PREMISE, p.clone(), q.clone(), false);
        let decides = [
            implies(&says, &prop)?,
            implies(&prop, &says)?,
            member("decides")?,
        ];
        Some(app(apps(c(side, &[]), decides), var(PREMISE)))
    };
    Decider {
        name: equality_name(path),
        binders: vec![
            (ty, Tm::Sort { u: 1.into() }),
            (
                w,
                app(
                    c(
                        &interface.name,
                        &vec![1; env.adt_slots(&interface.name).len()],
                    ),
                    var(ty),
                ),
            ),
            (a, var(ty)),
            (b, var(ty)),
        ],
        sound: half("And.left")?,
        complete: half("And.right")?,
        value,
        prop,
    }
    .definitions()
}
