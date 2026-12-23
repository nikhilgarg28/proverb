//! Spike: `prove!(P) by |g: Goal| ..`, a proof found by a logic fn.
//!
//! The strategy is an ordinary logic fn from the goal, as data, to
//! `Option<Proof>`, a proof as data. It is run here ([`super::run`]) and
//! what it returns is built into a term the kernel checks, so a wrong
//! strategy proves nothing.
//!
//! The library side is `strategy.prvb`: `Goal`, `Term` and `Proof` are
//! declared there, and so are the built-in steps, which this module runs in
//! place of their bodies (the entries of [`STEPS`]).
//!
//! The hole for a strategy `s` with `names!(f, ..)` is a hole at
//! `MARK -> what each name gives -> s = s -> P`, as for `auto!`, applied to
//! the proofs of the premises.

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use proverb_core::chapter13 as c;
use proverb_core::chapter13::tree::{app, apps, eq, lam, nat, pi, var};
use proverb_store::terms::Store;
use proverb_typed as t;

use c::TmTree as Tm;

use super::auto::{self, Auto, Branch, GIVEN, Given};
use super::holes::{instantiate, shift, unshift};
use super::run::{
    Data, Host, Machine, R, Stop, Thunk, Val, boolean, code_of, data, done, quoted, stop,
};
use super::search::{abstract_term, prop, prop_of, spine};
use super::{binding, linear};

/// `MARK + n` heads a request with `n` names, and `NAME + 2 * k + lemma`
/// the `k` givens of one.
const MARK: u128 = 0x7374_7261_0000_0000;
const NAME: u128 = 0x7374_7262_0000_0000;

/// The names of locals a strategy adds, `$n12`.
const NEW: &str = "$n";
/// Data numbers for the names a strategy was not given start here.
const OTHER: u128 = 1 << 20;

fn konst(name: &str) -> Tm {
    c::tree::c(name, &[])
}

fn below(n: u128) -> (Tm, Tm) {
    let p = c::tree::nat_le(nat(0), nat(n));
    (p, app(konst("Nat.zero_le'"), nat(n)))
}

fn read_below(p: &Tm, base: u128) -> Option<usize> {
    let ("Nat.le", _, args) = spine(p)? else {
        return None;
    };
    let Tm::Nat { n } = args.get(1)? else {
        return None;
    };
    let n = n.parse::<u128>().ok()?.checked_sub(base)?;
    (n < 1 << 16).then_some(n as usize)
}

/// One name written in `names!(..)`.
pub(super) struct Named {
    pub lemma: bool,
    pub given: Vec<Given>,
}

/// The premises of a request, each with its proof.
pub(super) fn premises(strategy: &Tm, names: Vec<Named>) -> Option<Vec<(Tm, Tm)>> {
    let mut out = vec![below(MARK + names.len() as u128)];
    for n in names {
        out.push(below(
            NAME + 2 * n.given.len() as u128 + u128::from(n.lemma),
        ));
        out.extend(n.given.into_iter().map(|g| (g.prop, g.proof)));
    }
    let Tm::Lam { domain, .. } = strategy else {
        return None;
    };
    let module = module(domain)?;
    let found = app(
        konst("std::option::Option.model"),
        konst(&format!("{module}Proof")),
    );
    let ty = pi((**domain).clone(), found);
    let refl = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), strategy.clone()]);
    out.push((eq(ty, strategy.clone(), strategy.clone()), refl));
    Some(out)
}

/// `..::strategy::` of the type `..::strategy::Goal`.
fn module(goal: &Tm) -> Option<&str> {
    match goal {
        Tm::Const { name, .. } => name.strip_suffix("Goal"),
        _ => None,
    }
}

pub(super) fn request(goal: &Tm, premises: &[(Tm, Tm)]) -> Tm {
    let mut out = shift(goal, premises.len() as u32);
    for (i, (p, _)) in premises.iter().enumerate().rev() {
        out = pi(shift(p, i as u32), out);
    }
    out
}

pub(super) fn requested(goal: &Tm) -> bool {
    matches!(goal, Tm::Pi { domain, .. } if read_below(domain, MARK).is_some())
}

impl super::Types<'_> {
    /// What each name in `names!(..)` gives.
    pub(super) fn named(&self, node: t::NodeId, names: &[t::Expr]) -> super::R<Vec<Named>> {
        names
            .iter()
            .map(|e| {
                let given = self.auto_givens(node, std::slice::from_ref(e))?;
                let lemma = e.role == t::Role::Proof;
                Ok(Named { lemma, given })
            })
            .collect()
    }
}

/// The names of `names!(..)` as data: their numbers from `first` on.
pub(super) fn numbers(first: usize, count: usize) -> Tm {
    let ty = konst("Nat");
    let nil = app(konst("List.Nil"), ty.clone());
    (first..first + count).rev().fold(nil, |rest, n| {
        apps(konst("List.Cons"), [ty.clone(), nat(n as u128), rest])
    })
}

// ---- running one ----

struct Name {
    /// The function it opens; none for a lemma.
    opens: Option<String>,
    rules: Vec<(Tm, Tm)>,
}

struct Run<'a, 'p> {
    k: &'a c::kernel::Kernel<'p>,
    st: &'a mut Store,
    module: String,
    /// The context of the proof, then what the names give.
    l: Vec<(String, c::LogicalTy)>,
    /// Which entries of `l` are facts.
    facts: Vec<bool>,
    places: HashMap<String, usize>,
    names: Vec<Name>,
    others: Vec<(String, Vec<u32>)>,
    /// The terms of a form that [`Host::layer`] does not take apart.
    whole: Vec<Tm>,
    /// Proofs the built-in steps found, by number.
    found: Vec<Tm>,
    fresh: usize,
    /// The last goal a built-in step did not prove.
    failed: Option<String>,
}

/// A proof of the request `goal`, or why there is none.
pub(super) fn prove(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &Tm,
) -> Result<Tm, String> {
    let trace = std::env::var_os("PROVERB_AUTO").is_some();
    let start = std::time::Instant::now();
    let base = Auto::new(k, st, l.len()).branch(l).l;
    let mut run = Run {
        k,
        st,
        module: String::new(),
        facts: vec![],
        places: HashMap::new(),
        l: base,
        names: vec![],
        others: vec![],
        whole: vec![],
        found: vec![],
        fresh: 0,
        failed: None,
    };
    let bad = || "a request that is not one".to_string();
    let mut goal = goal.clone();
    let mut binders: Vec<(String, Tm)> = vec![];
    let mut next = |run: &mut Run<'_, '_>, goal: &mut Tm| {
        let Tm::Pi { domain, body } = &*goal else {
            return None;
        };
        let (x, p) = (format!("{GIVEN}{}", binders.len()), (**domain).clone());
        *goal = instantiate(body, &var(&x));
        run.l.push((x.clone(), prop(run.st, &p)));
        binders.push((x.clone(), p.clone()));
        Some((x, p))
    };
    let (_, p) = next(&mut run, &mut goal).ok_or_else(bad)?;
    for _ in 0..read_below(&p, MARK).ok_or_else(bad)? {
        let (_, p) = next(&mut run, &mut goal).ok_or_else(bad)?;
        let n = read_below(&p, NAME).ok_or_else(bad)?;
        let mut rules = vec![];
        for _ in 0..n / 2 {
            let (x, p) = next(&mut run, &mut goal).ok_or_else(bad)?;
            rules.push((var(&x), p));
        }
        let opens = (n % 2 == 0).then(|| rules.first().and_then(|(_, p)| opened(p)));
        run.names.push(Name {
            opens: opens.flatten(),
            rules,
        });
    }
    let (_, p) = next(&mut run, &mut goal).ok_or_else(bad)?;
    let Some(("Eq", _, args)) = spine(&p) else {
        return Err(bad());
    };
    let strategy = args[1].clone();
    let Tm::Lam { domain, .. } = &strategy else {
        return Err(bad());
    };
    run.module = module(domain).ok_or_else(bad)?.to_string();
    if trace {
        for (i, n) in run.names.iter().enumerate() {
            for (_, p) in &n.rules {
                eprintln!("  name {i} ({:?}): {}", n.opens, auto::show(p));
            }
        }
    }
    let entries = run.l.clone();
    for (i, (x, a)) in entries.iter().enumerate() {
        run.places.insert(x.clone(), i);
        let p = prop_of(run.st, a);
        let mut auto = Auto::new(run.k, run.st, 0);
        let mut b = Branch::default();
        b.l = entries[..i].to_vec();
        let fact = !x.starts_with(GIVEN) && p.is_some_and(|p| auto.is_prop(&b, &p));
        run.facts.push(fact);
    }

    let mut machine = Machine::new(k);
    let result = run.run(&mut machine, &strategy, &goal);
    if trace {
        let found = match &result {
            Ok(_) => "a proof".to_string(),
            Err(Stop(why)) => format!("FAILED: {why}"),
        };
        eprintln!(
            "== strategy: {found}, {} steps, {:?}",
            machine.steps,
            start.elapsed()
        );
    }
    let mut proof = result.map_err(|Stop(why)| why)?;
    // the kernel checks the whole declaration later; here a wrong proof is
    // still this strategy's
    let (id, due) = (c::tree::id(run.st, &proof), prop(run.st, &goal));
    if !k.has_type(run.st, &run.l, &id, &due) {
        return Err("the strategy's proof is not one of the goal".into());
    }
    for (x, domain) in binders.into_iter().rev() {
        proof = lam(domain, binding::var(proof, &x).ok_or_else(bad)?);
    }
    Ok(proof)
}

/// The function that the equation `p` is about.
fn opened(p: &Tm) -> Option<String> {
    let mut p = p;
    while let Tm::Pi { body, .. } = p {
        p = body;
    }
    let ("Eq", _, args) = spine(p)? else {
        return None;
    };
    Some(spine(args.get(1)?)?.0.to_string())
}

impl Run<'_, '_> {
    fn run(&mut self, m: &mut Machine, strategy: &Tm, goal: &Tm) -> R<Tm> {
        let mut facts = data("List.Nil", vec![]);
        for i in 0..self.l.len() {
            if self.facts[i] {
                let (x, a) = self.l[i].clone();
                let says = prop_of(self.st, &a).expect("a fact");
                let fact = self.make("Fact.mk", vec![quoted(var(&x)), quoted(says)]);
                facts = data("List.Cons", vec![done(fact), done(facts)]);
            }
        }
        let next = done(Val::Nat(self.l.len() as u128));
        let empty = done(data("List.Nil", vec![]));
        let fields = vec![quoted(goal.clone()), done(facts), next, empty];
        let given = done(self.make("Goal.mk", fields));
        let f = m.run(self, code_of(strategy)?, None, vec![given])?;
        let Val::Data(d) = f else {
            return stop("the strategy returned no value");
        };
        match d.fields.first() {
            Some(proof) => self.build(m, proof, goal),
            None => match self.failed.take() {
                Some(goal) => stop(format!(
                    "the strategy found no proof; it could not prove {goal}"
                )),
                None => stop("the strategy found no proof"),
            },
        }
    }

    fn make(&self, ctor: &str, fields: Vec<Thunk>) -> Val {
        data(format!("{}{ctor}", self.module), fields)
    }

    fn data(&mut self, m: &mut Machine, t: &Thunk) -> R<Rc<Data>> {
        match m.force(self, t)? {
            Val::Data(d) => Ok(d),
            _ => stop("a value that is not data"),
        }
    }

    fn number(&mut self, m: &mut Machine, t: &Thunk) -> R<u128> {
        match m.force(self, t)? {
            Val::Nat(n) => Ok(n),
            _ => stop("a value that is not a number"),
        }
    }

    fn list(&mut self, m: &mut Machine, t: &Thunk) -> R<Vec<Thunk>> {
        let (mut out, mut at) = (vec![], self.data(m, t)?);
        while let [x, rest] = at.fields.as_slice() {
            out.push(x.clone());
            let next = self.data(m, rest)?;
            at = next;
        }
        Ok(out)
    }

    fn short<'n>(&self, d: &'n Data) -> &'n str {
        d.ctor.strip_prefix(self.module.as_str()).unwrap_or(&d.ctor)
    }

    // ---- terms as data ----

    fn local(&self, n: u128) -> Tm {
        match self.l.get(n as usize) {
            Some((x, _)) => var(x),
            None => var(&format!("{NEW}{n}")),
        }
    }

    /// The term that `t` describes.
    fn term(&mut self, m: &mut Machine, t: &Thunk) -> R<Tm> {
        if let super::run::Lazy::Quoted(t) = &*t.borrow() {
            return Ok((**t).clone());
        }
        let d = self.data(m, t)?;
        if let Some(t) = &d.origin {
            return Ok((**t).clone());
        }
        Ok(match (self.short(&d), d.fields.as_slice()) {
            ("Term.Local", [n]) => {
                let n = self.number(m, n)?;
                self.local(n)
            }
            ("Term.Number", [n]) => nat(self.number(m, n)?),
            ("Term.Bound", [n]) => c::tree::bound(self.number(m, n)? as u32),
            ("Term.Name", [n]) => {
                let n = self.number(m, n)?;
                match n.checked_sub(OTHER) {
                    Some(n) => match self.others.get(n as usize) {
                        Some((name, levels)) => c::tree::c(name, levels),
                        None => return stop("a name that is not one"),
                    },
                    None => match self.names.get(n as usize) {
                        Some(Name { opens: Some(f), .. }) => konst(f),
                        _ => return stop("a name that is not a function"),
                    },
                }
            }
            ("Term.Other", [n]) => {
                let n = self.number(m, n)?;
                match self.whole.get(n as usize) {
                    Some(t) => t.clone(),
                    None => return stop("a term that is not one"),
                }
            }
            ("Term.Call", [f, a]) => app(self.term(m, f)?, self.term(m, a)?),
            ("Term.Both", [p, q]) => apps(konst("And"), [self.term(m, p)?, self.term(m, q)?]),
            ("Term.Forall", [p, q]) => pi(self.term(m, p)?, self.term(m, q)?),
            ("Term.Same", [x, y]) => {
                let (x, y) = (self.term(m, x)?, self.term(m, y)?);
                let id = c::tree::id(self.st, &x);
                let Some((ty, _)) = self.k.type_of(self.st, &self.l, &id) else {
                    return stop("an equation of values with no type");
                };
                eq(c::tree::tree(self.st, ty), x, y)
            }
            (other, _) => return stop(format!("a `{other}` the strategy made")),
        })
    }

    // ---- the proof ----

    fn equation(&mut self, m: &mut Machine, t: &Thunk) -> R<[Tm; 4]> {
        let d = self.data(m, t)?;
        let [proof, of, left, right] = d.fields.as_slice() else {
            return stop("an equation that is not one");
        };
        Ok([
            self.term(m, proof)?,
            self.term(m, of)?,
            self.term(m, left)?,
            self.term(m, right)?,
        ])
    }

    fn fact(&mut self, m: &mut Machine, t: &Thunk) -> R<(Tm, Tm)> {
        let d = self.data(m, t)?;
        let [proof, says] = d.fields.as_slice() else {
            return stop("a fact that is not one");
        };
        Ok((self.term(m, proof)?, self.term(m, says)?))
    }

    /// The proof of `goal` that `t` describes.
    fn build(&mut self, m: &mut Machine, t: &Thunk, goal: &Tm) -> R<Tm> {
        let d = self.data(m, t)?;
        let bind = |p: Tm, n: u128| {
            binding::var(p, &format!("{NEW}{n}")).ok_or(Stop("a proof of this form".into()))
        };
        Ok(match (self.short(&d), d.fields.as_slice()) {
            ("Proof.Found", [n]) => {
                let n = self.number(m, n)?;
                match self.found.get(n as usize) {
                    Some(p) => p.clone(),
                    None => return stop("a proof no step found"),
                }
            }
            ("Proof.Exact", [p]) => self.term(m, p)?,
            ("Proof.Swap", [e, rest]) => {
                let [h, ty, left, right] = self.equation(m, e)?;
                let body =
                    abstract_term(goal, &left, 1).ok_or(Stop("a goal of this form".into()))?;
                let rest = self.build(m, rest, &replaced(goal, &left, &right))?;
                let back = auto::symm(&ty, &left, &right, &h);
                auto::carry(&ty, &right, &left, &back, body, rest)
            }
            ("Proof.Have", [n, f, rest]) => {
                let n = self.number(m, n)?;
                let (h, says) = self.fact(m, f)?;
                let rest = self.build(m, rest, goal)?;
                Tm::LetE {
                    ty: Box::new(says),
                    value: Box::new(h),
                    body: Box::new(bind(rest, n)?),
                }
            }
            ("Proof.Split", [n, d, yes, no]) => {
                let (n, d) = (self.number(m, n)?, self.term(m, d)?);
                let bool_ = c::tree::bool_ty;
                let mut arm = |t: &Thunk, value: &str| {
                    let is = eq(bool_(), d.clone(), konst(value));
                    let p = self.build(m, t, goal)?;
                    R::Ok(lam(is, bind(p, n)?))
                };
                let (yes, no) = (arm(yes, "Bool.true")?, arm(no, "Bool.false")?);
                let at = eq(bool_(), shift(&d, 1), Tm::Bound { i: 0 });
                let motive = lam(bool_(), pi(at, shift(goal, 2)));
                let refl = apps(c::tree::c("Eq.refl", &[1]), [bool_(), d.clone()]);
                apps(c::tree::c("Bool.rec", &[0]), [motive, no, yes, d, refl])
            }
            ("Proof.Both", [p, q]) => {
                let Some(("And", _, args)) = spine(goal) else {
                    return stop("both halves of a goal that is no `&&`");
                };
                let (a, b) = (args[0].clone(), args[1].clone());
                let (p, q) = (self.build(m, p, &a)?, self.build(m, q, &b)?);
                apps(konst("And.intro"), [a, b, p, q])
            }
            ("Proof.Given", [n, rest]) => {
                let n = self.number(m, n)?;
                let Tm::Pi { domain, body } = goal else {
                    return stop("something given by a goal that is no `forall`");
                };
                let at = instantiate(body, &self.local(n));
                lam((**domain).clone(), bind(self.build(m, rest, &at)?, n)?)
            }
            (other, _) => return stop(format!("a proof made of `{other}`")),
        })
    }

    // ---- the built-in steps ----

    /// The branch that knows the facts of the goal `g`, and what `g` wants.
    fn read_goal(&mut self, m: &mut Machine, g: &Thunk) -> R<(Branch, Tm)> {
        let d = self.data(m, g)?;
        let [want, facts, _, _] = d.fields.as_slice() else {
            return stop("a goal that is not one");
        };
        let want = self.term(m, want)?;
        let mut kept = vec![];
        for f in self.list(m, facts)?.into_iter().rev() {
            kept.push(self.fact(m, &f)?);
        }
        let mut l = vec![];
        for (entry, fact) in self.l.iter().zip(&self.facts) {
            let kept = || kept.iter().any(|(h, _)| *h == var(&entry.0));
            if !fact || kept() {
                l.push(entry.clone());
            }
        }
        for (h, says) in &kept {
            if let Tm::Var { x } = h
                && x.starts_with(NEW)
            {
                l.push((x.clone(), prop(self.st, says)));
            }
        }
        self.fresh += 1000;
        let b = Auto::new(self.k, self.st, self.fresh).branch(&l);
        Ok((b, want))
    }

    fn proved(&mut self, want: &Tm, step: &str, p: Option<Tm>) -> Val {
        match p {
            Some(p) => {
                self.found.push(p);
                let n = done(Val::Nat(self.found.len() as u128 - 1));
                self.some(self.make("Proof.Found", vec![n]))
            }
            None => {
                self.failed = Some(format!("{} by `{step}`", auto::show(want)));
                self.none()
            }
        }
    }

    fn some(&self, v: Val) -> Val {
        data("std::option::Option.model.Some", vec![done(v)])
    }

    fn none(&self) -> Val {
        data("std::option::Option.model.None", vec![])
    }

    fn equal(&self, proof: Tm, ty: Tm, left: Tm, right: Tm) -> Val {
        let parts = [proof, ty, left, right].map(quoted).to_vec();
        self.make("Equation.mk", parts)
    }

    /// The equation of the name `n` whose left side is `t`.
    fn rule(&mut self, b: &Branch, n: usize, t: &Tm) -> Option<Val> {
        let name = self.names.get(n)?;
        if let Some(f) = &name.opens
            && spine(t).is_none_or(|(g, _, _)| f != g)
        {
            return None;
        }
        unshift(t, u32::MAX)?;
        for (given, p) in name.rules.clone() {
            let mut auto = Auto::new(self.k, self.st, self.fresh);
            self.fresh += 100;
            let (mut p, mut binders) = (p, vec![]);
            while let Tm::Pi { domain, body } = p {
                let x = auto.name("r");
                let premise = auto.is_prop(b, &domain);
                p = instantiate(&body, &var(&x));
                binders.push((x, *domain, premise));
            }
            let Some(("Eq", _, args)) = spine(&p) else {
                continue;
            };
            let &[ty, left, right] = args.as_slice() else {
                continue;
            };
            let mut set = BTreeMap::new();
            if !auto::matches(left, t, &binders, false, &mut set) {
                continue;
            }
            let mut values: Vec<(String, Tm)> = vec![];
            for (x, domain, premise) in &binders {
                let v = if *premise {
                    auto.quick(b, &domain.subst(&values))
                } else {
                    set.get(x).cloned()
                };
                let Some(v) = v else {
                    break;
                };
                values.push((x.clone(), v));
            }
            if values.len() < binders.len() {
                continue;
            }
            let right = auto::reduce(&right.subst(&values));
            let ty = ty.subst(&values);
            let proof = apps(given, values.into_iter().map(|(_, v)| v));
            return Some(self.equal(proof, ty, t.clone(), right));
        }
        None
    }
}

/// `t` with `left` replaced by `right` and each `if` at a constant taken.
fn replaced(t: &Tm, left: &Tm, right: &Tm) -> Tm {
    match abstract_term(t, left, 0) {
        Some(body) => auto::reduce(&instantiate(&body, right)),
        None => t.clone(),
    }
}

/// The built-in steps, with how many arguments each takes.
const STEPS: &[(&str, usize)] = &[
    ("same", 2),
    ("replace", 3),
    ("says", 1),
    ("assumed", 3),
    ("equation", 3),
    ("decided", 2),
    ("fact_with", 2),
    ("equation_of", 1),
    ("at", 2),
    ("by_known", 1),
    ("by_linear", 1),
    ("by_auto", 2),
];

impl Host for Run<'_, '_> {
    fn arity(&self, name: &str) -> Option<usize> {
        let name = name.strip_prefix(self.module.as_str())?;
        STEPS.iter().find(|(n, _)| *n == name).map(|(_, a)| *a)
    }

    fn value(&mut self, name: &str) -> Option<proverb_core::proof_kernel::Term> {
        self.k.value_of(self.st, name)
    }

    fn call(&mut self, m: &mut Machine, name: &str, args: &[Thunk]) -> R<Val> {
        let name = name.strip_prefix(self.module.as_str()).unwrap_or(name);
        if std::env::var_os("PROVERB_AUTO").is_some_and(|v| v == "2") {
            eprintln!("  step {name}");
            if name == "equation" {
                let (n, t) = (self.number(m, &args[1])?, self.term(m, &args[2])?);
                eprintln!("    {n} at {}", auto::show(&t));
            }
        }
        Ok(match (name, args) {
            ("same", [x, y]) => boolean(auto::alike(&self.term(m, x)?, &self.term(m, y)?)),
            ("replace", [t, x, y]) => {
                let t = self.term(m, t)?;
                let t = replaced(&t, &self.term(m, x)?, &self.term(m, y)?);
                Val::Data(Rc::new(self.layer(&Rc::new(t))))
            }
            ("says", [e]) => {
                let [_, ty, left, right] = self.equation(m, e)?;
                Val::Data(Rc::new(self.layer(&Rc::new(eq(ty, left, right)))))
            }
            ("assumed", [n, d, value]) => {
                let (n, d) = (self.number(m, n)?, self.term(m, d)?);
                let value = konst(&self.data(m, value)?.ctor);
                self.equal(self.local(n), c::tree::bool_ty(), d, value)
            }
            ("equation", [g, n, t]) => {
                let (n, t) = (self.number(m, n)? as usize, self.term(m, t)?);
                // most terms are no call of `n`: look before reading `g`
                let opens = self.names.get(n).and_then(|n| n.opens.clone());
                if opens.is_some_and(|f| spine(&t).is_none_or(|(g, _, _)| f != g)) {
                    return Ok(self.none());
                }
                let (b, _) = self.read_goal(m, g)?;
                match self.rule(&b, n, &t) {
                    Some(e) => self.some(e),
                    None => self.none(),
                }
            }
            ("decided", [g, d]) => {
                let (b, d) = (self.read_goal(m, g)?.0, self.term(m, d)?);
                match Auto::new(self.k, self.st, self.fresh).condition(&b, &d) {
                    Some((v, h)) => {
                        let v = konst(if v { "Bool.true" } else { "Bool.false" });
                        self.some(self.equal(h, c::tree::bool_ty(), d, v))
                    }
                    None => self.none(),
                }
            }
            ("fact_with", [f, e]) => {
                let (h, says) = self.fact(m, f)?;
                let [p, ty, left, right] = self.equation(m, e)?;
                let Some(body) = abstract_term(&says, &left, 1) else {
                    return stop("a fact of this form");
                };
                let h = auto::carry(&ty, &left, &right, &p, body, h);
                let says = replaced(&says, &left, &right);
                self.make("Fact.mk", vec![quoted(h), quoted(says)])
            }
            ("equation_of", [f]) => {
                let (h, says) = self.fact(m, f)?;
                match spine(&says) {
                    Some(("Eq", _, args)) if args.len() == 3 => {
                        let args = args.into_iter().cloned().collect::<Vec<_>>();
                        let [ty, left, right] = args.try_into().expect("three");
                        self.some(self.equal(h, ty, left, right))
                    }
                    _ => self.none(),
                }
            }
            ("at", [t, x]) => {
                let t = instantiate(&self.term(m, t)?, &self.term(m, x)?);
                Val::Data(Rc::new(self.layer(&Rc::new(t))))
            }
            ("by_known", [g]) => {
                let (b, want) = self.read_goal(m, g)?;
                let p = Auto::new(self.k, self.st, self.fresh).quick(&b, &want);
                self.proved(&want, "known", p)
            }
            ("by_linear", [g]) => {
                let (b, want) = self.read_goal(m, g)?;
                let p = if auto::arithmetic(&want) {
                    linear::prove(self.k, self.st, &b.l, &want).ok()
                } else {
                    let no = linear::prove(self.k, self.st, &b.l, &konst("False"));
                    no.ok().map(|h| auto::ex_falso(&want, h))
                };
                self.proved(&want, "linear", p)
            }
            ("by_auto", [g, names]) => {
                let (mut b, want) = self.read_goal(m, g)?;
                let mut given = vec![];
                for n in self.list(m, names)? {
                    let n = self.number(m, &n)? as usize;
                    given.extend(self.names.get(n).into_iter().flat_map(|n| n.rules.clone()));
                }
                let mut auto = Auto::new(self.k, self.st, self.fresh);
                for (h, p) in given {
                    auto.learn(&mut b, h, p);
                }
                let p = auto.prove(b, &want, auto::DEPTH);
                self.proved(&want, "auto", p)
            }
            _ => return stop(format!("`{name}` with these arguments")),
        })
    }

    fn layer(&mut self, t: &Rc<Tm>) -> Data {
        let q = |t: &Tm| quoted(t.clone());
        let n = |n: u128| done(Val::Nat(n));
        let whole = n(self.whole.len() as u128);
        let (ctor, fields) = match &**t {
            Tm::Var { x } => match self.places.get(x) {
                Some(i) => ("Local", vec![n(*i as u128)]),
                None => match x.strip_prefix(NEW).and_then(|i| i.parse().ok()) {
                    Some(i) => ("Local", vec![n(i)]),
                    None => ("Other", vec![whole]),
                },
            },
            Tm::Bound { i } => ("Bound", vec![n(u128::from(*i))]),
            Tm::Nat { n: v } => match v.parse() {
                Ok(v) => ("Number", vec![n(v)]),
                Err(_) => ("Other", vec![whole]),
            },
            Tm::Const { name, levels } => {
                let given = |g: &Name| g.opens.as_ref() == Some(name);
                let at = match self.names.iter().position(given) {
                    Some(i) => i as u128,
                    None => {
                        let key = (name.clone(), levels.clone());
                        let i = self.others.iter().position(|o| *o == key);
                        let i = i.unwrap_or_else(|| {
                            self.others.push(key);
                            self.others.len() - 1
                        });
                        OTHER + i as u128
                    }
                };
                ("Name", vec![n(at)])
            }
            Tm::Pi { domain, body } => ("Forall", vec![q(domain), q(body)]),
            Tm::App { f, a } => {
                let arm = |arm: &Tm| match arm {
                    Tm::Lam { body, .. } => unshift(body, 1).map(quoted),
                    _ => None,
                };
                let args = spine(t);
                if let Some(d) = auto::if_condition(t)
                    && let Some((_, _, args)) = &args
                    && let (Some(yes), Some(no)) = (arm(args[2]), arm(args[1]))
                {
                    ("If", vec![q(d), yes, no])
                } else if let Some(("Eq", _, args)) = &args
                    && let &[_, x, y] = args.as_slice()
                {
                    ("Same", vec![q(x), q(y)])
                } else if let Some(("And", _, args)) = &args
                    && let &[a, b] = args.as_slice()
                {
                    ("Both", vec![q(a), q(b)])
                } else {
                    ("Call", vec![q(f), q(a)])
                }
            }
            _ => ("Other", vec![whole]),
        };
        if ctor == "Other" {
            self.whole.push((**t).clone());
        }
        Data {
            ctor: format!("{}Term.{ctor}", self.module),
            fields,
            origin: Some(t.clone()),
        }
    }
}
