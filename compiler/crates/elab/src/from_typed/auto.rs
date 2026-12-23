//! Spike: the proof strategy behind `auto!(f, lemma, ..)`.
//!
//! The strategy is asked for at one proof and told what it may use: the
//! logic functions it may open and the lemmas it may apply. Both reach the
//! search the same way, as propositions with their proofs. A lemma is its
//! own statement; a function is one equation per arm of the `match` its
//! body starts with. So the hole for `auto!(f)` at `P` is a hole at
//! `MARK -> equations of f -> P`, applied to their proofs, and nothing
//! about `_` or the context of a hole changes.
//!
//! The search is the usual loop of a program verifier:
//!
//! 1. introduce binders and split conjunctions;
//! 2. saturate: instantiate quantified facts where a term matches, open
//!    definitions, decide `if`s, apply implications whose premises hold,
//!    and use equations: `linear` compares numbers, and other values are
//!    rewritten from left to right;
//! 3. close the goal by a fact, by a contradiction or by `linear`;
//! 4. otherwise guess an instance, prove a premise in its own right, or
//!    split on an `||` or an undecided condition, and start again.
//!
//! `PROVERB_AUTO=1` prints what each request knew and found.
//!
//! Every step is bounded, and the kernel checks the term it returns.

use proverb_core::chapter13 as c;
use proverb_core::chapter13::tree::{app, apps, eq, lam, nat, pi, var};
use proverb_store::terms::Store;
use proverb_typed as t;
use std::collections::BTreeMap;

use c::TmTree as Tm;

use super::holes::{instantiate, shift, unshift};
use super::search::{beta_head, occurs, prop, prop_of, spine};
use super::{binding, linear, opening};

/// A proposition the strategy may use, with its proof.
pub(super) struct Given {
    pub prop: Tm,
    pub proof: Tm,
}

/// `MARK + n` heads the premises of a request with `n` givens. `0 <= n` is
/// no fact anyone writes at this size, and its proof is one constant.
const MARK: u128 = 0x6175_746f_0000_0000;

/// What a strategy may use of a name it was given, held apart from the
/// facts: `$s0`, `$s1`, ..
pub(super) const GIVEN: &str = "$s";

fn konst(name: &str) -> Tm {
    c::tree::c(name, &[])
}

/// The proposition of the hole that asks for `goal` from `given`.
pub(super) fn request(goal: &Tm, given: &[Given]) -> Tm {
    let n = given.len();
    let mut out = shift(goal, n as u32 + 1);
    for (i, g) in given.iter().enumerate().rev() {
        out = pi(shift(&g.prop, i as u32 + 1), out);
    }
    pi(c::tree::nat_le(nat(0), nat(MARK + n as u128)), out)
}

/// The proof of `goal`, from the hole's.
pub(super) fn supply(hole: Tm, given: Vec<Given>) -> Tm {
    let mark = app(konst("Nat.zero_le'"), nat(MARK + given.len() as u128));
    let hole = app(hole, mark);
    apps(hole, given.into_iter().map(|g| g.proof))
}

/// How many givens the request `goal` has, if it is one.
pub(super) fn requested(goal: &Tm) -> Option<usize> {
    let Tm::Pi { domain, .. } = goal else {
        return None;
    };
    let ("Nat.le", _, args) = spine(domain)? else {
        return None;
    };
    let Tm::Nat { n } = args.get(1)? else {
        return None;
    };
    let n = n.parse::<u128>().ok()?.checked_sub(MARK)?;
    (n < 1 << 16).then_some(n as usize)
}

// ---- what a function or a lemma gives ----

impl super::Types<'_> {
    /// What naming `callee` in `auto!` gives: a lemma its statement, a
    /// definition its equations.
    pub(super) fn auto_given(&self, path: &str, lemma: bool) -> Option<Vec<Given>> {
        let def = self.definition(path)?;
        if lemma {
            return Some(vec![Given {
                prop: def.ty.clone(),
                proof: konst(path),
            }]);
        }
        if def.fuel.is_some() || def.elided || !def.opaque {
            return None;
        }
        let mut binders = vec![];
        let mut ty = def.ty.clone();
        for i in 0..def.arity {
            let Tm::Pi { domain, body } = ty else {
                return None;
            };
            let x = format!("$e{i}");
            ty = instantiate(&body, &var(&x));
            binders.push((x, *domain));
        }
        let args = binders.iter().map(|(x, _)| var(x)).collect();
        let mut out = vec![];
        self.auto_equations(path, def, binders, args, &mut out)?;
        Some(out)
    }

    /// The equations of `def` at `args`, over `binders`: one, or one per
    /// constructor where its body starts by matching on a binder.
    fn auto_equations(
        &self,
        path: &str,
        def: &super::LogicDef,
        binders: Vec<(String, Tm)>,
        args: Vec<Tm>,
        out: &mut Vec<Given>,
    ) -> Option<()> {
        let head = konst(path);
        let body = opening::one_layer(self.env, &head, &def.value, args.clone());
        if let Some((adt, at)) = self.matched(&body, &binders) {
            let (x, ty) = &binders[at];
            let params: Vec<Tm> = spine(ty)?.2.into_iter().cloned().collect();
            let inst: Vec<_> = adt.params.iter().cloned().zip(params.clone()).collect();
            for (ctor, fields) in &adt.ctors {
                let mut inner = binders[..at].to_vec();
                let mut value = apps(konst(&format!("{}.{ctor}", adt.name)), params.clone());
                for (i, (_, ty)) in fields.iter().enumerate() {
                    let f = format!("{x}.{i}");
                    value = app(value, var(&f));
                    inner.push((f, ty.subst(&inst)));
                }
                let set = [(x.clone(), value)];
                let rest = &binders[at + 1..];
                inner.extend(rest.iter().map(|(y, t)| (y.clone(), t.subst(&set))));
                let args = args.iter().map(|a| a.subst(&set)).collect();
                self.auto_equations(path, def, inner, args, out)?;
            }
            return Some(());
        }
        let call = apps(head.clone(), args.clone());
        let result = self.call_result(path, &call)?;
        let equation = konst(&proverb_core::proof_kernel::unfold::equation_name(path));
        let proof = if def.recursive {
            opening::recursive_equation(def, equation, &head, args, result.clone(), &body)?
        } else {
            apps(equation, args)
        };
        let (mut prop, mut proof) = (eq(result, call, body), proof);
        for (x, ty) in binders.iter().rev() {
            prop = pi(ty.clone(), binding::var(prop, x)?);
            proof = lam(ty.clone(), binding::var(proof, x)?);
        }
        if std::env::var_os("PROVERB_AUTO").is_some_and(|v| v == "2") {
            eprintln!("given {}\n of {}", show(&prop), show(&def.value));
        }
        out.push(Given { prop, proof });
        Some(())
    }

    /// The binder that `body` starts by matching on, and its type.
    fn matched(&self, body: &Tm, binders: &[(String, Tm)]) -> Option<(&super::LogicalAdt, usize)> {
        let (head, _, args) = spine(body)?;
        let adt = opening::adt(self.env, head.strip_suffix(".rec")?)?;
        let Tm::Var { x } = args.get(adt.params.len() + 1 + adt.ctors.len())? else {
            return None;
        };
        let at = binders.iter().position(|(y, _)| x == y)?;
        Some((adt, at))
    }

    /// The givens for the names written in `auto!(..)`.
    pub(super) fn auto_givens(&self, node: t::NodeId, names: &[t::Expr]) -> super::R<Vec<Given>> {
        let mut out = vec![];
        for e in names {
            let t::ExprKind::FnItem(f) = &e.kind else {
                return super::unsupported(e.node, "this name in `auto!`");
            };
            let lemma = e.role == t::Role::Proof;
            match self.auto_given(self.d.path_of(f.item), lemma) {
                Some(given) => out.extend(given),
                None => return super::unsupported(node, "`auto!` of a function of this form"),
            }
        }
        Ok(out)
    }
}

// ---- the search ----

/// Rounds of saturation between two case splits.
const ROUNDS: usize = 12;
/// Instances in a row whose premises are still open.
const AGE: usize = 2;
/// Nested case splits.
pub(super) const DEPTH: u32 = 6;
/// Facts one branch may hold, and steps one request may take.
const FACTS: usize = 400;
const STEPS: usize = 4000;

/// A quantified fact, its binders opened: `proof xs : premises -> concl`
/// for each choice of the variables `xs`.
#[derive(Clone)]
struct Rule {
    proof: Tm,
    /// Every binder in order, and whether it is a premise.
    binders: Vec<(String, Tm, bool)>,
    concl: Tm,
    /// The patterns whose match gives every variable a value, together.
    triggers: Vec<Vec<Tm>>,
}

/// An instance with premises not proved yet, each a variable of `proof`
/// and `concl` until it is.
#[derive(Clone)]
struct Pending {
    proof: Tm,
    premises: Vec<(String, Tm)>,
    concl: Tm,
    /// How many instances with open premises led to this one.
    age: usize,
}

impl Pending {
    /// The instance with its premises proved by `prove`, each stated with
    /// the proofs of those before it.
    fn with(&self, mut prove: impl FnMut(&Tm) -> Option<Tm>) -> Option<(Tm, Tm)> {
        let mut set: Vec<(String, Tm)> = vec![];
        for (x, p) in &self.premises {
            let h = prove(&p.subst(&set))?;
            set.push((x.clone(), h));
        }
        Some((self.proof.subst(&set), self.concl.subst(&set)))
    }
}

/// What one branch of the proof knows.
#[derive(Clone, Default)]
pub(super) struct Branch {
    pub l: Vec<(String, c::LogicalTy)>,
    rules: Vec<Rule>,
    pending: Vec<Pending>,
    /// Ground facts by proposition, newest last.
    facts: Vec<(Tm, Tm)>,
    /// Instances made, by rule and values.
    made: std::collections::HashSet<String>,
    /// The facts derived in this branch since its last split, for the
    /// `let`s around its proof.
    defs: Vec<(String, Tm, Tm)>,
    /// One spelling of each list element the branch mentions.
    elements: Vec<Tm>,
    /// The conditions the program named, by what they decide.
    conditions: BTreeMap<String, Tm>,
    /// Pairs of terms found not equal from this many comparisons.
    unequal: BTreeMap<String, usize>,
    /// Comparisons among the facts.
    comparisons: usize,
    /// Whether this is the proof of a premise.
    nested: bool,
    /// Whether the round of guessed instances was made.
    guessed: bool,
    /// Premises tried at this many facts.
    tried: BTreeMap<String, usize>,
}

impl Branch {
    fn known(&self, p: &Tm) -> Option<&Tm> {
        self.facts
            .iter()
            .rev()
            .find(|(_, q)| alike(q, p))
            .map(|(h, _)| h)
    }

    /// `t` with each list element spelled as the branch first did: two
    /// mentions of `xs[i]` hold different proofs that `i` is in range, and
    /// `linear` would read them as two numbers. The spellings convert, by
    /// proof irrelevance.
    fn spelled(&mut self, t: &Tm) -> Tm {
        let go = |b: &mut Self, t: &Tm| Box::new(b.spelled(t));
        match t {
            Tm::Var { x } => match self.conditions.get(x).cloned() {
                Some(d) => self.spelled(&d),
                None => t.clone(),
            },
            Tm::App { f, a } => {
                if proof_argument(t).is_some() {
                    let Tm::App { f, .. } = t else { unreachable!() };
                    let t = app(self.spelled(f), (**a).clone());
                    if unshift(&t, u32::MAX).is_none() {
                        return t;
                    }
                    if let Some(first) = self.elements.iter().find(|u| alike(u, &t)) {
                        return first.clone();
                    }
                    self.elements.push(t.clone());
                    return t;
                }
                let (f, a) = (go(self, f), go(self, a));
                // the value of a number written with its range
                if let Some(("PSigma.fst", _, args)) = spine(&f)
                    && args.len() == 2
                    && let Some(("PSigma.mk", _, parts)) = spine(&a)
                    && let &[_, _, value, _] = parts.as_slice()
                {
                    return value.clone();
                }
                Tm::App { f, a }
            }
            Tm::IsBool { t, value } => Tm::IsBool {
                t: go(self, t),
                value: *value,
            },
            Tm::Lam { domain, body } => Tm::Lam {
                domain: go(self, domain),
                body: go(self, body),
            },
            Tm::Pi { domain, body } => Tm::Pi {
                domain: go(self, domain),
                body: go(self, body),
            },
            _ => t.clone(),
        }
    }
}

pub(super) struct Auto<'a, 'p> {
    k: &'a c::kernel::Kernel<'p>,
    st: &'a mut Store,
    fresh: usize,
    steps: usize,
    trace: bool,
}

/// A proof of the request `goal`.
pub(super) fn prove(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &Tm,
) -> Option<Tm> {
    let n = requested(goal)?;
    let mut auto = Auto::new(k, st, l.len());
    let mut b = auto.branch(l);
    let start = std::time::Instant::now();
    let mut binders = vec![];
    let mut goal = goal.clone();
    for _ in 0..=n {
        let Tm::Pi { domain, body } = goal else {
            return None;
        };
        let x = auto.name("g");
        let p = b.spelled(&domain);
        b.l.push((x.clone(), prop(auto.st, &p)));
        if requested(&pi((*domain).clone(), konst("False"))).is_none() {
            auto.learn(&mut b, var(&x), p);
        }
        goal = instantiate(&body, &var(&x));
        binders.push((x, *domain));
    }
    if auto.trace {
        eprintln!("== auto: {}", show(&goal));
        for (_, p) in &b.facts {
            eprintln!("   have {}", show(p));
        }
    }
    let mut proof = auto.prove(b, &goal, DEPTH);
    for (x, domain) in binders.into_iter().rev() {
        proof = proof.and_then(|p| Some(lam(domain, binding::var(p, &x)?)));
    }
    if auto.trace {
        let found = if proof.is_some() { "proved" } else { "FAILED" };
        eprintln!("== {found}, {} steps, {:?}", auto.steps, start.elapsed());
    }
    proof
}

impl<'a, 'p> Auto<'a, 'p> {
    pub(super) fn new(k: &'a c::kernel::Kernel<'p>, st: &'a mut Store, fresh: usize) -> Self {
        Self {
            k,
            st,
            fresh,
            steps: 0,
            trace: std::env::var_os("PROVERB_AUTO").is_some(),
        }
    }

    /// The branch that knows the facts of the context `l`.
    pub(super) fn branch(&mut self, l: &[(String, c::LogicalTy)]) -> Branch {
        let mut b = Branch {
            l: l.to_vec(),
            ..Branch::default()
        };
        for (x, a) in l {
            if let c::LogicalTy::Defined { value, .. } = a {
                let value = c::tree::tree(self.st, *value);
                if let Some((name, _, args)) = spine(&value)
                    && let &[x1, y1] = args.as_slice()
                    && compared(name, x1, y1).is_some()
                {
                    b.conditions.insert(x.clone(), value);
                }
            }
        }
        for (i, (x, a)) in l.iter().enumerate() {
            if x.starts_with(GIVEN) {
                continue;
            }
            if let Some(p) = prop_of(self.st, a)
                && self.is_prop(&b, &p)
            {
                let p = b.spelled(&p);
                b.l[i].1 = prop(self.st, &p);
                self.learn(&mut b, var(x), p);
            }
        }
        b
    }
}

impl Auto<'_, '_> {
    pub(super) fn name(&mut self, stem: &str) -> String {
        self.fresh += 1;
        format!("$a{stem}{}", self.fresh)
    }

    pub(super) fn is_prop(&mut self, b: &Branch, p: &Tm) -> bool {
        match p {
            Tm::IsBool { .. } => return true,
            Tm::Sort { .. } => return false,
            _ => {}
        }
        match spine(p) {
            Some(("And" | "Or" | "Eq" | "False" | "True" | "Nat.le", _, _)) => true,
            Some(("Nat" | "Bool" | "Int", _, _)) => false,
            _ => {
                let sort = prop(self.st, &Tm::Sort { u: 0 });
                super::search::has_type(self.k, self.st, &b.l, p, &sort)
            }
        }
    }

    // ---- facts ----

    /// Add the fact `proof : p` and what it says at once.
    pub(super) fn learn(&mut self, b: &mut Branch, proof: Tm, p: Tm) {
        // an induction hypothesis is stated by its motive
        let p = b.spelled(&beta_head(p));
        if b.facts.len() > FACTS || self.steps > STEPS || b.known(&p).is_some() {
            return;
        }
        self.steps += 1;
        b.comparisons += usize::from(arithmetic(&p));
        match &p {
            Tm::LetE { value, body, .. } => return self.learn(b, proof, instantiate(body, value)),
            Tm::IsBool { t, value } => {
                let v = konst(if *value { "Bool.true" } else { "Bool.false" });
                let p = eq(c::tree::bool_ty(), (**t).clone(), v);
                return self.learn(b, proof, p);
            }
            Tm::Pi { domain, body } => {
                b.facts.push((proof.clone(), p.clone()));
                // a negated comparison is a fact for `linear`
                if **body == konst("False") && arithmetic(domain) {
                    return;
                }
                if !self.is_prop(b, domain) {
                    return self.quantified(b, proof, &p);
                }
                let x = self.name("p");
                b.pending.push(Pending {
                    proof: app(proof, var(&x)),
                    concl: instantiate(body, &var(&x)),
                    premises: vec![(x, (**domain).clone())],
                    age: 0,
                });
                return;
            }
            _ => {}
        }
        if let Some(("And", _, args)) = spine(&p)
            && let &[x, y] = args.as_slice()
        {
            for (side, q) in [("And.left", x), ("And.right", y)] {
                let half = apps(konst(side), [x.clone(), y.clone(), proof.clone()]);
                self.learn(b, half, q.clone());
            }
            b.facts.push((proof, p));
            return;
        }
        // a decided comparison is the comparison
        if let Some((d, value)) = decided(&p)
            && let Some((name, _, args)) = spine(d)
            && let &[x, y] = args.as_slice()
            && let Some(q) = compared(name, x, y)
        {
            let lemma = if value { "sound" } else { "refute" };
            let h = apps(
                konst(&format!("{name}.{lemma}")),
                [x.clone(), y.clone(), proof.clone()],
            );
            b.facts.push((proof, p.clone()));
            let q = if value { q } else { c::tree::not_prop(q) };
            return self.learn(b, h, q);
        }
        b.facts.push((proof, p));
    }

    /// Bind `proof : p` to a name first, for a proof used many times.
    fn bind(&mut self, b: &mut Branch, proof: Tm, p: Tm) {
        let p = b.spelled(&p);
        if b.known(&p).is_some() {
            return;
        }
        if self.trace {
            eprintln!("   fact {}", show(&p));
        }
        let x = self.name("f");
        b.l.push((x.clone(), prop(self.st, &p)));
        b.defs.push((x.clone(), p.clone(), proof));
        self.learn(b, var(&x), p);
    }

    /// Open the binders of a quantified fact and choose its triggers.
    fn quantified(&mut self, b: &mut Branch, proof: Tm, p: &Tm) {
        let n = b.l.len();
        let mut binders = vec![];
        let mut rest = p.clone();
        while let Tm::Pi { domain, body } = &rest {
            let premise = self.is_prop(b, domain);
            let x = self.name("x");
            b.l.push((x.clone(), prop(self.st, domain)));
            binders.push((x.clone(), (**domain).clone(), premise));
            rest = instantiate(body, &var(&x));
        }
        b.l.truncate(n);
        let vars: Vec<&str> = binders
            .iter()
            .filter(|(_, _, premise)| !premise)
            .map(|(x, _, _)| x.as_str())
            .collect();
        let covers = |t: &Tm| vars.iter().all(|x| t.any_var(&|y| y == *x));
        let mut triggers = vec![];
        // an equation rewrites its left side
        if let Some(("Eq", _, args)) = spine(&rest)
            && let Some(lhs) = args.get(1)
            && spine(lhs).is_some_and(|(h, _, _)| matchable(h))
            && covers(lhs)
        {
            triggers.push(vec![(*lhs).clone()]);
        } else {
            let mut all = vec![];
            calls(&rest, &mut all);
            for (_, ty, _) in binders.iter().filter(|(_, _, premise)| *premise) {
                calls(ty, &mut all);
            }
            let whole: Vec<&Tm> = all.iter().filter(|t| covers(t)).collect();
            for t in &whole {
                let one = vec![(*t).clone()];
                if !whole.iter().any(|u| u != t && occurs(u, t)) && !triggers.contains(&one) {
                    triggers.push(one);
                }
            }
            // no call has every variable: a few that have them together
            if triggers.is_empty() {
                triggers.extend(together(&vars, &all));
            }
        }
        if self.trace && triggers.is_empty() {
            eprintln!("   no trigger for {}", show(p));
        }
        b.rules.push(Rule {
            proof,
            binders,
            concl: rest,
            triggers,
        });
    }

    // ---- saturation ----

    /// The ground calls in what the branch knows and in its goal, and for
    /// those only an instance with open premises has, its age.
    fn ground(&self, b: &Branch, goal: &Tm) -> Vec<(Tm, usize)> {
        let mut out: Vec<(Tm, usize)> = vec![];
        let mut add = |t: &Tm, age: usize| {
            let mut all = vec![];
            calls(t, &mut all);
            for t in all {
                if !out.iter().any(|(u, _)| *u == t) {
                    out.push((t, age));
                }
            }
        };
        add(goal, 0);
        for (_, p) in &b.facts {
            add(p, 0);
        }
        let mut pending: Vec<&Pending> = b.pending.iter().collect();
        pending.sort_by_key(|p| p.age);
        for p in pending {
            for (_, q) in &p.premises {
                add(q, p.age);
            }
            add(&p.concl, p.age);
        }
        out
    }

    /// One round of instances: did it find a new one? A `loose` round
    /// takes the values for a fact's variables from a call that differs in
    /// an argument the fact fixes: `below(q + 1, a, b)` from
    /// `below(q, x, y)`. Any instance is true; this one is a guess.
    fn instantiate(&mut self, b: &mut Branch, goal: &Tm, loose: bool) -> bool {
        let ground = self.ground(b, goal);
        let mut found = vec![];
        for (i, rule) in b.rules.iter().enumerate() {
            for trigger in &rule.triggers {
                let mut sets = vec![(BTreeMap::new(), 0)];
                for pattern in trigger {
                    let mut next = vec![];
                    for ((set, age), (t, old)) in
                        sets.iter().flat_map(|s| ground.iter().map(move |t| (s, t)))
                    {
                        let mut set = set.clone();
                        if matches(pattern, t, &rule.binders, loose, &mut set)
                            && !next.iter().any(|(s, _)| *s == set)
                        {
                            next.push((set, *age.max(old)));
                        }
                    }
                    sets = next;
                }
                for (set, age) in sets {
                    if age < AGE && b.made.insert(format!("{i} {set:?}")) {
                        found.push((i, set, age + 1));
                    }
                }
            }
        }
        let any = !found.is_empty();
        for (i, set, age) in found {
            let rule = b.rules[i].clone();
            let mut set: Vec<(String, Tm)> = set.into_iter().collect();
            let mut premises = vec![];
            let mut proof = rule.proof.clone();
            for (x, ty, premise) in &rule.binders {
                if *premise {
                    let y = self.name("p");
                    premises.push((y.clone(), ty.subst(&set)));
                    set.push((x.clone(), var(&y)));
                }
                proof = app(proof, var(x).subst(&set));
            }
            let concl = rule.concl.subst(&set);
            if premises.is_empty() {
                self.fact_at_ifs(b, proof, concl);
            } else {
                b.pending.push(Pending {
                    proof,
                    premises,
                    concl,
                    age,
                });
            }
        }
        any
    }

    /// Bind an equation or fact with each `if` whose condition is known
    /// decided.
    fn fact_at_ifs(&mut self, b: &mut Branch, proof: Tm, p: Tm) {
        let (proof, p) = self.decide_ifs(b, proof, p);
        self.bind(b, proof, p);
    }

    fn decide_ifs(&mut self, b: &Branch, mut proof: Tm, mut p: Tm) -> (Tm, Tm) {
        let mut conditions = vec![];
        ifs(&p, &mut conditions);
        for d in conditions {
            if !occurs(&d, &p) {
                continue;
            }
            let Some((value, h)) = self.condition(b, &d) else {
                continue;
            };
            let v = konst(if value { "Bool.true" } else { "Bool.false" });
            let (Some(body), Some(open)) = (
                super::search::abstract_term(&p, &d, 1),
                super::search::abstract_term(&p, &d, 0),
            ) else {
                continue;
            };
            proof = carry(&c::tree::bool_ty(), &d, &v, &h, body, proof);
            p = reduce(&instantiate(&open, &v));
        }
        (proof, p)
    }

    /// The first `if` of `p` whose condition is known, its value and why.
    fn decided_if(&mut self, b: &Branch, p: &Tm) -> Option<(Tm, bool, Tm)> {
        let mut conditions = vec![];
        ifs(p, &mut conditions);
        conditions.into_iter().find_map(|d| {
            let (value, h) = self.condition(b, &d)?;
            Some((d, value, h))
        })
    }

    /// The value of the condition `d` and the proof of `d = value`.
    pub(super) fn condition(&mut self, b: &Branch, d: &Tm) -> Option<(bool, Tm)> {
        for value in [true, false] {
            let v = konst(if value { "Bool.true" } else { "Bool.false" });
            if let Some(h) = b.known(&eq(c::tree::bool_ty(), d.clone(), v)) {
                return Some((value, h.clone()));
            }
        }
        let (name, _, args) = spine(d)?;
        let &[x, y] = args.as_slice() else {
            return None;
        };
        let q = compared(name, x, y)?;
        if let Some(p) = self.arithmetic(b, &q) {
            let h = apps(
                konst(&format!("{name}.complete")),
                [x.clone(), y.clone(), p],
            );
            return Some((true, h));
        }
        let no = c::tree::not_prop(q);
        let p = self.arithmetic(b, &no)?;
        // `d = false`: at `d = true` the comparison would hold
        let refl = |v: Tm| apps(c::tree::c("Eq.refl", &[1]), [c::tree::bool_ty(), v]);
        let is = |v: Tm| eq(c::tree::bool_ty(), d.clone(), v);
        let (t, f) = (konst("Bool.true"), konst("Bool.false"));
        let absurd = app(
            p,
            apps(
                konst(&format!("{name}.sound")),
                [x.clone(), y.clone(), Tm::Bound { i: 0 }],
            ),
        );
        let h = apps(
            c::tree::c("Bool.rec", &[0]),
            [
                lam(
                    c::tree::bool_ty(),
                    pi(
                        eq(c::tree::bool_ty(), shift(d, 1), Tm::Bound { i: 0 }),
                        shift(&is(f.clone()), 2),
                    ),
                ),
                lam(is(f.clone()), Tm::Bound { i: 0 }),
                lam(
                    is(t),
                    apps(c::tree::c("False.elim", &[0]), [shift(&is(f), 1), absurd]),
                ),
                d.clone(),
                refl(d.clone()),
            ],
        );
        Some((false, h))
    }

    /// `linear` at a proposition it takes.
    pub(super) fn arithmetic(&mut self, b: &Branch, p: &Tm) -> Option<Tm> {
        self.steps += 1;
        if self.steps > STEPS {
            return None;
        }
        linear::prove(self.k, self.st, &b.l, p).ok()
    }

    /// A proof of `p` that takes no search of its own.
    pub(super) fn quick(&mut self, b: &Branch, p: &Tm) -> Option<Tm> {
        if let Some(h) = b.known(p) {
            return Some(h.clone());
        }
        if let Some(("And", _, args)) = spine(p)
            && let &[x, y] = args.as_slice()
        {
            let (hx, hy) = (self.quick(b, x)?, self.quick(b, y)?);
            return Some(apps(konst("And.intro"), [x.clone(), y.clone(), hx, hy]));
        }
        if let Some(("Or", _, args)) = spine(p)
            && let &[x, y] = args.as_slice()
        {
            for (side, q) in [("Or.inl", x), ("Or.inr", y)] {
                if let Some(h) = self.quick(b, q) {
                    return Some(apps(konst(side), [x.clone(), y.clone(), h]));
                }
            }
            return None;
        }
        if let Some(("Eq", levels, args)) = spine(p)
            && let &[ty, x, y] = args.as_slice()
            && x == y
        {
            return Some(apps(c::tree::c("Eq.refl", levels), [ty.clone(), x.clone()]));
        }
        if arithmetic(p) {
            return self.arithmetic(b, p);
        }
        // a comparison under conditions
        if let Tm::Pi { domain, body } = p
            && self.is_prop(b, domain)
        {
            let mut inner = b.clone_without_defs();
            let x = self.name("i");
            inner.l.push((x.clone(), prop(self.st, domain)));
            self.learn(&mut inner, var(&x), (**domain).clone());
            // what the condition gives at once
            for p in std::mem::take(&mut inner.pending) {
                if p.premises.iter().all(|(_, q)| arithmetic(q))
                    && let Some((h, q)) = p.with(|q| self.quick(&inner, q))
                {
                    self.bind(&mut inner, h, q);
                }
            }
            let h = self.quick(&inner, &instantiate(body, &var(&x)))?;
            let h = binding::lets(h, inner.defs)?;
            return Some(lam((**domain).clone(), binding::var(h, &x)?));
        }
        None
    }

    /// Apply the implications whose premises hold: did one?
    fn apply(&mut self, b: &mut Branch) -> bool {
        let mut any = false;
        for p in std::mem::take(&mut b.pending) {
            let premises: Vec<&Tm> = p.premises.iter().map(|(_, q)| q).collect();
            let key = format!("{premises:?}");
            if b.known(&p.concl).is_some() {
                continue;
            }
            if b.tried.get(&key) == Some(&b.facts.len()) {
                b.pending.push(p);
                continue;
            }
            match p.with(|q| self.quick(b, q)) {
                Some((h, q)) => {
                    any = true;
                    self.fact_at_ifs(b, h, q);
                }
                None => {
                    b.tried.insert(key, b.facts.len());
                    b.pending.push(p);
                }
            }
        }
        any
    }

    /// Replace each opened proposition a fact states by its definition,
    /// and decide the `if`s that can be decided now.
    fn open_facts(&mut self, b: &mut Branch) -> bool {
        let n = b.facts.len();
        let equations = prop_equations(b);
        for (h, p) in b.facts.clone() {
            for (call, body, e) in &equations {
                if p == *call {
                    self.bind(b, along(&h, call, body, e), body.clone());
                }
            }
            if has_if(&p) {
                let (h, q) = self.decide_ifs(b, h, p.clone());
                if q != p {
                    self.bind(b, h, q);
                }
            }
        }
        b.facts.len() > n
    }

    /// Equalities between calls of one function whose arguments are equal:
    /// `f x = f y` for numbers, `P y` from `P x` for propositions.
    fn congruences(&mut self, b: &mut Branch, goal: &Tm) -> bool {
        let n = b.facts.len();
        let ground: Vec<Tm> = self.ground(b, goal).into_iter().map(|(t, _)| t).collect();
        for i in 0..ground.len() {
            for j in i + 1..ground.len() {
                let (x, y) = (&ground[i], &ground[j]);
                let (Some((f, _, xs)), Some((g, _, ys))) = (spine(x), spine(y)) else {
                    continue;
                };
                if f != g || xs.len() != ys.len() {
                    continue;
                }
                let differ: Vec<usize> = (0..xs.len()).filter(|&i| !alike(xs[i], ys[i])).collect();
                let mut proofs = vec![];
                for &i in &differ {
                    match self.equal(b, xs[i], ys[i]) {
                        Some(h) => proofs.push(h),
                        None => break,
                    }
                }
                if proofs.len() != differ.len() {
                    continue;
                }
                let same = |xs: &[&Tm]| -> Vec<Tm> { xs.iter().map(|x| (*x).clone()).collect() };
                self.congruent(b, f, same(&xs), same(&ys), &differ, &proofs);
            }
        }
        b.facts.len() > n
    }

    /// The calls whose argument an equation rewrites, at its other side:
    /// `f(g(x)) = f(y)` from `g(x) = y`. Not for numbers, which
    /// `congruences` compares by `linear`.
    fn rewrites(&mut self, b: &mut Branch, goal: &Tm) -> bool {
        let n = b.facts.len();
        let equations = data_equations(b);
        if equations.is_empty() {
            return false;
        }
        for (call, _) in self.ground(b, goal) {
            let Some((f, _, args)) = spine(&call) else {
                continue;
            };
            for (ty, x, y, h) in &equations {
                if !args.contains(&x) {
                    continue;
                }
                let id = c::tree::id(self.st, &call);
                let Some((result, _)) = self.k.type_of(self.st, &b.l, &id) else {
                    continue;
                };
                let result = c::tree::tree(self.st, result);
                let at = |v: Tm, by: u32| {
                    let args = args
                        .iter()
                        .map(|a| if a == &x { v.clone() } else { shift(a, by) });
                    apps(konst(f), args)
                };
                let body = eq(
                    shift(&result, 2),
                    shift(&call, 2),
                    at(Tm::Bound { i: 1 }, 2),
                );
                let refl = apps(c::tree::c("Eq.refl", &[1]), [result.clone(), call.clone()]);
                let p = eq(result, call.clone(), at(y.clone(), 0));
                self.bind(b, carry(ty, x, y, h, body, refl), p);
            }
        }
        b.facts.len() > n
    }

    /// `goal` with every equation between data used from left to right.
    fn rewritten(&mut self, b: &Branch, goal: &Tm) -> Option<Tm> {
        let equations = data_equations(b);
        let mut at = goal.clone();
        let mut steps = vec![];
        while steps.len() < ROUNDS
            && let Some(e) = equations.iter().find(|(_, x, _, _)| occurs(x, &at))
        {
            let body = super::search::abstract_term(&at, &e.1, 1)?;
            at = instantiate(&super::search::abstract_term(&at, &e.1, 0)?, &e.2);
            steps.push((e, body));
        }
        if steps.is_empty() {
            return None;
        }
        let mut proof = self.close(b, &at)?;
        for ((ty, x, y, h), body) in steps.into_iter().rev() {
            proof = carry(ty, y, x, &symm(ty, x, y, h), body, proof);
        }
        Some(proof)
    }

    /// A proof that the numbers `x` and `y` are equal.
    fn equal(&mut self, b: &mut Branch, x: &Tm, y: &Tm) -> Option<Tm> {
        if matches!((x, y), (Tm::Nat { .. }, Tm::Nat { .. })) {
            return None;
        }
        let p = eq(konst("Nat"), x.clone(), y.clone());
        if let Some(h) = b.known(&p) {
            return Some(h.clone());
        }
        let key = format!("{x:?} {y:?}");
        if b.unequal.get(&key) == Some(&b.comparisons) {
            return None;
        }
        if self.number(b, x)
            && self.number(b, y)
            && let Some(h) = self.arithmetic(b, &p)
        {
            return Some(h);
        }
        b.unequal.insert(key, b.comparisons);
        None
    }

    fn number(&mut self, b: &Branch, x: &Tm) -> bool {
        matches!(x, Tm::Nat { .. }) || {
            let nat = prop(self.st, &konst("Nat"));
            super::search::has_type(self.k, self.st, &b.l, x, &nat)
        }
    }

    fn congruent(
        &mut self,
        b: &mut Branch,
        f: &str,
        mut xs: Vec<Tm>,
        ys: Vec<Tm>,
        differ: &[usize],
        proofs: &[Tm],
    ) {
        let call = |xs: &[Tm]| apps(konst(f), xs.iter().cloned());
        let x = call(&xs);
        let is_prop = self.is_prop(b, &x);
        let is_nat = !is_prop && self.number(b, &x);
        if !is_prop && !is_nat {
            return;
        }
        let y = call(&ys);
        let known = if is_prop { b.known(&x).cloned() } else { None };
        let back = if is_prop { b.known(&y).cloned() } else { None };
        // the motive's start: `P x` itself, or `f x = f x`
        let refl = apps(c::tree::c("Eq.refl", &[1]), [konst("Nat"), x.clone()]);
        let mut proof = match (&known, &back, is_nat) {
            (Some(h), None, _) => h.clone(),
            (None, Some(_), _) => {
                // the other way round
                let flipped: Vec<Tm> = differ
                    .iter()
                    .zip(proofs)
                    .map(|(&i, h)| symm(&konst("Nat"), &xs[i], &ys[i], h))
                    .collect();
                return self.congruent(b, f, ys, xs, differ, &flipped);
            }
            (None, None, true) => refl,
            _ => return,
        };
        for (&i, h) in differ.iter().zip(proofs) {
            let mut at: Vec<Tm> = xs.iter().map(|x| shift(x, 2)).collect();
            at[i] = Tm::Bound { i: 1 };
            let body = if is_nat {
                eq(konst("Nat"), shift(&x, 2), call(&at))
            } else {
                call(&at)
            };
            proof = carry(&konst("Nat"), &xs[i], &ys[i], h, body, proof);
            xs[i] = ys[i].clone();
        }
        let p = if is_nat { eq(konst("Nat"), x, y) } else { y };
        self.bind(b, proof, p);
    }

    // ---- the goal ----

    /// A proof of `goal` in the branch, closed under what it derives.
    pub(super) fn prove(&mut self, b: Branch, goal: &Tm, depth: u32) -> Option<Tm> {
        if self.steps > STEPS {
            return None;
        }
        let mut b = b;
        let goal = &b.spelled(&beta_head(goal.clone()));
        match goal {
            Tm::LetE { value, body, .. } => {
                return self.prove(b, &instantiate(body, value), depth);
            }
            Tm::Pi { domain, body } => {
                let defs = std::mem::take(&mut b.defs);
                let x = self.name("i");
                b.l.push((x.clone(), prop(self.st, domain)));
                if self.is_prop(&b, domain) {
                    self.learn(&mut b, var(&x), (**domain).clone());
                }
                let p = self.prove(b, &instantiate(body, &var(&x)), depth)?;
                return binding::lets(lam((**domain).clone(), binding::var(p, &x)?), defs);
            }
            _ => {}
        }
        if let Some(("And", _, args)) = spine(goal)
            && let &[x, y] = args.as_slice()
        {
            let hx = self.prove(b.clone(), x, depth)?;
            let hy = self.prove(b, y, depth)?;
            return Some(apps(konst("And.intro"), [x.clone(), y.clone(), hx, hy]));
        }
        let outer = std::mem::take(&mut b.defs);
        let proof = self.atomic(&mut b, goal, depth)?;
        let proof = binding::lets(proof, std::mem::take(&mut b.defs))?;
        binding::lets(proof, outer)
    }

    fn atomic(&mut self, b: &mut Branch, goal: &Tm, depth: u32) -> Option<Tm> {
        for round in 0..ROUNDS {
            if let Some(h) = self.close(b, goal) {
                return Some(h);
            }
            let mut any = self.instantiate(b, goal, false);
            // a goal with a decided `if` is proved at its arm
            if let Some((d, value, h)) = self.decided_if(b, goal) {
                let v = konst(if value { "Bool.true" } else { "Bool.false" });
                let body = super::search::abstract_term(goal, &d, 1)?;
                let open = super::search::abstract_term(goal, &d, 0)?;
                let arm = reduce(&instantiate(&open, &v));
                let p = self.prove(b.clone_without_defs(), &arm, depth)?;
                let ty = c::tree::bool_ty();
                return Some(carry(&ty, &v, &d, &symm(&ty, &d, &v, &h), body, p));
            }
            // a goal that opens is proved open, as far as is known
            if let Some((_, body, e)) = prop_equations(b).into_iter().rfind(|(c, _, _)| c == goal) {
                let p = self.prove(b.clone_without_defs(), &body, depth)?;
                return Some(back_along(goal, &body, &e, p));
            }
            any |= self.open_facts(b);
            any |= self.apply(b);
            any |= self.rewrites(b, goal);
            if !any && !self.congruences(b, goal) {
                if self.trace {
                    eprintln!("   saturated in {round} rounds, {} facts", b.facts.len());
                }
                break;
            }
        }
        if let Some(h) = self.close(b, goal) {
            return Some(h);
        }
        if arithmetic(goal)
            && let Some(h) = self.arithmetic(b, goal)
        {
            return Some(h);
        }
        if let Some(h) = self.rewritten(b, goal) {
            return Some(h);
        }
        if let Some(h) = self.arithmetic(b, &konst("False")) {
            return Some(ex_falso(goal, h));
        }
        if depth == 0 {
            return None;
        }
        if !std::mem::replace(&mut b.guessed, true) && self.instantiate(b, goal, true) {
            return self.atomic(b, goal, depth);
        }
        if let Some(h) = self.by_premise(b, goal, depth) {
            return Some(h);
        }
        // one side of `||`, without a case split
        if let Some(("Or", _, args)) = spine(goal)
            && let &[x, y] = args.as_slice()
        {
            for (side, q) in [("Or.inl", x), ("Or.inr", y)] {
                if let Some(h) = self.prove(b.clone_without_defs(), q, 0) {
                    return Some(apps(konst(side), [x.clone(), y.clone(), h]));
                }
            }
        }
        if let Some((h, x, y)) = open_or(b) {
            return self.either(b, goal, &h, &x, &y, depth - 1);
        }
        let d = self.undecided(b, goal)?;
        self.split(b, goal, &d, depth - 1)
    }

    fn close(&mut self, b: &Branch, goal: &Tm) -> Option<Tm> {
        if let Some(h) = b.known(goal) {
            return Some(h.clone());
        }
        if let Some(h) = b.known(&konst("False")) {
            return Some(ex_falso(goal, h.clone()));
        }
        if arithmetic(goal) {
            return None;
        }
        self.quick(b, goal)
    }

    /// An implication whose premise is a definition to open: prove the
    /// premise in its own right, once, and go on with the conclusion.
    /// Those with the fewest premises to prove go first.
    fn by_premise(&mut self, b: &mut Branch, goal: &Tm, depth: u32) -> Option<Tm> {
        if b.nested {
            return None;
        }
        let mut order: Vec<(usize, usize)> = vec![];
        for (i, p) in b.pending.iter().enumerate() {
            let open = p
                .premises
                .iter()
                .filter(|(_, q)| self.quick(b, q).is_none());
            order.push((open.count(), i));
        }
        order.sort_unstable();
        for (_, i) in order {
            let p = b.pending[i].clone();
            let opens = |q: &Tm| {
                !arithmetic(q) && spine(q).is_some_and(|(h, _, _)| matchable(h) && h != "Eq")
            };
            if !p.premises.iter().any(|(_, q)| opens(q)) {
                continue;
            }
            let premises: Vec<&Tm> = p.premises.iter().map(|(_, q)| q).collect();
            let key = format!("nested {premises:?}");
            if !b.made.insert(key) {
                continue;
            }
            if self.trace {
                eprintln!("   premise {}", show(premises[0]));
            }
            let proved = p.with(|q| match self.quick(b, q) {
                Some(h) => Some(h),
                None => {
                    let mut inner = b.clone_without_defs();
                    inner.pending.remove(i);
                    inner.nested = true;
                    self.prove(inner, q, depth - 1)
                }
            });
            if let Some((h, q)) = proved {
                b.pending.remove(i);
                self.fact_at_ifs(b, h, q);
                return self.atomic(b, goal, depth - 1);
            }
        }
        None
    }

    /// The decision to split on: an `if`'s condition, or a comparison an
    /// implication waits for.
    fn undecided(&mut self, b: &Branch, goal: &Tm) -> Option<Tm> {
        let decided = |d: &Tm| {
            [true, false].iter().any(|v| {
                let v = konst(if *v { "Bool.true" } else { "Bool.false" });
                b.known(&eq(c::tree::bool_ty(), d.clone(), v)).is_some()
            })
        };
        let mut all = vec![];
        ifs(goal, &mut all);
        for (_, p) in &b.facts {
            ifs(p, &mut all);
        }
        for p in &b.pending {
            for (_, q) in &p.premises {
                comparisons(q, &mut all);
            }
        }
        all.into_iter().find(|d| !decided(d))
    }

    /// `goal` from `h : x || y`, by cases.
    fn either(
        &mut self,
        b: &mut Branch,
        goal: &Tm,
        h: &Tm,
        x: &Tm,
        y: &Tm,
        depth: u32,
    ) -> Option<Tm> {
        if self.trace {
            eprintln!("   either {} or {}", show(x), show(y));
        }
        let mut case = |p: &Tm| {
            let name = self.name("s");
            let mut inner = b.clone_without_defs();
            inner.l.push((name.clone(), prop(self.st, p)));
            self.learn(&mut inner, var(&name), p.clone());
            let proof = self.prove(inner, goal, depth)?;
            Some(lam(p.clone(), binding::var(proof, &name)?))
        };
        let (l, r) = (case(x)?, case(y)?);
        Some(apps(
            konst("Or.elim"),
            [x.clone(), y.clone(), goal.clone(), h.clone(), l, r],
        ))
    }

    /// `goal` by cases on the decision `d`.
    fn split(&mut self, b: &mut Branch, goal: &Tm, d: &Tm, depth: u32) -> Option<Tm> {
        if self.trace {
            eprintln!("   split {}", show(d));
        }
        let mut case = |value: &str| {
            let is = eq(c::tree::bool_ty(), d.clone(), konst(value));
            let x = self.name("s");
            let mut inner = b.clone_without_defs();
            inner.l.push((x.clone(), prop(self.st, &is)));
            self.learn(&mut inner, var(&x), is.clone());
            let p = self.prove(inner, goal, depth)?;
            Some(lam(is, binding::var(p, &x)?))
        };
        let (no, yes) = (case("Bool.false")?, case("Bool.true")?);
        let motive = lam(
            c::tree::bool_ty(),
            pi(
                eq(c::tree::bool_ty(), shift(d, 1), Tm::Bound { i: 0 }),
                shift(goal, 2),
            ),
        );
        let refl = apps(c::tree::c("Eq.refl", &[1]), [c::tree::bool_ty(), d.clone()]);
        Some(apps(
            c::tree::c("Bool.rec", &[0]),
            [motive, no, yes, d.clone(), refl],
        ))
    }
}

impl Branch {
    /// The branch for a proof that stands under this one's `let`s.
    fn clone_without_defs(&self) -> Self {
        Self {
            defs: vec![],
            ..self.clone()
        }
    }
}

/// A known `x || y` of which neither side is known.
fn open_or(b: &Branch) -> Option<(Tm, Tm, Tm)> {
    b.facts.iter().find_map(|(h, p)| {
        let ("Or", _, args) = spine(p)? else {
            return None;
        };
        let &[x, y] = args.as_slice() else {
            return None;
        };
        let open = b.known(x).is_none() && b.known(y).is_none();
        open.then(|| (h.clone(), x.clone(), y.clone()))
    })
}

/// The equations between values that are not numbers in the facts, from a
/// call or a variable to a term without it: type, sides and proof.
fn data_equations(b: &Branch) -> Vec<(Tm, Tm, Tm, Tm)> {
    let mut out = vec![];
    for (h, p) in &b.facts {
        if let Some(("Eq", _, args)) = spine(p)
            && let &[ty, x, y] = args.as_slice()
            && ![konst("Nat"), c::tree::bool_ty(), Tm::Sort { u: 0 }].contains(ty)
            && (matches!(x, Tm::Var { .. }) || spine(x).is_some_and(|(f, _, _)| matchable(f)))
            && !occurs(x, y)
        {
            out.push((ty.clone(), x.clone(), y.clone(), h.clone()));
        }
    }
    out
}

/// The equations between propositions in the facts: a call, its body and
/// the proof.
fn prop_equations(b: &Branch) -> Vec<(Tm, Tm, Tm)> {
    let mut out = vec![];
    for (h, p) in &b.facts {
        if let Some(("Eq", _, args)) = spine(p)
            && let &[Tm::Sort { u: 0 }, call, body] = args.as_slice()
        {
            out.push((call.clone(), body.clone(), h.clone()));
        }
    }
    out
}

// ---- terms ----

/// A call the strategy matches on: of a function of the program, not of
/// the logic or of arithmetic.
fn matchable(head: &str) -> bool {
    head.contains("::") && !head.ends_with(".rec") && !head.starts_with('$')
}

/// The calls in `t` that name no binder of `t`, outermost first.
fn calls(t: &Tm, out: &mut Vec<Tm>) {
    if let Some((h, _, args)) = spine(t) {
        if matchable(h) && !args.is_empty() && unshift(t, u32::MAX).is_some() {
            out.push(t.clone());
        }
        return args.iter().for_each(|a| calls(a, out));
    }
    match t {
        Tm::App { f, a } => {
            calls(f, out);
            calls(a, out);
        }
        Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
            calls(domain, out);
            calls(body, out);
        }
        Tm::IsBool { t, .. } => calls(t, out),
        _ => {}
    }
}

/// The last argument of `t`, where it is a proof the value of `t` does
/// not depend on: of a list index in range, of a value's range.
fn proof_argument(t: &Tm) -> Option<&Tm> {
    let Tm::App { f, a } = t else {
        return None;
    };
    let mut head = &**f;
    for _ in 0..3 {
        let Tm::App { f, .. } = head else {
            return None;
        };
        head = f;
    }
    let holds = matches!(head, Tm::Const { name, .. } if name == "List.get" || name == "PSigma.mk");
    holds.then_some(&**a)
}

/// `t` and `u` are the same up to the proofs they hold.
pub(super) fn alike(t: &Tm, u: &Tm) -> bool {
    match (t, u) {
        (Tm::App { f, a }, Tm::App { f: g, a: b }) => {
            alike(f, g)
                && (alike(a, b) || proof_argument(t).is_some() && proof_argument(u).is_some())
        }
        (Tm::Lam { domain, body }, Tm::Lam { domain: d, body: b })
        | (Tm::Pi { domain, body }, Tm::Pi { domain: d, body: b }) => {
            alike(domain, d) && alike(body, b)
        }
        _ => t == u,
    }
}

/// Calls among `all` that together name each of `vars`: at every step the
/// one with the most variables still missing.
fn together(vars: &[&str], all: &[Tm]) -> Option<Vec<Tm>> {
    let mut missing: Vec<&str> = vars.to_vec();
    let mut out = vec![];
    while !missing.is_empty() {
        let names = |t: &Tm| missing.iter().filter(|x| t.any_var(&|y| y == **x)).count();
        let best = all.iter().rev().max_by_key(|t| names(t))?;
        if names(best) == 0 {
            return None;
        }
        out.push(best.clone());
        missing.retain(|x| !best.any_var(&|y| y == *x));
    }
    Some(out)
}

/// `t` is `pattern` at values for the variables among `binders`.
pub(super) fn matches(
    pattern: &Tm,
    t: &Tm,
    binders: &[(String, Tm, bool)],
    loose: bool,
    set: &mut BTreeMap<String, Tm>,
) -> bool {
    let variable = |x: &str| binders.iter().any(|(y, _, premise)| x == y && !premise);
    if let Tm::Var { x } = pattern
        && variable(x)
    {
        return match set.get(x) {
            Some(v) => v == t,
            None => {
                set.insert(x.clone(), t.clone());
                true
            }
        };
    }
    // two proofs of one proposition are the same
    if proof_argument(pattern).is_some()
        && proof_argument(t).is_some()
        && let (Tm::App { f, .. }, Tm::App { f: g, .. }) = (pattern, t)
    {
        return matches(f, g, binders, loose, set);
    }
    match (pattern, t) {
        (Tm::App { f, a }, Tm::App { f: g, a: b }) => {
            matches(f, g, binders, loose, set)
                && (matches(a, b, binders, loose, set)
                    || loose && !a.any_var(&|x| variable(x) && !set.contains_key(x)))
        }
        _ => pattern == t,
    }
}

/// `Bool.rec M F T d (Eq.refl d)`: the condition `d` of a logical `if`.
pub(super) fn if_condition(t: &Tm) -> Option<&Tm> {
    let ("Bool.rec", _, args) = spine(t)? else {
        return None;
    };
    let d = *args.get(3)?;
    let constant = matches!(d, Tm::Const { .. });
    (args.len() == 5 && !constant && unshift(d, u32::MAX).is_some()).then_some(d)
}

pub(super) fn ifs(t: &Tm, out: &mut Vec<Tm>) {
    if let Some(d) = if_condition(t)
        && !out.contains(d)
    {
        out.push(d.clone());
    }
    match t {
        Tm::App { f, a } => {
            ifs(f, out);
            ifs(a, out);
        }
        Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
            ifs(domain, out);
            ifs(body, out);
        }
        _ => {}
    }
}

fn has_if(t: &Tm) -> bool {
    let mut out = vec![];
    ifs(t, &mut out);
    !out.is_empty()
}

/// `t` with each `if` at a constant taken.
pub(super) fn reduce(t: &Tm) -> Tm {
    if let Some(("Bool.rec", _, args)) = spine(t)
        && args.len() == 5
        && let Tm::Const { name, .. } = args[3]
    {
        let arm = if name == "Bool.true" {
            args[2]
        } else {
            args[1]
        };
        return reduce(&beta_head(app(arm.clone(), args[4].clone())));
    }
    match t {
        Tm::App { f, a } => app(reduce(f), reduce(a)),
        Tm::Lam { domain, body } => lam(reduce(domain), reduce(body)),
        Tm::Pi { domain, body } => pi(reduce(domain), reduce(body)),
        // what an `if` knows in its branches
        Tm::IsBool { t, value } => Tm::IsBool {
            t: Box::new(reduce(t)),
            value: *value,
        },
        _ => t.clone(),
    }
}

/// A proposition `linear` takes.
pub(super) fn arithmetic(p: &Tm) -> bool {
    if let Tm::Pi { domain, body } = p {
        return **body == konst("False") && arithmetic(domain);
    }
    match spine(p) {
        Some(("Nat.le" | "Int.le" | "Int.lt" | "False", _, _)) => true,
        Some(("Eq", _, args)) => {
            matches!(args.first(), Some(t) if **t == konst("Nat") || **t == konst("Int"))
        }
        _ => false,
    }
}

/// The deciders of the comparisons in a premise.
fn comparisons(p: &Tm, out: &mut Vec<Tm>) {
    if let Tm::Pi { domain, body } = p
        && **body == konst("False")
    {
        return comparisons(domain, out);
    }
    match spine(p) {
        Some(("And" | "Or", _, args)) => args.iter().for_each(|a| comparisons(a, out)),
        Some(("Nat.le", _, args)) if args.len() == 2 => {
            out.push(apps(konst("Nat.ble"), [args[0].clone(), args[1].clone()]))
        }
        Some(("Eq", _, args)) if args.len() == 3 && *args[0] == konst("Nat") => {
            out.push(apps(konst("Nat.beq"), [args[1].clone(), args[2].clone()]))
        }
        _ => {}
    }
}

/// `d = true` or `d = false`.
fn decided(p: &Tm) -> Option<(&Tm, bool)> {
    let ("Eq", _, args) = spine(p)? else {
        return None;
    };
    let &[ty, d, v] = args.as_slice() else {
        return None;
    };
    if *ty != c::tree::bool_ty() {
        return None;
    }
    match v {
        Tm::Const { name, .. } if name == "Bool.true" => Some((d, true)),
        Tm::Const { name, .. } if name == "Bool.false" => Some((d, false)),
        _ => None,
    }
}

fn compared(decider: &str, x: &Tm, y: &Tm) -> Option<Tm> {
    match decider {
        "Nat.ble" => Some(c::tree::nat_le(x.clone(), y.clone())),
        "Nat.beq" => Some(eq(konst("Nat"), x.clone(), y.clone())),
        _ => None,
    }
}

// ---- proofs ----

pub(super) fn ex_falso(goal: &Tm, h: Tm) -> Tm {
    apps(c::tree::c("False.elim", &[0]), [goal.clone(), h])
}

/// From `p`, a proof of `body` at `x`, and `h : x = y`, the proof at `y`.
/// `body` is under the value (index 1) and its equation (index 0).
pub(super) fn carry(ty: &Tm, x: &Tm, y: &Tm, h: &Tm, body: Tm, p: Tm) -> Tm {
    let motive = lam(
        ty.clone(),
        lam(eq(shift(ty, 1), shift(x, 1), Tm::Bound { i: 0 }), body),
    );
    apps(
        c::tree::c("Eq.rec", &[0, 1]),
        [ty.clone(), x.clone(), motive, p, y.clone(), h.clone()],
    )
}

/// `y = x` from `h : x = y`.
pub(super) fn symm(ty: &Tm, x: &Tm, y: &Tm, h: &Tm) -> Tm {
    let refl = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), x.clone()]);
    let body = eq(shift(ty, 2), Tm::Bound { i: 1 }, shift(x, 2));
    carry(ty, x, y, h, body, refl)
}

/// `body` from `h : call` and `e : call = body`.
fn along(h: &Tm, call: &Tm, body: &Tm, e: &Tm) -> Tm {
    let sort = Tm::Sort { u: 0 };
    carry(&sort, call, body, e, Tm::Bound { i: 1 }, h.clone())
}

/// `call` from `p : body` and `e : call = body`.
fn back_along(call: &Tm, body: &Tm, e: &Tm, p: Tm) -> Tm {
    let sort = Tm::Sort { u: 0 };
    along(&p, body, call, &symm(&sort, call, body, e))
}

/// A term for the trace.
pub(super) fn show(t: &Tm) -> String {
    match t {
        Tm::Var { x } => x.clone(),
        Tm::Bound { i } => format!("#{i}"),
        Tm::Nat { n } => n.clone(),
        Tm::Const { name, .. } => name.rsplit("::").next().unwrap_or(name).to_string(),
        Tm::App { .. } => {
            let mut args = vec![];
            let mut f = t;
            while let Tm::App { f: g, a } = f {
                args.push(show(a));
                f = g;
            }
            args.reverse();
            format!("{}({})", show(f), args.join(", "))
        }
        Tm::Pi { domain, body } => format!("({} -> {})", show(domain), show(body)),
        Tm::Lam { body, .. } => format!("(\\ {})", show(body)),
        _ => "..".into(),
    }
}
