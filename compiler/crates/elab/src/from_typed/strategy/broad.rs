//! The step `g.search(names)` (`logic.strategy.search`): the usual loop of a
//! program verifier, over the facts of a goal.
//!
//! 1. Introduce binders and split conjunctions.
//! 2. Saturate: open definitions, use quantified facts and lemmas where a
//!    term matches, decide `if`s, apply implications whose premises hold,
//!    and use equations. `linear` compares numbers, and other values are
//!    rewritten from left to right.
//! 3. Close the goal by a fact, by a contradiction or by `linear`.
//! 4. Otherwise guess an instance, prove a premise in its own right, or
//!    split on a fact `p || q` or on an undecided condition, and start again.
//!
//! Each of these is bounded, and the whole by a count of work.

use std::collections::{BTreeMap, HashSet};

use proverb_core::chapter13 as c;
use proverb_core::chapter13::tree::{app, apps, eq, lam, not_prop, pi, var};

use c::TmTree as Tm;

use super::super::holes::{instantiate, shift};
use super::super::search::{abstract_term, beta_head, forward, occurs, prop, prop_of, spine};
use super::super::{binding, linear};
use super::run::{Machine, R};
use super::term::{Context, closed, conditional, is, konst};
use super::{Gives, GoalId, Host, condition};

/// Rounds of saturation between two case splits.
const ROUNDS: usize = 12;
/// Instances in a row whose premises are still open.
const AGE: usize = 2;
/// Nested case splits.
const DEPTH: u32 = 6;
/// Facts one branch may hold, and steps one search may take.
const FACTS: usize = 400;
const STEPS: usize = 4000;
/// What a step counts for in the work of the run.
const STEP: u64 = 200;

/// A quantified fact, its binders opened: `proof xs : premises -> concl` for
/// each choice of the variables `xs`.
#[derive(Clone)]
struct Rule {
    proof: Tm,
    /// Every binder in order, and whether it is a premise.
    binders: Vec<(String, Tm, bool)>,
    concl: Tm,
    /// The patterns whose match gives every variable a value, together.
    triggers: Vec<Vec<Tm>>,
}

/// An instance with premises not proved yet, each a variable of `proof` and
/// `concl` until it is.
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
struct Branch {
    l: Context,
    rules: Vec<Rule>,
    pending: Vec<Pending>,
    /// Ground facts and their proofs, the newest last.
    facts: Vec<(Tm, Tm)>,
    /// Instances made, by rule and values, and calls opened.
    made: HashSet<String>,
    /// The facts derived in this branch since its last split, for the
    /// `let`s around its proof.
    defs: Vec<(String, Tm, Tm)>,
    /// One spelling of each call that holds a proof: two mentions of
    /// `xs[i]` hold different proofs that `i` is in range, and `linear`
    /// would read them as two numbers.
    spellings: Vec<Tm>,
    /// The conditions that the program named, by what they decide.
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
    /// The branch for a proof that stands under this one's `let`s.
    fn inner(&self) -> Self {
        Self {
            defs: vec![],
            ..self.clone()
        }
    }
}

struct Broad<'h, 'a, 'p> {
    host: &'h mut Host<'a, 'p>,
    /// The definitions it may open.
    opens: Vec<usize>,
    steps: usize,
}

impl Host<'_, '_> {
    /// A proof of `goal` with its facts and what `names` give.
    pub(super) fn broad(
        &mut self,
        m: &mut Machine,
        goal: GoalId,
        names: &[usize],
    ) -> R<Option<Tm>> {
        let l = (*self.goals[goal.0].l).clone();
        let want = self.goals[goal.0].want.clone();
        let mut opens = vec![];
        let mut lemmas = vec![];
        for n in names {
            match &*self.gives(*n)? {
                Gives::Definition { .. } => opens.push(*n),
                Gives::Lemma(rule) => lemmas.push((rule.says.clone(), konst(&rule.path))),
            }
        }
        let mut broad = Broad {
            host: self,
            opens,
            steps: 0,
        };
        let mut b = broad.branch(l, goal);
        for (states, proof) in lemmas {
            broad.learn(&mut b, proof, states);
        }
        let proof = broad.prove(b, &want, DEPTH);
        let steps = broad.steps as u64;
        m.charge(steps * STEP)?;
        Ok(proof)
    }
}

impl Broad<'_, '_, '_> {
    fn name(&mut self) -> String {
        self.host.new()
    }

    fn is_prop(&mut self, b: &Branch, p: &Tm) -> bool {
        self.host.logic.is_prop(&b.l, p)
    }

    /// The branch that knows the facts of `goal`.
    fn branch(&mut self, l: Context, goal: GoalId) -> Branch {
        let mut b = Branch {
            l: l.clone(),
            ..Branch::default()
        };
        let st = &mut *self.host.logic.st;
        for (x, a) in &l {
            if let c::LogicalTy::Defined { value, .. } = a {
                let value = c::tree::tree(st, *value);
                if compared(&value).is_some() {
                    b.conditions.insert(x.clone(), value);
                }
            }
        }
        for fact in self.host.facts_of(goal) {
            self.learn(&mut b, fact.proof, fact.says);
        }
        // what `linear` reads, in one spelling
        for i in 0..b.l.len() {
            let (x, ty) = b.l[i].clone();
            if let Some(p) = prop_of(self.host.logic.st, &ty)
                && b.facts.iter().any(|(h, _)| *h == var(&x))
            {
                let p = self.spelled(&mut b, &p);
                b.l[i].1 = prop(self.host.logic.st, &p);
            }
        }
        b
    }

    /// `t` with each call that holds a proof, and each condition the program
    /// named, spelled as the branch first did. The spellings convert, by
    /// proof irrelevance and by definition.
    fn spelled(&mut self, b: &mut Branch, t: &Tm) -> Tm {
        let go = |s: &mut Self, b: &mut Branch, t: &Tm| Box::new(s.spelled(b, t));
        match t {
            Tm::Var { x } => match b.conditions.get(x).cloned() {
                Some(d) => self.spelled(b, &d),
                None => t.clone(),
            },
            Tm::App { f, a } => {
                let t = Tm::App {
                    f: go(self, b, f),
                    a: if self.host.logic.holds_proof(t) {
                        a.clone()
                    } else {
                        go(self, b, a)
                    },
                };
                if !self.host.logic.holds_proof(&t) || !closed(&t) {
                    return t;
                }
                let mut spellings = b.spellings.iter();
                if let Some(first) = spellings.find(|u| self.host.logic.alike(u, &t)) {
                    return first.clone();
                }
                b.spellings.push(t.clone());
                t
            }
            Tm::IsBool { t, value } => Tm::IsBool {
                t: go(self, b, t),
                value: *value,
            },
            Tm::Lam { domain, body } => Tm::Lam {
                domain: go(self, b, domain),
                body: go(self, b, body),
            },
            Tm::Pi { domain, body } => Tm::Pi {
                domain: go(self, b, domain),
                body: go(self, b, body),
            },
            _ => t.clone(),
        }
    }

    // ---- facts ----

    fn known(&mut self, b: &Branch, p: &Tm) -> Option<Tm> {
        let mut facts = b.facts.iter().rev();
        let found = facts.find(|(_, q)| self.host.logic.alike(q, p));
        found.map(|(h, _)| h.clone())
    }

    /// Add the fact `proof : p` and what it says at once.
    fn learn(&mut self, b: &mut Branch, proof: Tm, p: Tm) {
        // an induction hypothesis is stated by its motive
        let p = self.host.logic.settle(&p);
        let p = self.spelled(b, &p);
        if b.facts.len() > FACTS || self.steps > STEPS || self.known(b, &p).is_some() {
            return;
        }
        self.steps += 1;
        b.comparisons += usize::from(arithmetic(&p));
        match &p {
            Tm::IsBool { t, value } => {
                let p = is(t, *value);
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
                let x = self.name();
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
            && let Some((name, x, y, q)) = compared(d)
        {
            let lemma = if value { "sound" } else { "refute" };
            let h = apps(
                konst(&format!("{name}.{lemma}")),
                [x.clone(), y.clone(), proof.clone()],
            );
            b.facts.push((proof, p.clone()));
            let q = if value { q } else { not_prop(q) };
            return self.learn(b, h, q);
        }
        b.facts.push((proof, p));
    }

    /// Bind `proof : p` to a name first, for a proof used many times.
    fn bind(&mut self, b: &mut Branch, proof: Tm, p: Tm) {
        let p = self.spelled(b, &p);
        if self.known(b, &p).is_some() {
            return;
        }
        let x = self.name();
        b.l.push((x.clone(), prop(self.host.logic.st, &p)));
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
            let x = self.name();
            b.l.push((x.clone(), prop(self.host.logic.st, domain)));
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
    fn ground(b: &Branch, goal: &Tm) -> Vec<(Tm, usize)> {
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

    /// Open each call of a definition that it may open: did one?
    fn open_calls(&mut self, b: &mut Branch, ground: &[(Tm, usize)]) -> bool {
        let mut any = false;
        for (call, age) in ground {
            if *age >= AGE || self.steps > STEPS {
                continue;
            }
            for name in self.opens.clone() {
                let Ok(gives) = self.host.gives(name) else {
                    continue;
                };
                let Gives::Definition {
                    path,
                    arity,
                    opens: Some(opens),
                } = &*gives
                else {
                    continue;
                };
                let calls = spine(call)
                    .is_some_and(|(head, _, args)| head == path && args.len() == *arity);
                if !calls || !b.made.insert(format!("open {call:?}")) {
                    continue;
                }
                self.steps += 1;
                if let Some(e) = self.host.opened(&b.l, path, *arity, opens, call) {
                    any = true;
                    self.fact_at_ifs(b, e.proof, eq(e.ty, e.left, e.right));
                }
            }
        }
        any
    }

    /// One round of instances: did it find a new one? A `loose` round takes
    /// the values for a fact's variables from a call that differs in an
    /// argument the fact fixes: `below(q + 1, a, b)` from `below(q, x, y)`.
    /// Any instance is true; this one is a guess.
    fn instances(&mut self, b: &mut Branch, goal: &Tm, loose: bool) -> bool {
        let ground = Self::ground(b, goal);
        let mut any = !loose && self.open_calls(b, &ground);
        let mut found = vec![];
        for (i, rule) in b.rules.iter().enumerate() {
            for trigger in &rule.triggers {
                let mut sets: Vec<(Vec<(String, Tm)>, usize)> = vec![(vec![], 0)];
                for pattern in trigger {
                    let mut next: Vec<(Vec<(String, Tm)>, usize)> = vec![];
                    for ((set, age), (t, old)) in
                        sets.iter().flat_map(|s| ground.iter().map(move |t| (s, t)))
                    {
                        let mut set = set.clone();
                        let logic = &mut self.host.logic;
                        if logic.matches(pattern, t, &rule.binders, loose, &mut set)
                            && !next.iter().any(|(s, _)| *s == set)
                        {
                            next.push((set, *age.max(old)));
                        }
                    }
                    sets = next;
                }
                for (mut set, age) in sets {
                    set.sort_by(|(x, _), (y, _)| x.cmp(y));
                    if age < AGE && b.made.insert(format!("{i} {set:?}")) {
                        found.push((i, set, age + 1));
                    }
                }
            }
        }
        any |= !found.is_empty();
        for (i, mut set, age) in found {
            let rule = b.rules[i].clone();
            let mut premises = vec![];
            let mut proof = rule.proof.clone();
            for (x, ty, premise) in &rule.binders {
                if *premise {
                    let y = self.name();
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

    /// Bind a fact with each `if` whose condition is known decided.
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
            let known = condition(&d, value, h);
            if let Some(r) = self.host.logic.decide(&p, &known) {
                p = r.result.clone();
                proof = r.forward(&known, proof);
            }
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
    fn condition(&mut self, b: &Branch, d: &Tm) -> Option<(bool, Tm)> {
        for value in [true, false] {
            if let Some(h) = self.known(b, &is(d, value)) {
                return Some((value, h));
            }
        }
        let (name, x, y, q) = compared(d)?;
        if let Some(p) = self.arithmetic(b, &q) {
            let complete = konst(&format!("{name}.complete"));
            return Some((true, apps(complete, [x.clone(), y.clone(), p])));
        }
        let p = self.arithmetic(b, &not_prop(q))?;
        // `d = false`: at `d = true` the comparison would hold
        let absurd = app(
            p,
            apps(
                konst(&format!("{name}.sound")),
                [x.clone(), y.clone(), Tm::Bound { i: 0 }],
            ),
        );
        let no = lam(is(d, false), Tm::Bound { i: 0 });
        let elim = c::tree::c("False.elim", &[0]);
        let yes = lam(is(d, true), apps(elim, [shift(&is(d, false), 1), absurd]));
        Some((false, by_value(d, &is(d, false), no, yes)))
    }

    /// `linear` at a proposition it takes.
    fn arithmetic(&mut self, b: &Branch, p: &Tm) -> Option<Tm> {
        self.steps += 1;
        if self.steps > STEPS {
            return None;
        }
        let logic = &mut self.host.logic;
        linear::prove(logic.k, logic.st, &b.l, p).ok()
    }

    /// A proof of `p` that takes no search of its own.
    fn quick(&mut self, b: &Branch, p: &Tm) -> Option<Tm> {
        if let Some(h) = self.known(b, p) {
            return Some(h);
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
            && self.host.logic.alike(x, y)
        {
            return Some(apps(
                c::tree::c("Eq.refl", levels),
                [ty.clone(), x.clone()],
            ));
        }
        if arithmetic(p) {
            return self.arithmetic(b, p);
        }
        // a comparison under conditions
        if let Tm::Pi { domain, body } = p
            && self.is_prop(b, domain)
        {
            let mut inner = b.inner();
            let x = self.name();
            inner
                .l
                .push((x.clone(), prop(self.host.logic.st, domain)));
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
            if self.known(b, &p.concl).is_some() {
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

    /// Replace each opened proposition that a fact states by its body, and
    /// decide the `if`s that can be decided now.
    fn open_facts(&mut self, b: &mut Branch) -> bool {
        let n = b.facts.len();
        let equations = prop_equations(b);
        for (h, p) in b.facts.clone() {
            for (call, body, e) in &equations {
                if p == *call {
                    self.bind(b, along(&h, call, body, e), body.clone());
                }
            }
            let mut conditions = vec![];
            ifs(&p, &mut conditions);
            if !conditions.is_empty() {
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
        let ground: Vec<Tm> = Self::ground(b, goal).into_iter().map(|(t, _)| t).collect();
        for i in 0..ground.len() {
            for j in i + 1..ground.len() {
                let (x, y) = (&ground[i], &ground[j]);
                let (Some((f, _, xs)), Some((g, _, ys))) = (spine(x), spine(y)) else {
                    continue;
                };
                if f != g || xs.len() != ys.len() {
                    continue;
                }
                let logic = &mut self.host.logic;
                let differ: Vec<usize> = (0..xs.len())
                    .filter(|&i| !logic.alike(xs[i], ys[i]))
                    .collect();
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
    /// [`Self::congruences`] compares by `linear`.
    fn rewrites(&mut self, b: &mut Branch, goal: &Tm) -> bool {
        let n = b.facts.len();
        let equations = data_equations(b);
        if equations.is_empty() {
            return false;
        }
        for (call, _) in Self::ground(b, goal) {
            let Some((f, levels, args)) = spine(&call) else {
                continue;
            };
            for (ty, x, y, h) in &equations {
                if !args.contains(&x) {
                    continue;
                }
                let Some((result, 1)) = self.host.logic.type_of(&b.l, &call) else {
                    continue;
                };
                let at = |v: Tm, by: u32| {
                    let args = args
                        .iter()
                        .map(|a| if a == &x { v.clone() } else { shift(a, by) });
                    apps(c::tree::c(f, levels), args)
                };
                let body = eq(
                    shift(&result, 2),
                    shift(&call, 2),
                    at(Tm::Bound { i: 1 }, 2),
                );
                let refl = apps(
                    c::tree::c("Eq.refl", &[1]),
                    [result.clone(), call.clone()],
                );
                let p = eq(result, call.clone(), at(y.clone(), 0));
                self.bind(b, forward(ty, x, y, h, body, refl), p);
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
            let body = abstract_term(&at, &e.1, 1)?;
            at = instantiate(&abstract_term(&at, &e.1, 0)?, &e.2);
            steps.push((e, body));
        }
        if steps.is_empty() {
            return None;
        }
        let mut proof = self.close(b, &at)?;
        for ((ty, x, y, h), body) in steps.into_iter().rev() {
            proof = forward(ty, y, x, &symm(ty, x, y, h), body, proof);
        }
        Some(proof)
    }

    /// A proof that the numbers `x` and `y` are equal.
    fn equal(&mut self, b: &mut Branch, x: &Tm, y: &Tm) -> Option<Tm> {
        if matches!((x, y), (Tm::Nat { .. }, Tm::Nat { .. })) {
            return None;
        }
        let p = eq(konst("Nat"), x.clone(), y.clone());
        if let Some(h) = self.known(b, &p) {
            return Some(h);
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
        matches!(x, Tm::Nat { .. }) || self.host.logic.has_type(&b.l, x, &konst("Nat"))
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
        let known = if is_prop { self.known(b, &x) } else { None };
        let back = if is_prop { self.known(b, &y) } else { None };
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
            proof = forward(&konst("Nat"), &xs[i], &ys[i], h, body, proof);
            xs[i] = ys[i].clone();
        }
        let p = if is_nat { eq(konst("Nat"), x, y) } else { y };
        self.bind(b, proof, p);
    }

    // ---- the goal ----

    /// A proof of `goal` in the branch, closed under what it derives.
    fn prove(&mut self, mut b: Branch, goal: &Tm, depth: u32) -> Option<Tm> {
        if self.steps > STEPS {
            return None;
        }
        let goal = self.host.logic.settle(&beta_head(goal.clone()));
        let goal = &self.spelled(&mut b, &goal);
        if let Tm::Pi { domain, body } = goal {
            let defs = std::mem::take(&mut b.defs);
            let x = self.name();
            b.l.push((x.clone(), prop(self.host.logic.st, domain)));
            if self.is_prop(&b, domain) {
                self.learn(&mut b, var(&x), (**domain).clone());
            }
            let p = self.prove(b, &instantiate(body, &var(&x)), depth)?;
            return binding::lets(lam((**domain).clone(), binding::var(p, &x)?), defs);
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
        for _ in 0..ROUNDS {
            if let Some(h) = self.close(b, goal) {
                return Some(h);
            }
            let mut any = self.instances(b, goal, false);
            // a goal with a decided `if` is proved at its arm
            if let Some((d, value, h)) = self.decided_if(b, goal) {
                let known = condition(&d, value, h);
                let r = self.host.logic.decide(goal, &known)?;
                let p = self.prove(b.inner(), &r.result, depth)?;
                return Some(r.back(&known, p));
            }
            // a goal that opens is proved open, as far as is known
            if let Some((_, body, e)) = prop_equations(b).into_iter().rfind(|(c, _, _)| c == goal) {
                let p = self.prove(b.inner(), &body, depth)?;
                return Some(back_along(goal, &body, &e, p));
            }
            any |= self.open_facts(b);
            any |= self.apply(b);
            any |= self.rewrites(b, goal);
            if !any && !self.congruences(b, goal) {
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
        if !std::mem::replace(&mut b.guessed, true) && self.instances(b, goal, true) {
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
                if let Some(h) = self.prove(b.inner(), q, 0) {
                    return Some(apps(konst(side), [x.clone(), y.clone(), h]));
                }
            }
        }
        if let Some((h, x, y)) = self.open_or(b) {
            return self.either(b, goal, &h, &x, &y, depth - 1);
        }
        let d = self.undecided(b, goal)?;
        self.split(b, goal, &d, depth - 1)
    }

    fn close(&mut self, b: &Branch, goal: &Tm) -> Option<Tm> {
        if let Some(h) = self.known(b, goal) {
            return Some(h);
        }
        if let Some(h) = self.known(b, &konst("False")) {
            return Some(ex_falso(goal, h));
        }
        if arithmetic(goal) {
            return None;
        }
        self.quick(b, goal)
    }

    /// An implication whose premise is a definition to open: prove the
    /// premise in its own right, once, and go on with the conclusion. Those
    /// with the fewest premises to prove go first.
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
            if !b.made.insert(format!("nested {premises:?}")) {
                continue;
            }
            let proved = p.with(|q| match self.quick(b, q) {
                Some(h) => Some(h),
                None => {
                    let mut inner = b.inner();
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

    /// A known `x || y` of which neither side is known.
    fn open_or(&mut self, b: &Branch) -> Option<(Tm, Tm, Tm)> {
        b.facts.iter().find_map(|(h, p)| {
            let ("Or", _, args) = spine(p)? else {
                return None;
            };
            let &[x, y] = args.as_slice() else {
                return None;
            };
            let open = self.known(b, x).is_none() && self.known(b, y).is_none();
            open.then(|| (h.clone(), x.clone(), y.clone()))
        })
    }

    /// The condition to split on: an `if`'s, or a comparison that an
    /// implication waits for.
    fn undecided(&mut self, b: &Branch, goal: &Tm) -> Option<Tm> {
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
        all.into_iter().find(|d| {
            let mut values = [true, false].into_iter();
            !values.any(|v| self.known(b, &is(d, v)).is_some())
        })
    }

    /// `goal` where `p` holds as well, as a function of the proof of `p`.
    fn case(&mut self, b: &Branch, goal: &Tm, p: Tm, depth: u32) -> Option<Tm> {
        let x = self.name();
        let mut inner = b.inner();
        inner.l.push((x.clone(), prop(self.host.logic.st, &p)));
        self.learn(&mut inner, var(&x), p.clone());
        let proof = self.prove(inner, goal, depth)?;
        Some(lam(p, binding::var(proof, &x)?))
    }

    /// `goal` from `h : x || y`, by cases.
    fn either(&mut self, b: &Branch, goal: &Tm, h: &Tm, x: &Tm, y: &Tm, depth: u32) -> Option<Tm> {
        let left = self.case(b, goal, x.clone(), depth)?;
        let right = self.case(b, goal, y.clone(), depth)?;
        let parts = [x, y, goal, h].map(Tm::clone);
        Some(apps(konst("Or.elim"), parts.into_iter().chain([left, right])))
    }

    /// `goal` by cases on the condition `d`.
    fn split(&mut self, b: &Branch, goal: &Tm, d: &Tm, depth: u32) -> Option<Tm> {
        let no = self.case(b, goal, is(d, false), depth)?;
        let yes = self.case(b, goal, is(d, true), depth)?;
        Some(by_value(d, goal, no, yes))
    }
}

/// The equations between values that are not numbers in the facts, from a
/// call or a variable to a term without it: type, sides and proof.
fn data_equations(b: &Branch) -> Vec<(Tm, Tm, Tm, Tm)> {
    let mut out = vec![];
    for (h, p) in &b.facts {
        if let Some(("Eq", [1], args)) = spine(p)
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

/// The equations between propositions in the facts: a call, its body and the
/// proof.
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

/// A call the search matches on: of a function of the program, not of the
/// logic or of arithmetic.
fn matchable(head: &str) -> bool {
    head.contains("::") && !head.ends_with(".rec") && !head.starts_with('$')
}

/// The calls in `t` that name no binder of `t`, outermost first.
fn calls(t: &Tm, out: &mut Vec<Tm>) {
    if let Some((h, _, args)) = spine(t) {
        if matchable(h) && !args.is_empty() && closed(t) {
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

/// The conditions of the `if`s of `t` that name no binder of it.
fn ifs(t: &Tm, out: &mut Vec<Tm>) {
    if let Some((d, _, _)) = conditional(t)
        && !matches!(d, Tm::Const { .. })
        && closed(d)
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

/// A proposition `linear` takes.
fn arithmetic(p: &Tm) -> bool {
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

/// The conditions that decide the comparisons in a premise.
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
    match args.as_slice() {
        [_, d, Tm::Const { name, .. }] if name == "Bool.true" => Some((d, true)),
        [_, d, Tm::Const { name, .. }] if name == "Bool.false" => Some((d, false)),
        _ => None,
    }
}

/// The comparison that the condition `d` decides, by the lemmas of its
/// decider: the decider, its operands and the proposition.
fn compared(d: &Tm) -> Option<(&str, &Tm, &Tm, Tm)> {
    let (name, _, args) = spine(d)?;
    let &[x, y] = args.as_slice() else {
        return None;
    };
    let q = match name {
        "Nat.ble" => c::tree::nat_le(x.clone(), y.clone()),
        "Nat.beq" => eq(konst("Nat"), x.clone(), y.clone()),
        _ => return None,
    };
    Some((name, x, y, q))
}

// ---- proofs ----

fn ex_falso(goal: &Tm, h: Tm) -> Tm {
    apps(c::tree::c("False.elim", &[0]), [goal.clone(), h])
}

/// `goal` by the value of the condition `d`, from a proof where it is false
/// and one where it is true.
pub(super) fn by_value(d: &Tm, goal: &Tm, no: Tm, yes: Tm) -> Tm {
    let bool_ty = c::tree::bool_ty;
    let same = eq(bool_ty(), shift(d, 1), Tm::Bound { i: 0 });
    let motive = lam(bool_ty(), pi(same, shift(goal, 2)));
    let refl = apps(c::tree::c("Eq.refl", &[1]), [bool_ty(), d.clone()]);
    apps(
        c::tree::c("Bool.rec", &[0]),
        [motive, no, yes, d.clone(), refl],
    )
}

/// `y = x` from `h : x = y`.
fn symm(ty: &Tm, x: &Tm, y: &Tm, h: &Tm) -> Tm {
    let refl = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), x.clone()]);
    let body = eq(shift(ty, 2), Tm::Bound { i: 1 }, shift(x, 2));
    forward(ty, x, y, h, body, refl)
}

/// `body` from `h : call` and `e : call = body`.
fn along(h: &Tm, call: &Tm, body: &Tm, e: &Tm) -> Tm {
    let sort = Tm::Sort { u: 0 };
    forward(&sort, call, body, e, Tm::Bound { i: 1 }, h.clone())
}

/// `call` from `p : body` and `e : call = body`.
fn back_along(call: &Tm, body: &Tm, e: &Tm, p: Tm) -> Tm {
    let sort = Tm::Sort { u: 0 };
    along(&p, body, call, &symm(&sort, call, body, e))
}
