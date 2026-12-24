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
use std::hash::BuildHasherDefault;
use std::rc::Rc;

use proverb_core::chapter13 as c;
use proverb_core::chapter13::tree::{app, apps, eq, lam, not_prop, pi, var};

use proverb_syntax::hash::{FastHasher, FastMap};

use c::TmTree as Tm;

use super::super::holes::{instantiate, shift};
use super::super::search::{
    abstract_term, beta_head, constructors_differ, forward, injections_of, occurs, prop, prop_of,
    spine,
};
use super::super::{binding, linear};
use super::run::{Machine, R};
use super::term::{Context, Logic, boolean, closed, conditional, head, is, konst};
use super::{Equation, Gives, GoalId, Host, condition};

/// Rounds of saturation between two case splits.
const ROUNDS: usize = 12;
/// Instances in a row whose premises are still open.
const AGE: usize = 2;
/// Nested case splits.
const DEPTH: u32 = 6;
/// Goals on the way from the first to one that is tried.
const GOALS: usize = 128;
/// Choices of calls whose match gives a fact its values.
const CHOICES: usize = 8;
/// Terms that one chain of equations may go through.
const CHAIN: usize = 16;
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

/// What a branch does once.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Made {
    /// Opening this call.
    Open(Tm),
    /// This rule at these values.
    Instance(usize, Vec<(String, Tm)>),
    /// In this call, replacing the left side of this equation by its right.
    Rewrite(Tm, Tm),
    /// Proving these premises in their own right.
    Premises(Vec<Tm>),
}

impl Made {
    /// Replacing, in `t`, the left side of `e` by its right.
    fn rewrite(t: &Tm, e: &Equation) -> Self {
        let states = eq(e.ty.clone(), e.left.clone(), e.right.clone());
        Self::Rewrite(t.clone(), states)
    }
}

/// Ground calls in the order they were met, each with an age: how many
/// instances with open premises led to it. One in a fact has age 0.
#[derive(Clone, Default)]
struct Calls {
    all: Vec<(Rc<Tm>, usize)>,
    at: FastMap<Rc<Tm>, usize>,
}

impl Calls {
    fn add(&mut self, logic: &mut Logic<'_, '_>, t: &Tm, age: usize) {
        calls(logic, t, false, &mut |call| match self.at.get(call) {
            Some(&i) => self.all[i].1 = self.all[i].1.min(age),
            None => {
                let call = Rc::new(call.clone());
                self.at.insert(call.clone(), self.all.len());
                self.all.push((call, age));
            }
        });
    }
}

/// What a call is, for [`Broad::congruences`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sort {
    Prop,
    Value,
    /// A constructor at its fields.
    Literal,
}

/// What one branch of the proof knows.
#[derive(Clone, Default)]
struct Branch {
    l: Context,
    rules: Vec<Rule>,
    pending: Vec<Pending>,
    /// Ground facts and their proofs, the newest last.
    facts: Vec<(Tm, Tm)>,
    /// The ground calls in the facts, and in the instances with open
    /// premises.
    calls: Calls,
    /// What was tried and needs no second try.
    made: HashSet<Made, BuildHasherDefault<FastHasher>>,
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
    unequal: FastMap<(Tm, Tm), usize>,
    /// Comparisons among the facts.
    comparisons: usize,
    /// Whether this is the proof of a premise.
    nested: bool,
    /// Whether the round of guessed instances was made.
    guessed: bool,
    /// How many goals led here.
    goals: usize,
    /// How many times equations were used in them.
    replaced: usize,
    /// Premises tried at this many facts.
    tried: FastMap<Vec<Tm>, usize>,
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
    /// What each call compared by [`Self::congruences`] is.
    sorts: FastMap<Rc<Tm>, Sort>,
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
        let mut values = vec![];
        let mut lemmas = vec![];
        for n in names {
            match &*self.gives(*n)? {
                // a value, `fn empty() -> T`, is opened wherever it stands
                Gives::Definition { path, arity: 0, .. } => values.push((*n, konst(path))),
                Gives::Definition { .. } => opens.push(*n),
                Gives::Lemma(rule) => lemmas.push((rule.says.clone(), konst(&rule.path))),
            }
        }
        let mut broad = Broad {
            host: self,
            opens,
            sorts: FastMap::default(),
            steps: 0,
        };
        let mut b = broad.branch(l, goal);
        for (states, proof) in lemmas {
            broad.learn(&mut b, proof, states);
        }
        for (name, value) in values {
            broad.open_call(&mut b, name, &value);
        }
        let proof = broad.prove(b, &want, DEPTH);
        let steps = broad.steps as u64;
        m.charge(steps * STEP)?;
        Ok(proof)
    }
}

impl Broad<'_, '_, '_> {
    fn name(&mut self) -> String {
        self.host.fresh()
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

    fn know(&mut self, b: &mut Branch, proof: Tm, p: Tm) {
        b.calls.add(&mut self.host.logic, &p, 0);
        b.facts.push((proof, p));
    }

    fn wait(&mut self, b: &mut Branch, p: Pending) {
        let logic = &mut self.host.logic;
        for (_, q) in &p.premises {
            b.calls.add(logic, q, p.age);
        }
        b.calls.add(logic, &p.concl, p.age);
        b.pending.push(p);
    }

    /// The ground calls in the goal, and then in what the branch knows.
    fn ground(&mut self, b: &Branch, goal: &Tm) -> Vec<(Rc<Tm>, usize)> {
        let mut out = Calls::default();
        out.add(&mut self.host.logic, goal, 0);
        let known = b.calls.all.iter();
        let known = known.filter(|(t, _)| !out.at.contains_key(t)).cloned();
        let known: Vec<_> = known.collect();
        out.all.extend(known);
        out.all
    }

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
                self.know(b, proof.clone(), p.clone());
                // a negated comparison is a fact for `linear`
                if **body == konst("False") && arithmetic(domain) {
                    return;
                }
                if !self.is_prop(b, domain) {
                    return self.quantified(b, proof, &p);
                }
                let x = self.name();
                self.wait(
                    b,
                    Pending {
                        proof: app(proof, var(&x)),
                        concl: instantiate(body, &var(&x)),
                        premises: vec![(x, (**domain).clone())],
                        age: 0,
                    },
                );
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
            self.know(b, proof, p);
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
            self.know(b, proof, p.clone());
            let q = if value { q } else { not_prop(q) };
            return self.learn(b, h, q);
        }
        self.know(b, proof.clone(), p.clone());
        if let Some((d, value)) = decided(&p) {
            // the other value, by a fact or by what `d` is
            let other = is(d, !value);
            if let Some(h) = self.quick(b, &other) {
                let ne = konst(["Bool.eq_true.ne", "Bool.eq_false.ne"][usize::from(value)]);
                return self.learn(b, apps(ne, [d.clone(), h, proof]), konst("False"));
            }
        }
        self.values(b, &proof, &p);
    }

    /// What the equation `proof : p` between data says at once: of the
    /// fields, where both sides are one constructor, and that it can't be,
    /// where they are two. Its right side is also compared with what else
    /// its left side equals. `x === f(x)`, which can't replace `x`, is read
    /// from right to left, and `x === S { a: x.a + 1, .. }` as the equations
    /// of its fields.
    fn values(&mut self, b: &mut Branch, proof: &Tm, p: &Tm) {
        let Some((ty, x, y)) = data_equation(p) else {
            return;
        };
        if self.own_fields(b, proof, p) {
            return;
        }
        if occurs(x, y) {
            let turned = eq(ty.clone(), y.clone(), x.clone());
            return self.learn(b, symm(ty, x, y, proof), turned);
        }
        let mut said = vec![(proof.clone(), p.clone())];
        for (h, q) in &b.facts {
            if let Some((_, u, z)) = data_equation(q)
                && u == x
                && z != y
            {
                // `y === z` from `x === y` and `x === z`
                let body = eq(shift(ty, 2), Tm::Bound { i: 1 }, shift(z, 2));
                let h = forward(ty, x, y, proof, body, h.clone());
                said.push((h, eq(ty.clone(), y.clone(), z.clone())));
            }
        }
        if *ty == c::tree::bool_ty() {
            // what a call opens to has the value of the call
            for (h, q) in said.into_iter().skip(1) {
                match data_equation(&q) {
                    Some((_, y, z)) if is_boolean(y) => {
                        self.bind(b, symm(ty, y, z, &h), eq(ty.clone(), z.clone(), y.clone()));
                    }
                    Some((_, _, z)) if is_boolean(z) => self.bind(b, h, q),
                    _ => {}
                }
            }
            return;
        }
        for (h, q) in said.iter().skip(1) {
            self.own_fields(b, h, q);
        }
        let logic = &mut self.host.logic;
        let absurd = konst("False");
        if let Some(h) = constructors_differ(logic.k, logic.st, &b.l, &absurd, &said) {
            return self.learn(b, h, absurd);
        }
        // bound, so that `linear` reads those between numbers
        for (h, q) in injections_of(logic.k, logic.st, &b.l, &said) {
            self.bind(b, h, q);
        }
    }

    /// Learn `x === S { a: x.a + 1, .. }`, proved by `proof`, with `x` as
    /// the literal of its fields: is `p` such an equation?
    fn own_fields(&mut self, b: &mut Branch, proof: &Tm, p: &Tm) -> bool {
        let own = data_equation(p).is_some_and(|(_, x, y)| occurs(x, y) || occurs(y, x));
        let Some(e) = own.then(|| self.literal(b, p)).flatten() else {
            return false;
        };
        self.learn(b, e.ahead(proof.clone()), e.states);
        true
    }

    /// Bind `proof : p` to a name first, for a proof used many times and for
    /// `linear`, which reads what is bound.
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
        // a call of a function the fact is about in general matches any call
        let general = |t: &Tm| matches!(head(t).0, Tm::Var { x } if vars.contains(&x.as_str()));
        let is_pattern = |t: &Tm| is_call(t) && !general(t);
        let mut triggers = vec![];
        // an equation rewrites its left side
        if let Some(("Eq", _, args)) = spine(&rest)
            && let Some(lhs) = args.get(1)
            && is_pattern(lhs)
            && covers(lhs)
        {
            triggers.push(vec![(*lhs).clone()]);
        } else {
            let mut all = vec![];
            let logic = &mut self.host.logic;
            let mut add = |t: &Tm| {
                calls(logic, t, false, &mut |call| {
                    if !general(call) {
                        all.push(call.clone());
                    }
                })
            };
            add(&rest);
            for (_, ty, _) in binders.iter().filter(|(_, _, premise)| *premise) {
                add(ty);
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
                triggers = together(&vars, &all);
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

    /// Open each call of a definition that it may open: did one?
    fn open_calls(&mut self, b: &mut Branch, ground: &[(Rc<Tm>, usize)]) -> bool {
        let mut any = false;
        for (call, age) in ground {
            if *age >= AGE || self.steps > STEPS {
                continue;
            }
            for name in self.opens.clone() {
                any |= self.open_call(b, name, call);
            }
        }
        any
    }

    /// Learn what `call` opens to by the definition `name`: is it a call of
    /// that, and new?
    fn open_call(&mut self, b: &mut Branch, name: usize, call: &Tm) -> bool {
        let Ok(gives) = self.host.gives(name) else {
            return false;
        };
        let Gives::Definition {
            path,
            arity,
            opens: Some(opens),
        } = &*gives
        else {
            return false;
        };
        // a call that gives a function may be applied at once
        let mut call = call;
        for _ in *arity..head(call).1 {
            let Tm::App { f, .. } = call else {
                return false;
            };
            call = f;
        }
        let calls =
            matches!(head(call), (Tm::Const { name, .. }, n) if name == path && n == *arity);
        if !calls || !b.made.insert(Made::Open(call.clone())) {
            return false;
        }
        self.steps += 1;
        let Some(e) = self.host.opened(&b.l, path, *arity, opens, call) else {
            return false;
        };
        self.fact_at_ifs(b, e.proof, eq(e.ty, e.left, e.right));
        true
    }

    /// One round of instances: did it find a new one? A `loose` round takes
    /// the values for a fact's variables from a call that differs in an
    /// argument the fact fixes: `below(q + 1, a, b)` from `below(q, x, y)`.
    /// Any instance is true; this one is a guess.
    fn instances(&mut self, b: &mut Branch, goal: &Tm, loose: bool) -> bool {
        let ground = self.ground(b, goal);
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
                    // a call of another type may have given a guess
                    let typed = |(x, ty, _): &(String, Tm, bool)| {
                        let value = set.iter().find(|(y, _)| x == y);
                        let logic = &mut self.host.logic;
                        value.is_none_or(|(_, v)| logic.has_type(&b.l, v, &ty.subst(&set)))
                    };
                    if loose && !rule.binders.iter().all(typed) {
                        continue;
                    }
                    set.sort_by(|(x, _), (y, _)| x.cmp(y));
                    if age < AGE && b.made.insert(Made::Instance(i, set.clone())) {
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
            if premises.iter().any(|(_, p)| never(p)) {
                continue;
            }
            if premises.is_empty() {
                self.fact_at_ifs(b, proof, concl);
            } else {
                self.wait(
                    b,
                    Pending {
                        proof,
                        premises,
                        concl,
                        age,
                    },
                );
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
            if let Some(r) = self.host.logic.decide(&b.l, &p, &known) {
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
        {
            if self.host.logic.alike(x, y) {
                return Some(apps(c::tree::c("Eq.refl", levels), [ty.clone(), x.clone()]));
            }
            if data_equation(p).is_some() {
                return chained(b, ty, x, y);
            }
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
            inner.l.push((x.clone(), prop(self.host.logic.st, domain)));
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
            if self.known(b, &p.concl).is_some() {
                continue;
            }
            let premises: Vec<Tm> = p.premises.iter().map(|(_, q)| q.clone()).collect();
            if b.tried.get(&premises) == Some(&b.facts.len()) {
                b.pending.push(p);
                continue;
            }
            match p.with(|q| self.quick(b, q)) {
                Some((h, q)) => {
                    any = true;
                    self.fact_at_ifs(b, h, q);
                }
                None => {
                    b.tried.insert(premises, b.facts.len());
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
        for i in 0..n {
            for (call, body, e) in &equations {
                let (h, p) = &b.facts[i];
                if p == call {
                    let h = along(h, call, body, e);
                    self.bind(b, h, body.clone());
                }
            }
            let mut conditions = vec![];
            ifs(&b.facts[i].1, &mut conditions);
            if !conditions.is_empty() {
                let (h, p) = b.facts[i].clone();
                let (h, q) = self.decide_ifs(b, h, p);
                if q != b.facts[i].1 {
                    self.bind(b, h, q);
                }
            }
            if let Some(d) = opens_to(&b.facts[i].1).cloned()
                && let Some((value, h)) = self.condition(b, &d)
            {
                self.bind(b, h, is(&d, value));
            }
        }
        b.facts.len() > n
    }

    /// Equalities between calls of one function whose arguments are equal
    /// numbers: `f x = f y`, or `P y` from `P x` for propositions.
    fn congruences(&mut self, b: &mut Branch, goal: &Tm) -> bool {
        let n = b.facts.len();
        let mut ground = vec![];
        for (call, _) in self.ground(b, goal) {
            let sort = self.sort(b, &call);
            ground.push((call, sort));
        }
        // a literal counts where a call reads it
        let literal = |t: &Tm| {
            let sort = self.sorts.get(t);
            sort == Some(&Sort::Literal)
        };
        let mut read = HashSet::<&Tm, BuildHasherDefault<FastHasher>>::default();
        let mut next: Vec<&Tm> = vec![];
        for (call, sort) in &ground {
            if *sort != Sort::Literal {
                next.extend(arguments(call));
            }
        }
        while let Some(t) = next.pop() {
            if literal(t) && read.insert(t) {
                next.extend(arguments(t));
            }
        }
        let keep: Vec<bool> = ground
            .iter()
            .map(|(t, sort)| *sort != Sort::Literal || read.contains(&**t))
            .collect();
        let mut keep = keep.into_iter();
        ground.retain(|_| keep.next() == Some(true));
        for i in 0..ground.len() {
            for j in i + 1..ground.len() {
                let ((x, sort), (y, _)) = (&ground[i], &ground[j]);
                if head(x) != head(y) {
                    continue;
                }
                let (xs, ys) = (arguments(x), arguments(y));
                let (logic, f) = (&mut self.host.logic, head(x).0);
                let named = matches!(f, Tm::Const { .. });
                let differ: Vec<usize> = (0..xs.len())
                    .filter(|&i| !logic.alike(xs[i], ys[i]) && !(named && logic.is_proof(f, i)))
                    .collect();
                let mut equal = vec![];
                for &i in &differ {
                    match self.equal(b, xs[i], ys[i]) {
                        Some(h) => equal.push((i, h)),
                        None => break,
                    }
                }
                if !equal.is_empty() && equal.len() == differ.len() {
                    self.congruent(b, *sort, x, y, &equal);
                }
            }
        }
        b.facts.len() > n
    }

    /// The calls that an equation rewrites in an argument, at its other side:
    /// `f(g(x)) = f(y)` from `g(x) = y`, and `f(g(x).a) = f(b)` from
    /// `g(x) = S { a: b }`. Not for numbers, which [`Self::congruences`]
    /// compares by `linear`.
    fn rewrites(&mut self, b: &mut Branch, goal: &Tm, equations: &[Equation]) -> bool {
        let n = b.facts.len();
        for (call, _) in self.ground(b, goal) {
            let call = &*call;
            for e in equations {
                if !in_parts(call, &e.left) || !b.made.insert(Made::rewrite(call, e)) {
                    continue;
                }
                let Some((ty, 1)) = self.host.logic.type_of(&b.l, call) else {
                    continue;
                };
                let Some(r) = self.host.logic.rewrite(&b.l, call, e) else {
                    continue;
                };
                let refl = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), call.clone()]);
                let p = eq(ty.clone(), call.clone(), r.result.clone());
                let r = r.map(|t| eq(shift(&ty, 2), shift(call, 2), t));
                self.bind(b, r.forward(e, refl), p);
            }
        }
        b.facts.len() > n
    }

    /// The facts that hold a `match` on the left side of an equation, at its
    /// other side.
    fn matches_read(&mut self, b: &mut Branch, equations: &[Equation]) -> bool {
        let n = b.facts.len();
        for i in 0..n {
            let mut on = vec![];
            matched(&b.facts[i].1, &mut on);
            let on: Vec<Tm> = on.into_iter().cloned().collect();
            for e in equations.iter().filter(|e| on.contains(&e.left)) {
                let (proof, p) = b.facts[i].clone();
                if !b.made.insert(Made::rewrite(&p, e)) {
                    continue;
                }
                let Some(r) = self.host.logic.rewrite(&b.l, &p, e) else {
                    continue;
                };
                let p = r.result.clone();
                self.bind(b, r.forward(e, proof), p);
            }
        }
        b.facts.len() > n
    }

    /// A proof of `goal` at what every equation between data makes of it,
    /// each used from left to right. None if they change nothing, or go on
    /// too long to end.
    fn rewritten(&mut self, b: &Branch, goal: &Tm, depth: u32) -> Option<Option<Tm>> {
        let equations = data_equations(b);
        let mut at = goal.clone();
        let mut steps = vec![];
        let logic = &mut self.host.logic;
        let mut next = |t: &Tm| {
            let mut all = equations.iter().filter(|e| occurs(&e.left, t));
            all.find_map(|e| Some((e, logic.rewrite(&b.l, t, e)?)))
        };
        while let Some((e, r)) = next(&at) {
            if b.replaced + steps.len() == ROUNDS {
                return None;
            }
            at = r.result.clone();
            steps.push((e, r));
        }
        if steps.is_empty() {
            return None;
        }
        let mut inner = b.inner();
        inner.replaced += steps.len();
        let back = |mut proof: Tm| {
            for (e, r) in steps.into_iter().rev() {
                proof = r.back(e, proof);
            }
            proof
        };
        Some(self.prove(inner, &at, depth).map(back))
    }

    /// A proof that the numbers `x` and `y` are equal.
    fn equal(&mut self, b: &mut Branch, x: &Tm, y: &Tm) -> Option<Tm> {
        if matches!((x, y), (Tm::Nat { .. }, Tm::Nat { .. })) {
            return None;
        }
        // `known` does not compare types
        let p = eq(konst("Nat"), x.clone(), y.clone());
        if let Some(h) = self.known(b, &p)
            && self.number(b, x)
        {
            return Some(h);
        }
        let key = (x.clone(), y.clone());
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

    fn sort(&mut self, b: &Branch, x: &Rc<Tm>) -> Sort {
        if let Some(sort) = self.sorts.get(x) {
            return *sort;
        }
        let made = |name: &str| {
            let of = name.rsplit_once('.').filter(|(_, member)| *member != "rec");
            of.is_some_and(|(ty, _)| self.host.logic.k.inductive(ty).is_some())
        };
        let sort = if matches!(head(x), (Tm::Const { name, .. }, _) if made(name)) {
            Sort::Literal
        } else if self.is_prop(b, x) {
            Sort::Prop
        } else {
            Sort::Value
        };
        self.sorts.insert(x.clone(), sort);
        sort
    }

    fn number(&mut self, b: &Branch, x: &Tm) -> bool {
        matches!(x, Tm::Nat { .. }) || self.host.logic.has_type(&b.l, x, &konst("Nat"))
    }

    /// `x = y`, or `y` from `x`, for two calls whose arguments differ where
    /// `equal` has proofs that they are equal numbers.
    fn congruent(&mut self, b: &mut Branch, sort: Sort, x: &Tm, y: &Tm, equal: &[(usize, Tm)]) {
        let nat = konst("Nat");
        let (xs, ys) = (arguments(x), arguments(y));
        // what is stated of `y`, and the motive's start: `P x` itself, or
        // `f x = f x`
        let (ty, mut proof) = if sort == Sort::Prop {
            match (self.known(b, x), self.known(b, y)) {
                (Some(h), None) => (None, h),
                (None, Some(_)) => {
                    // the other way round
                    let flip = |(i, h): &(usize, Tm)| (*i, symm(&nat, xs[*i], ys[*i], h));
                    let equal: Vec<_> = equal.iter().map(flip).collect();
                    return self.congruent(b, sort, y, x, &equal);
                }
                _ => return,
            }
        } else {
            let Some((ty, 1)) = self.host.logic.type_of(&b.l, x) else {
                return;
            };
            let refl = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), x.clone()]);
            (Some(ty), refl)
        };
        let states = |t: Tm, by: u32| match &ty {
            Some(ty) => eq(shift(ty, by), shift(x, by), t),
            None => t,
        };
        let (f, mut at) = (head(x).0, x.clone());
        for (i, h) in equal {
            let e = Equation {
                ty: nat.clone(),
                left: xs[*i].clone(),
                right: ys[*i].clone(),
                proof: h.clone(),
            };
            let call = (f, &*arguments(&at));
            let Some(r) = self.host.logic.rewrite_argument(&b.l, call, *i, &e) else {
                return;
            };
            at = r.result.clone();
            proof = r.map(|t| states(t, 2)).forward(&e, proof);
        }
        self.bind(b, proof, states(y.clone(), 0));
    }

    // ---- the goal ----

    /// A proof of `goal` in the branch, closed under what it derives.
    fn prove(&mut self, mut b: Branch, goal: &Tm, depth: u32) -> Option<Tm> {
        b.goals += 1;
        if self.steps > STEPS || b.goals > GOALS {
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
        if let Some(fields) = self.fields(&b, goal) {
            return self.by_fields(&b, goal, fields, depth);
        }
        let outer = std::mem::take(&mut b.defs);
        if let Some(e) = self.replaces(&b, goal) {
            let back = self.substitute(&mut b, goal, &e)?;
            let p = self.prove(b, &back.result, depth)?;
            return binding::lets(e.backward(back, p), outer);
        }
        let proof = self.atomic(&mut b, goal, depth)?;
        let proof = binding::lets(proof, std::mem::take(&mut b.defs))?;
        binding::lets(proof, outer)
    }

    /// Where the sides of `goal` differ, and the types there, if both are
    /// values of one constructor.
    fn fields(&mut self, b: &Branch, goal: &Tm) -> Option<Vec<(usize, Tm)>> {
        let (ty, x, y) = data_equation(goal)?;
        let ((ctor, of), (Tm::Const { name: ty, .. }, _)) = (head(x), head(ty)) else {
            return None;
        };
        let logic = &mut self.host.logic;
        let ctors = logic.constructors(ty)?.each;
        let made = |c: &str| matches!(ctor, Tm::Const { name, .. } if name == c);
        if (ctor, of) != head(y) || !ctors.iter().any(|(c, _)| made(c)) {
            return None;
        }
        let mut out = vec![];
        for (i, (x, y)) in arguments(x).into_iter().zip(arguments(y)).enumerate() {
            if logic.alike(x, y) {
                continue;
            }
            let (ty, level) = logic.type_of(&b.l, x)?;
            let ty = beta_head(ty);
            if level != 1 || !logic.has_type(&b.l, y, &ty) {
                return None;
            }
            out.push((i, ty));
        }
        (!out.is_empty()).then_some(out)
    }

    /// `C(xs) === C(ys)` from the equations of the arguments that differ.
    fn by_fields(
        &mut self,
        b: &Branch,
        goal: &Tm,
        fields: Vec<(usize, Tm)>,
        depth: u32,
    ) -> Option<Tm> {
        let (ty, x, y) = data_equation(goal)?;
        let mut xs: Vec<Tm> = arguments(x).into_iter().cloned().collect();
        let ys = arguments(y);
        let mut proof = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), x.clone()]);
        for (i, of) in fields {
            let h = self.prove(
                b.clone(),
                &eq(of.clone(), xs[i].clone(), ys[i].clone()),
                depth,
            )?;
            let mut at: Vec<Tm> = xs.iter().map(|x| shift(x, 2)).collect();
            at[i] = Tm::Bound { i: 1 };
            let body = eq(shift(ty, 2), shift(x, 2), apps(head(x).0.clone(), at));
            proof = forward(&of, &xs[i], ys[i], &h, body, proof);
            xs[i] = ys[i].clone();
        }
        Some(proof)
    }

    /// The equation `p` between a struct literal and another value, with
    /// that value as the literal of its fields.
    fn literal(&mut self, b: &Branch, p: &Tm) -> Option<Literal> {
        let (ty, x, y) = data_equation(p)?;
        let (Tm::Const { name, .. }, _) = head(ty) else {
            return None;
        };
        let ctors = self.host.logic.constructors(name)?.each;
        let [(ctor, _)] = ctors.as_slice() else {
            return None;
        };
        let made = |t: &Tm| matches!(head(t).0, Tm::Const { name, .. } if name == ctor);
        let left = match (made(x), made(y)) {
            (false, true) => true,
            (true, false) => false,
            _ => return None,
        };
        let of: Vec<Tm> = arguments(ty).into_iter().cloned().collect();
        let make = apps(konst(ctor), of.clone());
        // the types of the fields, none a proof or named by another's type
        let mut fields = vec![];
        let mut rest = self.host.logic.type_of(&b.l, &make)?.0;
        while let Tm::Pi { domain, body } = rest {
            if !closed(&domain) || self.is_prop(b, &domain) {
                return None;
            }
            fields.push(*domain);
            rest = *body;
        }
        let under = |body: Tm| fields.iter().rev().fold(body, |t, ty| lam(ty.clone(), t));
        let read = |level: u32, motive: Tm, arm: Tm, t: Tm| {
            let rec = c::tree::c(&format!("{name}.rec"), &[level]);
            apps(rec, of.iter().cloned().chain([motive, under(arm), t]))
        };
        let count = fields.len() as u32;
        let literal = |t: &Tm| {
            let field = |(i, of): (usize, &Tm)| {
                let arm = Tm::Bound {
                    i: count - 1 - i as u32,
                };
                read(1, lam(ty.clone(), of.clone()), arm, t.clone())
            };
            apps(make.clone(), fields.iter().enumerate().map(field))
        };
        let side = if left { x } else { y };
        let at = Tm::Bound { i: 0 };
        let same = eq(ty.clone(), literal(&at), at);
        let own = apps(make.clone(), (0..count).rev().map(|i| Tm::Bound { i }));
        let refl = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), own]);
        let same = read(0, lam(ty.clone(), same), refl, side.clone());
        let written = literal(side);
        let with = |t: Tm, x: Tm, y: Tm| match left {
            true => eq(ty.clone(), t, y),
            false => eq(ty.clone(), x, t),
        };
        Some(Literal {
            states: with(written.clone(), x.clone(), y.clone()),
            body: with(Tm::Bound { i: 1 }, x.clone(), y.clone()),
            ty: ty.clone(),
            value: side.clone(),
            written,
            same,
        })
    }

    /// An equation `x === t` of a variable that `goal` or another fact
    /// still mentions.
    fn replaces(&mut self, b: &Branch, goal: &Tm) -> Option<Variable> {
        let st = &*self.host.logic.st;
        b.facts.iter().find_map(|(h, p)| {
            let e = Variable::of(h, p)?;
            let mentions = |t: &Tm| t.any_var(&|y| y == e.x);
            let others = b.facts.iter().any(|(_, q)| q != p && mentions(q));
            if !others && !mentions(goal) {
                return None;
            }
            // a proof about `x`, or a value of a type that names it, stays
            // where it is used
            let typed = |a: &c::LogicalTy| prop_of(st, a).is_some_and(|a| mentions(&a));
            let bound: Vec<&str> =
                b.l.iter()
                    .filter(|(_, a)| typed(a))
                    .map(|(y, _)| &**y)
                    .collect();
            let fixed = |t: &Tm| t.any_var(&|y| bound.contains(&y));
            let fixed = fixed(goal) || b.facts.iter().any(|(_, q)| fixed(q));
            (!fixed).then_some(e)
        })
    }

    /// Replace the variable of `e` in every other fact of the branch and in
    /// `goal`. What was found of it before is found again.
    fn substitute(&mut self, b: &mut Branch, goal: &Tm, e: &Variable) -> Option<Replaced> {
        let mentions = |t: &Tm| t.any_var(&|y| y == e.x);
        let back = e.replace(goal)?;
        let facts = std::mem::take(&mut b.facts);
        b.calls = Calls::default();
        b.made.clear();
        b.tried.clear();
        b.unequal.clear();
        b.rules.retain(|rule| {
            let parts = rule.binders.iter().map(|(_, ty, _)| ty);
            !parts.chain([&rule.concl]).any(mentions)
        });
        let pending = std::mem::take(&mut b.pending);
        for p in pending {
            if !p
                .premises
                .iter()
                .map(|(_, q)| q)
                .chain([&p.concl])
                .any(mentions)
            {
                self.wait(b, p);
            }
        }
        let (same, changed): (Vec<_>, Vec<_>) = facts
            .into_iter()
            .partition(|(_, p)| *p == e.states || !mentions(p));
        for (h, p) in same {
            self.know(b, h, p);
        }
        // each of these is new to all the others
        for (h, p) in changed {
            let q = e.replace(&p)?;
            if !self.says_nothing(&q.result) {
                self.bind(b, e.forward(&q, h), q.result);
            }
        }
        Some(back)
    }

    /// `a === a`, or `p || q` where one side is.
    fn says_nothing(&mut self, p: &Tm) -> bool {
        match spine(p) {
            Some(("Eq", _, args)) if let &[_, x, y] = args.as_slice() => {
                self.host.logic.alike(x, y)
            }
            Some(("Or", _, args)) => args.iter().any(|q| self.says_nothing(q)),
            _ => false,
        }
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
                let r = self.host.logic.decide(&b.l, goal, &known)?;
                let p = self.prove(b.inner(), &r.result, depth)?;
                return Some(r.back(&known, p));
            }
            // a goal that opens is proved open, as far as is known; one that
            // opens to a `match` on a value not known yet waits for it
            let opens = |(c, body, _): &(Tm, Tm, Tm)| c == goal && !waits(body);
            if let Some((_, body, e)) = prop_equations(b).into_iter().rfind(opens) {
                let p = self.prove(b.inner(), &body, depth)?;
                return Some(back_along(goal, &body, &e, p));
            }
            any |= self.open_facts(b);
            any |= self.apply(b);
            let equations = data_equations(b);
            if !equations.is_empty() {
                any |= self.rewrites(b, goal, &equations);
                any |= self.matches_read(b, &equations);
            }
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
        if let Some(h) = self.arithmetic(b, &konst("False")) {
            return Some(ex_falso(goal, h));
        }
        // an equation of a variable found on the way
        if self.replaces(b, goal).is_some() {
            return self.prove(b.inner(), goal, depth);
        }
        if let Some(proof) = self.rewritten(b, goal, depth) {
            return proof;
        }
        if let Some(e) = self.literal(b, goal) {
            let p = self.prove(b.inner(), &e.states, depth)?;
            return Some(e.back(p));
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
        for (call, body, e) in prop_equations(b) {
            if call == *goal
                && let Some(h) = self.known(b, &body)
            {
                return Some(back_along(goal, &body, &e, h));
            }
        }
        self.quick(b, goal)
    }

    /// An implication whose premise is a definition to open or a `forall`:
    /// prove the premise in its own right, once, and go on with the conclusion. Those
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
            let opens = |q: &Tm| matches!(q, Tm::Pi { .. }) && !arithmetic(q) || is_call(q);
            if !p.premises.iter().any(|(_, q)| opens(q)) {
                continue;
            }
            let premises = p.premises.iter().map(|(_, q)| q.clone()).collect();
            if !b.made.insert(Made::Premises(premises)) {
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

    /// The condition to split on: an `if`'s, what a call opens to, or a
    /// comparison that an implication waits for.
    fn undecided(&mut self, b: &Branch, goal: &Tm) -> Option<Tm> {
        let mut all = vec![];
        ifs(goal, &mut all);
        for (_, p) in &b.facts {
            ifs(p, &mut all);
            all.extend(opens_to(p).cloned());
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
        Some(apps(
            konst("Or.elim"),
            parts.into_iter().chain([left, right]),
        ))
    }

    /// `goal` by cases on the condition `d`.
    fn split(&mut self, b: &Branch, goal: &Tm, d: &Tm, depth: u32) -> Option<Tm> {
        let no = self.case(b, goal, is(d, false), depth)?;
        let yes = self.case(b, goal, is(d, true), depth)?;
        Some(by_value(d, goal, no, yes))
    }
}

/// `x === t` for a variable `x`. A number or a `bool` only where `t` is a
/// variable too: `linear` and the facts about conditions use the others.
struct Variable {
    x: String,
    t: Tm,
    ty: Tm,
    /// Of `x === t`.
    proof: Tm,
    /// The fact that says so, which may be `t === x`.
    states: Tm,
}

/// A proposition with the variable replaced.
struct Replaced {
    result: Tm,
    /// The proposition as a function of the variable, for `forward`.
    body: Tm,
}

/// An equation of a struct with one side written as the literal of its
/// fields.
struct Literal {
    states: Tm,
    /// The equation as a function of that side.
    body: Tm,
    ty: Tm,
    value: Tm,
    written: Tm,
    /// `written === value`
    same: Tm,
}

impl Literal {
    fn back(self, p: Tm) -> Tm {
        forward(
            &self.ty,
            &self.written,
            &self.value,
            &self.same,
            self.body,
            p,
        )
    }

    fn ahead(&self, p: Tm) -> Tm {
        let same = symm(&self.ty, &self.written, &self.value, &self.same);
        let body = self.body.clone();
        forward(&self.ty, &self.value, &self.written, &same, body, p)
    }
}

impl Variable {
    /// What `proof : p` says of a variable.
    fn of(proof: &Tm, p: &Tm) -> Option<Self> {
        let ("Eq", [1], args) = spine(p)? else {
            return None;
        };
        let &[ty, a, b] = args.as_slice() else {
            return None;
        };
        let named = matches!((a, b), (Tm::Var { .. }, Tm::Var { .. }));
        let number = arithmetic(p) || *ty == c::tree::bool_ty();
        if *ty == (Tm::Sort { u: 0 }) || number && !named {
            return None;
        }
        let (x, t, proof) = match (a, b) {
            (Tm::Var { x }, t) if !occurs(a, t) => (x, t, proof.clone()),
            (t, Tm::Var { x }) if !occurs(b, t) => (x, t, symm(ty, a, b, proof)),
            _ => return None,
        };
        Some(Self {
            x: x.clone(),
            t: t.clone(),
            ty: ty.clone(),
            proof,
            states: p.clone(),
        })
    }

    fn replace(&self, p: &Tm) -> Option<Replaced> {
        let x = var(&self.x);
        Some(Replaced {
            result: instantiate(&abstract_term(p, &x, 0)?, &self.t),
            body: abstract_term(p, &x, 1)?,
        })
    }

    /// `result` from a proof of what it was made of.
    fn forward(&self, to: &Replaced, proof: Tm) -> Tm {
        let body = to.body.clone();
        forward(&self.ty, &var(&self.x), &self.t, &self.proof, body, proof)
    }

    /// What `from` was made of, from a proof of its `result`.
    fn backward(&self, from: Replaced, proof: Tm) -> Tm {
        let x = var(&self.x);
        let back = symm(&self.ty, &x, &self.t, &self.proof);
        forward(&self.ty, &self.t, &x, &back, from.body, proof)
    }
}

/// The equations between values that are not numbers in the facts, from a
/// variable, a call or a field to a term without it. A variable goes to what
/// it equals, as in [`Broad::substitute`], and a call or a field to a struct
/// or enum literal. A call that opens to a `match` on a value not known yet
/// stays as it is, and only the first of `x === y` and `y === x` counts.
fn data_equations(b: &Branch) -> Vec<Equation> {
    let is_var = |t: &Tm| matches!(t, Tm::Var { .. });
    let known_as = |t: &Tm| is_var(t) || is_value(t) || is_field(t) || is_call(t);
    let mut out: Vec<Equation> = vec![];
    for (h, p) in &b.facts {
        let Some((ty, mut x, mut y)) = data_equation(p) else {
            continue;
        };
        let known_as = |t: &Tm| known_as(t) && !is_literal(t, ty);
        let mut h = h.clone();
        if is_var(y) && !is_var(x) && !occurs(y, x) || known_as(y) && !known_as(x) {
            h = symm(ty, x, y, &h);
            (x, y) = (y, x);
        }
        if *ty != c::tree::bool_ty()
            && known_as(x)
            && !occurs(x, y)
            && !waits(y)
            && !out.iter().any(|e| e.left == *y && e.right == *x)
        {
            out.push(Equation {
                ty: ty.clone(),
                left: x.clone(),
                right: y.clone(),
                proof: h,
            });
        }
    }
    out
}

/// The type and the sides of an equation between values that are not
/// numbers.
fn data_equation(p: &Tm) -> Option<(&Tm, &Tm, &Tm)> {
    let ("Eq", [1], args) = spine(p)? else {
        return None;
    };
    let &[ty, x, y] = args.as_slice() else {
        return None;
    };
    let data = !arithmetic(p) && *ty != Tm::Sort { u: 0 };
    data.then_some((ty, x, y))
}

/// `x === y` from a few equations in the facts, each used either way.
fn chained(b: &Branch, ty: &Tm, x: &Tm, y: &Tm) -> Option<Tm> {
    let equations = b.facts.iter().filter_map(|(h, p)| {
        let (_, u, v) = data_equation(p).filter(|(of, _, _)| *of == ty)?;
        Some((h, u, v))
    });
    let equations: Vec<_> = equations.collect();
    // what equals `x`, and the proofs
    let refl = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), x.clone()]);
    let mut found = vec![(x, refl)];
    let mut next = 0;
    while next < found.len() && found.len() < CHAIN {
        let (t, proof) = found[next].clone();
        next += 1;
        for (h, u, v) in &equations {
            let (to, h) = if *u == t {
                (*v, (*h).clone())
            } else if *v == t {
                (*u, symm(ty, u, v, h))
            } else {
                continue;
            };
            if found.iter().any(|(t, _)| *t == to) {
                continue;
            }
            let body = eq(shift(ty, 2), shift(x, 2), Tm::Bound { i: 1 });
            let proof = forward(ty, t, to, &h, body, proof.clone());
            if to == y {
                return Some(proof);
            }
            found.push((to, proof));
        }
    }
    None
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

/// Whether `t` is a call the search matches on: of a function of the
/// program, or of one that a variable or a field holds. Not of one of the
/// logic or of arithmetic.
fn is_call(t: &Tm) -> bool {
    match head(t) {
        (Tm::Const { name, .. }, 1..) if name.ends_with(".rec") => of_field(t),
        (Tm::Const { .. }, 1..) => is_value(head(t).0),
        (Tm::Var { .. }, 1..) => true,
        _ => false,
    }
}

/// Whether `t` is a name of the program, such as `fn empty() -> T`.
fn is_value(t: &Tm) -> bool {
    matches!(t, Tm::Const { name, .. }
        if name.contains("::") && !name.ends_with(".rec") && !name.starts_with('$'))
}

/// Whether `t` calls what a field holds, as in `(s.f)(x)`.
fn of_field(mut t: &Tm) -> bool {
    while let Tm::App { f, .. } = t {
        t = f;
        if is_field(t) {
            return true;
        }
    }
    false
}

/// Whether `t` is written as a constructor of its type `ty`.
fn is_literal(t: &Tm, ty: &Tm) -> bool {
    let ((Tm::Const { name, .. }, _), (Tm::Const { name: ty, .. }, _)) = (head(t), head(ty)) else {
        return false;
    };
    let member = name.strip_prefix(ty.as_str());
    member.is_some_and(|m| m.starts_with('.') && m != ".rec")
}

/// Whether `t` reads a field, `s.f`: `S.rec(motive, |.., f, ..| f, s)`.
fn is_field(t: &Tm) -> bool {
    let Tm::App { f, .. } = t else {
        return false;
    };
    let Tm::App { f, a: arm } = &**f else {
        return false;
    };
    let mut arm = &**arm;
    let mut fields = 0;
    while let Tm::Lam { body, .. } = arm {
        arm = body;
        fields += 1;
    }
    matches!(arm, Tm::Bound { i } if *i < fields)
        && matches!(head(f), (Tm::Const { name, .. }, 1..) if name.ends_with(".rec"))
}

/// The calls in `t` that name no binder of `t`, outermost first. `t` itself
/// may be known to be `closed`. The proofs in it are not looked into: which
/// they are does not matter.
fn calls(logic: &mut Logic<'_, '_>, t: &Tm, closed: bool, f: &mut dyn FnMut(&Tm)) {
    let call = is_call(t);
    let closed = closed || (call && super::term::closed(t));
    if call && closed {
        f(t);
    }
    match t {
        Tm::App { .. } => {
            let (of, args) = (head(t).0, arguments(t));
            if !matches!(of, Tm::Const { .. }) {
                calls(logic, of, closed, f);
            }
            for (i, a) in args.into_iter().enumerate() {
                if !matches!(of, Tm::Const { .. }) || !logic.is_proof(of, i) {
                    calls(logic, a, closed, f);
                }
            }
        }
        Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
            calls(logic, domain, closed, f);
            calls(logic, body, false, f);
        }
        Tm::IsBool { t, .. } => calls(logic, t, closed, f),
        _ => {}
    }
}

fn arguments(mut t: &Tm) -> Vec<&Tm> {
    let mut out = vec![];
    while let Tm::App { f, a } = t {
        out.push(&**a);
        t = f;
    }
    out.reverse();
    out
}

/// Whether `x` stands in `t` outside the arguments of another call.
fn shows(t: &Tm, x: &Tm) -> bool {
    t == x || !is_call(t) && in_parts(t, x)
}

/// Whether `x` is what `t` applies, or stands in an argument outside those
/// of another call.
fn in_parts(t: &Tm, x: &Tm) -> bool {
    match t {
        Tm::App { f, a } => **f == *x || shows(a, x) || in_parts(f, x),
        _ => false,
    }
}

/// The choices of calls among `all` that together name each of `vars`: at
/// every step one of those with the most variables still missing.
fn together(vars: &[&str], all: &[Tm]) -> Vec<Vec<Tm>> {
    fn choose(missing: &[&str], all: &[Tm], chosen: &mut Vec<Tm>, out: &mut Vec<Vec<Tm>>) {
        if missing.is_empty() {
            let same = |other: &Vec<Tm>| chosen.iter().all(|t| other.contains(t));
            if !out.iter().any(same) {
                out.push(chosen.clone());
            }
            return;
        }
        let names = |t: &Tm| missing.iter().filter(|x| t.any_var(&|y| y == **x)).count();
        let most = all.iter().map(names).max().unwrap_or(0);
        for t in all.iter().filter(|t| most > 0 && names(t) == most) {
            if out.len() == CHOICES {
                return;
            }
            let rest = missing.iter().filter(|x| !t.any_var(&|y| y == **x));
            chosen.push(t.clone());
            choose(&rest.copied().collect::<Vec<_>>(), all, chosen, out);
            chosen.pop();
        }
    }
    let mut out = vec![];
    choose(vars, all, &mut vec![], &mut out);
    out
}

/// What the `match`es of `t` that no arm is taken of yet are applied to.
fn matched<'t>(t: &'t Tm, out: &mut Vec<&'t Tm>) {
    if waits(t) {
        out.extend(arguments(t));
    }
    match t {
        Tm::App { f, a } => {
            matched(f, out);
            matched(a, out);
        }
        Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
            matched(domain, out);
            matched(body, out);
        }
        Tm::IsBool { t, .. } => matched(t, out),
        _ => {}
    }
}

/// Whether `t` is a `match` that no arm is taken of yet.
fn waits(t: &Tm) -> bool {
    spine(t).is_some_and(|(h, _, _)| h.ends_with(".rec"))
        && conditional(t).is_none()
        && !is_field(t)
        && !of_field(t)
}

fn is_boolean(t: &Tm) -> bool {
    *t == boolean(true) || *t == boolean(false)
}

/// The comparison that a call opens to, by an equation `call === a < b`.
fn opens_to(p: &Tm) -> Option<&Tm> {
    let (_, _, d) = data_equation(p)?;
    compared(d).is_some().then_some(d)
}

/// Whether `p` says that something is not itself.
fn never(p: &Tm) -> bool {
    let Tm::Pi { domain, body } = p else {
        return false;
    };
    **body == konst("False")
        && matches!(spine(domain), Some(("Eq", _, args)) if args.len() == 3 && args[1] == args[2])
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
