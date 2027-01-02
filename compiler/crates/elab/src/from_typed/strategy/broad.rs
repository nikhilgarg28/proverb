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

use std::rc::Rc;

use proverb_core::chapter13 as c;
use proverb_core::chapter13::snaps::{Eliminator, eliminates};
use proverb_core::chapter13::terms::{Terms, TmIds, View, any_var, instantiate, mk};
use proverb_store::fx::FxMap;
use proverb_store::terms::Store;

use super::super::deciders::{self, Decider};
use super::super::decision::Decision;
use super::super::decisions;
use super::super::linear::prove as linear;
use super::super::search::{constructors_differ, injections_of, prop, prop_of};
use super::super::term::{
    Along, At, Tm, abstract_term, after, args_of, arity, beta_head, bind_var, bool_eq, bool_value,
    each, eq_at, equation, head, head_const, is_const, is_elimination, konst, negation, occurs, pi,
    plain_parts, spine, tm,
};
use super::fields::types_of_pairs;
use super::run::{Machine, R};
use super::term::{Binder, Context, Logic, apps, arguments, closed, conditional, replaced, within};
use super::{Defines, Equation, Fact, Gives, GoalId, Host, condition};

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
struct Rule {
    proof: Tm,
    binders: Vec<Binder>,
    concl: Tm,
    /// The patterns whose match gives every variable a value, together.
    triggers: Vec<Vec<Tm>>,
}

/// An instance with premises not proved yet, each a variable of `proof` and
/// `concl` until it is.
struct Pending {
    proof: Tm,
    premises: Vec<(Tm, Tm)>,
    concl: Tm,
    /// How many instances with open premises led to this one.
    age: usize,
}

/// What a branch does once.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Made {
    /// Opening this call.
    Open(Tm),
    /// This rule at these values.
    Instance(usize, Vec<(Tm, Tm)>),
    /// In this term, replacing the left side by the right.
    Rewrite { of: Tm, left: Tm, right: Tm },
    /// Proving these premises in their own right.
    Premises(Vec<Tm>),
}

impl Made {
    /// Replacing, in `of`, the left side of `e` by its right.
    fn rewrite(of: Tm, e: &Equation) -> Self {
        let (left, right) = (e.left, e.right);
        Self::Rewrite { of, left, right }
    }
}

/// Ground calls in the order they were met, each with an age: how many
/// instances with open premises led to it. One in a fact has age 0.
#[derive(Clone, Default)]
struct Calls {
    all: Vec<(Tm, usize)>,
    at: FxMap<Tm, usize>,
}

impl Calls {
    fn add(&mut self, calls: &[Tm], age: usize) {
        for call in calls {
            match self.at.get(call) {
                Some(&i) => self.all[i].1 = self.all[i].1.min(age),
                None => {
                    self.at.insert(*call, self.all.len());
                    self.all.push((*call, age));
                }
            }
        }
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
    rules: Vec<Rc<Rule>>,
    pending: Vec<Rc<Pending>>,
    /// Ground facts, the newest last, and each as [`Logic::written`].
    facts: Vec<Fact>,
    written: Vec<Tm>,
    /// The ground calls in the facts, and in the instances with open
    /// premises.
    calls: Calls,
    /// What was tried and needs no second try.
    made: FxMap<Made, ()>,
    /// The facts derived in this branch since its last split, for the
    /// `let`s around its proof.
    defs: Vec<(String, Tm, Tm)>,
    /// One spelling of each call that holds a proof, by how it is written:
    /// two mentions of `xs[i]` hold different proofs that `i` is in range,
    /// and `linear` would read them as two numbers.
    spellings: FxMap<Tm, Tm>,
    /// Pairs of terms found not equal from this many comparisons.
    unequal: FxMap<(Tm, Tm), usize>,
    /// Comparisons among the facts.
    comparisons: usize,
    /// Whether this is the proof of a premise.
    nested: bool,
    /// A case or proof premise introduced after the hole.
    introduced: bool,
    /// Whether the round of guessed instances was made.
    guessed: bool,
    /// How many goals led here.
    goals: usize,
    /// How many times equations were used in them.
    replaced: usize,
    /// Premises tried at this many facts.
    tried: FxMap<Vec<Tm>, usize>,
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
    /// The locals that stand for a value, with that value. The proofs among
    /// them are left out, since which proof it is does not matter.
    named: FxMap<Tm, Tm>,
    /// Whether [`Self::spelled`] may change a term.
    spells: FxMap<Tm, bool>,
    /// [`Self::calls`] of each term asked for.
    calls: FxMap<Tm, Rc<[Tm]>>,
    /// [`Self::reads`] of each term asked for.
    reads: FxMap<Tm, Rc<[Tm]>>,
    ifs: FxMap<Tm, Rc<[Tm]>>,
    /// [`Self::decides`] of each term asked for.
    deciders: FxMap<Tm, Option<(Decider, Tm)>>,
    /// [`Self::decision`] of each term and value asked for.
    decisions: FxMap<(Tm, bool), Option<Decision>>,
    matched: FxMap<Tm, Rc<[Tm]>>,
    /// What each call compared by [`Self::congruences`] is.
    sorts: FxMap<Tm, Sort>,
    steps: usize,
    initial_branch: Option<Branch>,
    initially_absurd: Option<bool>,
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
        let want = self.goals[goal.0].want;
        let mut opens = vec![];
        let mut values = vec![];
        let mut lemmas = vec![];
        for n in names {
            match &*self.gives(*n)? {
                // a value, `fn empty() -> T`, is opened wherever it stands
                gives @ Gives::Definition(of, _) if of.arity == 0 => {
                    values.extend(gives.defines().map(|of| (*n, of.path)));
                }
                Gives::Definition(..) => opens.push(*n),
                Gives::Lemma(rule) => {
                    let start = lemmas.len();
                    let st = &*self.logic.st;
                    if let Some((name, head, us)) = rule.polymorphic_head(st) {
                        let mut instances = vec![];
                        let mut seen = FxMap::default();
                        for root in
                            std::iter::once(want).chain(l.iter().filter_map(|(_, p)| prop_of(p)))
                        {
                            super::super::term::any_part(st, root, &mut seen, &mut |t| {
                                if matches!(st.tm_view(t), View::Const { .. })
                                    && let Some((target, vs, _)) = spine(st, t)
                                    && target == head
                                    && vs.len() == us.len()
                                    && !instances.contains(&vs)
                                {
                                    instances.push(vs);
                                }
                                false
                            });
                        }
                        let name = name.to_owned();
                        for vs in instances {
                            let lemma = mk::c(self.logic.st, &name, &vs);
                            if let Some(says) = self.logic.declared(lemma) {
                                lemmas.push((says, lemma));
                            }
                        }
                    }
                    if start == lemmas.len() {
                        lemmas.push((rule.says, rule.lemma));
                    }
                }
            }
        }
        let mut broad = Broad {
            host: self,
            opens,
            named: FxMap::default(),
            spells: FxMap::default(),
            calls: FxMap::default(),
            reads: FxMap::default(),
            ifs: FxMap::default(),
            deciders: FxMap::default(),
            decisions: FxMap::default(),
            matched: FxMap::default(),
            sorts: FxMap::default(),
            steps: 0,
            initial_branch: None,
            initially_absurd: None,
        };
        let mut b = broad.branch(l, goal);
        for (says, lemma) in lemmas {
            broad.learn(&mut b, lemma, says);
        }
        for (name, value) in values {
            broad.open_call(&mut b, name, value);
        }
        broad.initial_branch = Some(b.clone());
        let proof = broad.prove(b, want, DEPTH);
        let steps = broad.steps as u64;
        m.charge(steps * STEP)?;
        Ok(proof)
    }
}

impl<'a, 'p> Broad<'_, 'a, 'p> {
    fn logic(&mut self) -> &mut Logic<'a, 'p> {
        &mut self.host.logic
    }

    fn st(&mut self) -> &mut Store {
        self.host.logic.st
    }

    /// A new local.
    fn local(&mut self) -> (String, Tm) {
        let x = self.host.fresh();
        let var = mk::var(self.st(), &x);
        (x, var)
    }

    fn is_prop(&mut self, b: &Branch, p: Tm) -> bool {
        self.host.logic.is_prop(&b.l, p)
    }

    /// The branch that knows the facts of `goal`.
    fn branch(&mut self, l: Context, goal: GoalId) -> Branch {
        for (x, a) in &l {
            let c::LogicalTy::Defined { r#type, value } = a else {
                continue;
            };
            if prop_of(r#type).is_none_or(|p| !self.logic().is_prop(&l, p)) {
                let value = self.logic().settle(*value);
                let x = mk::var(self.st(), x);
                self.named.insert(x, value);
            }
        }
        let mut b = Branch {
            l,
            ..Branch::default()
        };
        for fact in self.host.facts_of(goal) {
            self.learn(&mut b, fact.proof, fact.says);
        }
        // what `linear` reads, in one spelling
        for i in 0..b.l.len() {
            let x = mk::var(self.st(), &b.l[i].0);
            if let Some(p) = prop_of(&b.l[i].1)
                && b.facts.iter().any(|f| f.proof == x)
            {
                let p = self.spelled(&mut b, p);
                b.l[i].1 = prop(p);
            }
        }
        b
    }

    /// `t` with each call that holds a proof spelled as the branch first did,
    /// and each local that stands for a value replaced by it, so that `xs`
    /// after `let xs = f(y)` and `f(y)` are one term. The spellings convert,
    /// by proof irrelevance and by definition.
    fn spelled(&mut self, b: &mut Branch, t: Tm) -> Tm {
        self.spelled_in(&mut b.spellings, t, &mut FxMap::default())
    }

    fn spelled_in(&mut self, spellings: &mut FxMap<Tm, Tm>, t: Tm, done: &mut FxMap<Tm, Tm>) -> Tm {
        if !self.spells(t) {
            return t;
        }
        if let Some(u) = done.get(&t) {
            return *u;
        }
        let u = match self.st().tm_view(t) {
            View::Var { .. } => match self.named.get(&t) {
                Some(&d) => self.spelled_in(spellings, d, done),
                None => t,
            },
            View::App { f, args } => {
                let args = self.st().args_items(args);
                let (mut u, mut given) = (self.spelled_in(spellings, f, done), TmIds::new());
                for (i, a) in args.into_iter().enumerate() {
                    if !self.logic().is_proof(f, i) {
                        given.push(self.spelled_in(spellings, a, done));
                        continue;
                    }
                    // what the call is up to here may be a call elsewhere
                    given.push(a);
                    u = apps(self.st(), u, &std::mem::take(&mut given));
                    if closed(self.st(), u) {
                        let written = self.logic().written(u);
                        u = *spellings.entry(written).or_insert(u);
                    }
                }
                apps(self.st(), u, &given)
            }
            View::IsBool { t, value } => {
                let t = self.spelled_in(spellings, t, done);
                mk::is_bool(self.st(), t, value)
            }
            View::Lam { domain, body } => {
                let domain = self.spelled_in(spellings, domain, done);
                let body = self.spelled_in(spellings, body, done);
                mk::lam(self.st(), domain, body)
            }
            View::Pi { domain, body } => {
                let domain = self.spelled_in(spellings, domain, done);
                let body = self.spelled_in(spellings, body, done);
                mk::pi(self.st(), domain, body)
            }
            _ => t,
        };
        done.insert(t, u);
        u
    }

    /// Whether `t` has a call that holds a proof, or a local that stands for
    /// a value.
    fn spells(&mut self, t: Tm) -> bool {
        if let Some(known) = self.spells.get(&t) {
            return *known;
        }
        let found = match self.st().tm_view(t) {
            View::Var { .. } => self.named.contains_key(&t),
            View::App { f, args } => {
                let args = self.st().args_items(args);
                self.logic().holds_proof(t)
                    || self.spells(f)
                    || args.into_iter().any(|a| self.spells(a))
            }
            View::IsBool { t, .. } => self.spells(t),
            View::Lam { domain, body } | View::Pi { domain, body } => {
                self.spells(domain) || self.spells(body)
            }
            _ => false,
        };
        self.spells.insert(t, found);
        found
    }

    /// The calls in `t` that name no binder of `t`, each once, outermost
    /// first. The proofs in it are not looked into: which they are does not
    /// matter.
    fn calls(&mut self, t: Tm) -> Rc<[Tm]> {
        if let Some(known) = self.calls.get(&t) {
            return known.clone();
        }
        let mut out = vec![];
        self.each_value(t, &mut FxMap::default(), &mut |st, t| {
            if is_call(st, t) && closed(st, t) {
                out.push(t);
            }
            false
        });
        let out: Rc<[Tm]> = out.into();
        self.calls.insert(t, out.clone());
        out
    }

    /// The fields that `t` reads and that name no binder of `t`, each once:
    /// `s.a.b`, but not the `s.a` in it. Like [`Self::calls`], it passes the
    /// proofs over.
    fn reads(&mut self, t: Tm) -> Rc<[Tm]> {
        if let Some(known) = self.reads.get(&t) {
            return known.clone();
        }
        let mut out = vec![];
        self.each_value(t, &mut FxMap::default(), &mut |st, t| {
            let read = is_field(st, t) && closed(st, t);
            if read {
                out.push(t);
            }
            read
        });
        let out: Rc<[Tm]> = out.into();
        self.reads.insert(t, out.clone());
        out
    }

    /// Calls `f` on `t` and the terms in it outside proofs, each once and
    /// before its own parts. The parts of one that `f` accepts are passed
    /// over.
    fn each_value(
        &mut self,
        t: Tm,
        seen: &mut FxMap<Tm, ()>,
        f: &mut dyn FnMut(&Store, Tm) -> bool,
    ) {
        if seen.insert(t, ()).is_some() || f(self.st(), t) {
            return;
        }
        match self.st().tm_view(t) {
            View::App { .. } => {
                let (of, args) = mk::spine(self.st(), t);
                self.each_value(of, seen, f);
                let types = types_of_pairs(self.st(), of);
                for (i, a) in args.into_iter().enumerate().skip(types) {
                    if !self.logic().is_proof(of, i) {
                        self.each_value(a, seen, f);
                    }
                }
            }
            View::Lam { domain, body } | View::Pi { domain, body } => {
                self.each_value(domain, seen, f);
                self.each_value(body, seen, f);
            }
            View::IsBool { t, .. } => self.each_value(t, seen, f),
            _ => {}
        }
    }

    // ---- facts ----

    fn know(&mut self, b: &mut Branch, proof: Tm, says: Tm) {
        b.calls.add(&self.calls(says), 0);
        b.facts.push(Fact { says, proof });
        b.written.push(self.logic().written(says));
    }

    fn wait(&mut self, b: &mut Branch, p: Rc<Pending>) {
        for (_, q) in &p.premises {
            b.calls.add(&self.calls(*q), p.age);
        }
        b.calls.add(&self.calls(p.concl), p.age);
        b.pending.push(p);
    }

    /// The ground calls in the goal, and then in what the branch knows.
    fn ground(&mut self, b: &Branch, goal: Tm) -> Vec<(Tm, usize)> {
        let mut out: Vec<(Tm, usize)> = self.calls(goal).iter().map(|t| (*t, 0)).collect();
        let in_goal = out.len();
        for (t, age) in &b.calls.all {
            if !out[..in_goal].iter().any(|(u, _)| u == t) {
                out.push((*t, *age));
            }
        }
        out
    }

    fn known(&mut self, b: &Branch, p: Tm) -> Option<Tm> {
        let p = self.logic().written(p);
        let i = b.written.iter().rposition(|q| *q == p)?;
        Some(b.facts[i].proof)
    }

    /// Whether `t = value` is known.
    fn known_is(&mut self, b: &Branch, t: Tm, value: bool) -> Option<Tm> {
        let p = bool_eq(self.st(), t, value);
        self.known(b, p)
    }

    /// Add the fact `proof : p` and what it says at once.
    fn learn(&mut self, b: &mut Branch, proof: Tm, p: Tm) {
        // an induction hypothesis is stated by its motive
        let p = self.logic().settle(p);
        let p = self.spelled(b, p);
        if b.facts.len() > FACTS || self.steps > STEPS || self.known(b, p).is_some() {
            return;
        }
        self.steps += 1;
        b.comparisons += usize::from(arithmetic(self.st(), p));
        match self.st().tm_view(p) {
            View::IsBool { t, value } => {
                let p = bool_eq(self.st(), t, value);
                return self.learn(b, proof, p);
            }
            View::Pi { domain, body } => {
                self.know(b, proof, p);
                // a negated comparison is a fact for `linear`
                if is_const(self.st(), body, "False") && arithmetic(self.st(), domain) {
                    return;
                }
                if !self.is_prop(b, domain) {
                    return self.quantified(b, proof, p);
                }
                let (_, x) = self.local();
                let st = self.st();
                let p = Pending {
                    proof: mk::app(st, proof, x),
                    concl: instantiate(st, body, x),
                    premises: vec![(x, domain)],
                    age: 0,
                };
                return self.wait(b, Rc::new(p));
            }
            _ => {}
        }
        if let Some([x, y]) = args_of(self.st(), p, "And") {
            for (side, q) in [("And.left", x), ("And.right", y)] {
                let half = konst(self.st(), side);
                let half = apps(self.st(), half, &[x, y, proof]);
                self.learn(b, half, q);
            }
            return self.know(b, proof, p);
        }
        self.know(b, proof, p);
        if let Some((d, value)) = decided(self.st(), p) {
            // what decides a proposition is the proposition
            for (h, q) in self.says(d, value, proof) {
                self.learn(b, h, q);
                if arithmetic(self.st(), q) {
                    return;
                }
            }
            // the other value, by a fact or by what `d` is
            let other = bool_eq(self.st(), d, !value);
            if let Some(h) = self.quick(b, other) {
                let ne = ["Bool.eq_true.ne", "Bool.eq_false.ne"][usize::from(value)];
                let ne = konst(self.st(), ne);
                let (absurd, no) = (apps(self.st(), ne, &[d, h, proof]), falsehood(self.st()));
                return self.learn(b, absurd, no);
            }
        }
        self.values(b, proof, p);
    }

    /// What the equation `proof : p` between data says at once: of the
    /// fields, where both sides are one constructor, and that it can't be,
    /// where they are two. Its right side is also compared with what else
    /// its left side equals, and a term with no literal of its own gets that
    /// of a term it equals. `x === f(x)`, which can't replace `x`, is read
    /// from right to left, and `x === S { a: x.a + 1, .. }` as the equations
    /// of its fields.
    fn values(&mut self, b: &mut Branch, proof: Tm, p: Tm) {
        let Some((at, x, y)) = data_equation(self.st(), p) else {
            return;
        };
        if self.own_fields(b, proof, p) {
            return;
        }
        let (ty, along) = (at.ty, at.along(x, y, proof));
        if occurs(self.st(), x, y) {
            let (turned, says) = (along.back(self.st()).h, at.eq(self.st(), y, x));
            return self.learn(b, turned, says);
        }
        let mut said = vec![(proof, p)];
        let mut passed = vec![];
        for Fact { says, proof: h } in &b.facts {
            let st = &mut *self.host.logic.st;
            let Some((_, u, z)) = data_equation(st, *says) else {
                continue;
            };
            if u == x && z != y {
                // `y === z` from `x === y` and `x === z`
                let value = mk::bound(st, 1);
                let body = at.eq(st, value, z);
                said.push((along.forward(st, body, *h), at.eq(st, y, z)));
            } else if u == y && is_literal(st, z, ty) {
                passed.push(((x, y, proof), (z, *h)));
            } else if z == x && is_literal(st, y, ty) {
                passed.push(((u, x, *h), (y, proof)));
            }
        }
        for ((x, y, by), (z, h)) in passed {
            if self.has_literal(b, x, ty) {
                continue;
            }
            let st = self.st();
            let value = mk::bound(st, 1);
            let body = at.eq(st, x, value);
            let proof = at.along(y, z, h).forward(st, body, by);
            let says = at.eq(st, x, z);
            self.bind(b, proof, says);
        }
        if is_const(self.st(), ty, "Bool") {
            // what a call opens to has the value of the call
            for (h, q) in said.into_iter().skip(1) {
                let st = self.st();
                let Some((_, y, z)) = data_equation(st, q) else {
                    continue;
                };
                if bool_value(st, y).is_some() {
                    let turned = at.along(y, z, h).back(st).h;
                    let says = at.eq(st, z, y);
                    self.bind(b, turned, says);
                } else if bool_value(st, z).is_some() {
                    self.bind(b, h, q);
                }
            }
            return;
        }
        for (h, q) in said.iter().skip(1) {
            self.own_fields(b, *h, *q);
        }
        let logic = &mut self.host.logic;
        said.retain(|(_, q)| {
            let sides = data_equation(logic.st, *q);
            sides.is_some_and(|(at, x, y)| ![x, y].iter().any(|t| stays(logic.st, *t, at.ty)))
        });
        let absurd = falsehood(logic.st);
        if let Some(h) = constructors_differ(logic.k, logic.st, &b.l, absurd, &said) {
            return self.learn(b, h, absurd);
        }
        // bound, so that `linear` reads those between numbers
        for (h, q) in injections_of(logic.k, logic.st, &b.l, &said) {
            self.bind(b, h, q);
        }
    }

    /// Is some literal of the type `ty` known to equal `x`?
    fn has_literal(&mut self, b: &Branch, x: Tm, ty: Tm) -> bool {
        let st = self.st();
        b.facts.iter().any(|f| {
            data_equation(st, f.says).is_some_and(|(_, u, z)| u == x && is_literal(st, z, ty))
        })
    }

    /// Learn `x === S { a: x.a + 1, .. }`, proved by `proof`, with `x` as
    /// the literal of its fields: is `p` such an equation?
    fn own_fields(&mut self, b: &mut Branch, proof: Tm, p: Tm) -> bool {
        let Some((_, x, y)) = data_equation(self.st(), p) else {
            return false;
        };
        if !occurs(self.st(), x, y) && !occurs(self.st(), y, x) {
            return false;
        }
        let Some(e) = self.literal(b, p) else {
            return false;
        };
        let proof = e.ahead(self.st(), proof);
        self.learn(b, proof, e.states);
        true
    }

    /// Bind `proof : p` to a name first, for a proof used many times and for
    /// `linear`, which reads what is bound.
    fn bind(&mut self, b: &mut Branch, proof: Tm, p: Tm) {
        let p = self.spelled(b, p);
        if self.known(b, p).is_some() {
            return;
        }
        let (x, var) = self.local();
        b.l.push((x.clone(), prop(p)));
        b.defs.push((x, p, proof));
        self.learn(b, var, p);
    }

    /// Open the binders of a quantified fact and choose its triggers.
    fn quantified(&mut self, b: &mut Branch, proof: Tm, p: Tm) {
        let n = b.l.len();
        let mut binders = vec![];
        let mut concl = p;
        while let Some((ty, body)) = pi(self.st(), concl) {
            let premise = self.is_prop(b, ty);
            let (x, var) = self.local();
            b.l.push((x, prop(ty)));
            binders.push(Binder { var, ty, premise });
            concl = instantiate(self.st(), body, var);
        }
        let opened = self.calls_opened(b, concl);
        b.l.truncate(n);
        let values = binders.iter().filter(|b| !b.premise);
        let vars: Vec<Tm> = values.map(|b| b.var).collect();
        let covers = |st: &Store, t| vars.iter().all(|x| occurs(st, *x, t));
        // a call of a function the fact is about in general matches any call
        let general = |st: &Store, t| vars.contains(&head(st, t));
        let mut triggers = vec![];
        // an equation rewrites its left side
        let st = &*self.host.logic.st;
        let left = eq_at(st, concl).map(|(_, [_, left, _])| left);
        let left = left.filter(|t| is_call(st, *t) && !general(st, *t) && covers(st, *t));
        if let Some(left) = left {
            triggers.push(vec![left]);
        } else {
            let mut all = opened;
            for b in binders.iter().filter(|b| b.premise) {
                all.extend(self.calls(b.ty).iter());
            }
            let st = &*self.host.logic.st;
            all.retain(|t| !general(st, *t));
            let whole: Vec<Tm> = all.iter().copied().filter(|t| covers(st, *t)).collect();
            for &t in &whole {
                let one = vec![t];
                if !whole.iter().any(|u| *u != t && occurs(st, *u, t)) && !triggers.contains(&one) {
                    triggers.push(one);
                }
            }
            // no call has every variable: a few that have them together
            if triggers.is_empty() {
                triggers = together(st, &vars, &all);
            }
        }
        b.rules.push(Rc::new(Rule {
            proof,
            binders,
            concl,
            triggers,
        }));
    }

    /// The calls in the conclusion `p` of a quantified fact, and in what the
    /// propositions among them open to: `no_rec(recs, l)` speaks of `recs(l)`.
    fn calls_opened(&mut self, b: &Branch, p: Tm) -> Vec<Tm> {
        let mut out: Vec<Tm> = self.calls(p).to_vec();
        let mut i = 0;
        while let Some(&call) = out.get(i) {
            i += 1;
            if !self.is_prop(b, call) {
                continue;
            }
            for name in self.opens.clone() {
                let Some(to_open) = self.opens_call(name, call) else {
                    continue;
                };
                if let Some(e) = self.opened(b, to_open) {
                    let calls = self.calls(e.right);
                    let new: Vec<Tm> = calls.iter().copied().filter(|t| !out.contains(t)).collect();
                    out.extend(new);
                }
            }
        }
        out
    }

    // ---- saturation ----

    /// Open each call of a definition that it may open: did one?
    fn open_calls(&mut self, b: &mut Branch, ground: &[(Tm, usize)]) -> bool {
        let mut any = false;
        for (call, age) in ground {
            if *age >= AGE || self.steps > STEPS {
                continue;
            }
            for i in 0..self.opens.len() {
                any |= self.open_call(b, self.opens[i], *call);
            }
        }
        any
    }

    /// Learn what `call` opens to by the definition `name`: is it a call of
    /// that, and new?
    fn open_call(&mut self, b: &mut Branch, name: usize, call: Tm) -> bool {
        let Some(open) = self.opens_call(name, call) else {
            return false;
        };
        if b.made.insert(Made::Open(open.call), ()).is_some() {
            return false;
        }
        self.steps += 1;
        let Some(e) = self.opened(b, open) else {
            return false;
        };
        let says = e.states(self.st());
        self.fact_at_ifs(b, e.proof, says);
        true
    }

    /// How the definition `name` opens `t`, if it is a call of that.
    fn opens_call(&mut self, name: usize, t: Tm) -> Option<ToOpen> {
        let gives = self.host.gives(name).ok()?;
        let st = &mut *self.host.logic.st;
        let (f, args) = mk::spine(st, t);
        let of = gives
            .defines()
            .find(|of| super::same_definition(st, of.path, f))?;
        of.opens?;
        // a call that gives a function may be applied at once
        let call = apps(st, f, args.get(..of.arity)?);
        Some(ToOpen { call, of })
    }

    fn opened(&mut self, b: &Branch, open: ToOpen) -> Option<Equation> {
        self.host.opened(&b.l, open.of, open.call)
    }

    /// One round of instances: did it find a new one? A `loose` round takes
    /// the values for a fact's variables from a call that differs in an
    /// argument the fact fixes: `below(q + 1, a, b)` from `below(q, x, y)`.
    /// Any instance is true; this one is a guess.
    fn instances(&mut self, b: &mut Branch, goal: Tm, loose: bool) -> bool {
        let ground = self.ground(b, goal);
        let mut any = !loose && self.open_calls(b, &ground);
        let mut found = vec![];
        for i in 0..b.rules.len() {
            let rule = b.rules[i].clone();
            for trigger in &rule.triggers {
                let mut sets: Vec<(Vec<(Tm, Tm)>, usize)> = vec![(vec![], 0)];
                for pattern in trigger {
                    let mut next: Vec<(Vec<(Tm, Tm)>, usize)> = vec![];
                    for (set, age) in &sets {
                        for (t, old) in &ground {
                            let mut set = set.clone();
                            let logic = &mut self.host.logic;
                            if logic.matches(*pattern, *t, &rule.binders, loose, &mut set)
                                && !next.iter().any(|(s, _)| *s == set)
                            {
                                next.push((set, *age.max(old)));
                            }
                        }
                    }
                    sets = next;
                }
                for (mut set, age) in sets {
                    // a call of another type may have given a guess
                    // Structural matching erases levels. When a lemma
                    // binds types, verify their sorts before making a
                    // fact, even for an otherwise exact match.
                    if (loose
                        || rule
                            .binders
                            .iter()
                            .any(|x| matches!(self.st().tm_view(x.ty), View::Sort { .. })))
                        && !self.typed(b, &rule.binders, &set)
                    {
                        continue;
                    }
                    set.sort_unstable();
                    if age < AGE && b.made.insert(Made::Instance(i, set.clone()), ()).is_none() {
                        found.push((i, set, age + 1));
                    }
                }
            }
        }
        any |= !found.is_empty();
        for (i, set, age) in found {
            let rule = b.rules[i].clone();
            self.instance(b, &rule, set, age);
        }
        any
    }

    /// Whether the values of `set` have the types of the variables that they
    /// are for.
    fn typed(&mut self, b: &Branch, binders: &[Binder], set: &[(Tm, Tm)]) -> bool {
        binders.iter().all(|x| {
            let Some((_, value)) = set.iter().find(|(y, _)| x.var == *y) else {
                return true;
            };
            let ty = replaced(self.st(), x.ty, set);
            self.host.logic.has_type(&b.l, *value, ty)
        })
    }

    /// `rule` at the values of `set`, as a fact or for when its premises
    /// hold.
    fn instance(&mut self, b: &mut Branch, rule: &Rule, mut set: Vec<(Tm, Tm)>, age: usize) {
        let mut premises = vec![];
        let mut proof = rule.proof;
        for x in &rule.binders {
            if x.premise {
                let (_, y) = self.local();
                premises.push((y, replaced(self.st(), x.ty, &set)));
                set.push((x.var, y));
            }
            let value = replaced(self.st(), x.var, &set);
            proof = mk::app(self.st(), proof, value);
        }
        let concl = replaced(self.st(), rule.concl, &set);
        if premises.iter().any(|(_, p)| never(self.st(), *p)) {
            return;
        }
        if premises.is_empty() {
            return self.fact_at_ifs(b, proof, concl);
        }
        let p = Pending {
            proof,
            premises,
            concl,
            age,
        };
        self.wait(b, Rc::new(p));
    }

    /// `p` with its premises proved by `prove`, each stated with the proofs
    /// of those before it: its proof and its conclusion.
    fn with_premises(
        &mut self,
        p: &Pending,
        prove: &mut dyn FnMut(&mut Self, Tm) -> Option<Tm>,
    ) -> Option<(Tm, Tm)> {
        let mut set: Vec<(Tm, Tm)> = vec![];
        for (x, premise) in &p.premises {
            let premise = replaced(self.st(), *premise, &set);
            set.push((*x, prove(self, premise)?));
        }
        let st = self.st();
        Some((replaced(st, p.proof, &set), replaced(st, p.concl, &set)))
    }

    /// Bind a fact with each `if` whose condition is known decided.
    fn fact_at_ifs(&mut self, b: &mut Branch, proof: Tm, p: Tm) {
        let (proof, p) = self.decide_ifs(b, proof, p);
        self.bind(b, proof, p);
    }

    /// [`ifs`], each term's once.
    fn ifs(&mut self, t: Tm) -> Rc<[Tm]> {
        let st = &*self.host.logic.st;
        self.ifs
            .entry(t)
            .or_insert_with(|| ifs(st, t).into())
            .clone()
    }

    /// [`matched`], each term's once.
    fn matched(&mut self, t: Tm) -> Rc<[Tm]> {
        let st = &*self.host.logic.st;
        self.matched
            .entry(t)
            .or_insert_with(|| matched(st, t).into())
            .clone()
    }

    fn decide_ifs(&mut self, b: &Branch, mut proof: Tm, mut p: Tm) -> (Tm, Tm) {
        for &d in self.ifs(p).iter() {
            if !occurs(self.st(), d, p) {
                continue;
            }
            let Some((value, h)) = self.condition(b, d) else {
                continue;
            };
            let known = condition(self.st(), d, value, h);
            if let Some(r) = self.host.logic.decide(&b.l, p, &known) {
                p = r.result;
                proof = r.forward(self.st(), &known, proof);
            }
        }
        (proof, p)
    }

    /// The first `if` of `p` whose condition is known, its value and why.
    fn decided_if(&mut self, b: &Branch, p: Tm) -> Option<(Tm, bool, Tm)> {
        self.ifs(p).iter().find_map(|&d| {
            let (value, h) = self.condition(b, d)?;
            Some((d, value, h))
        })
    }

    /// The value of the condition `d` and the proof of `d = value`.
    fn condition(&mut self, b: &Branch, d: Tm) -> Option<(bool, Tm)> {
        for value in [true, false] {
            if let Some(h) = self.known_is(b, d, value) {
                return Some((value, h));
            }
        }
        [true, false].into_iter().find_map(|value| {
            let decision = self.decision(d, value)?;
            let says = decision.said(self.st(), value);
            let p = self.quick(b, says)?;
            Some((value, decision.goal(self.st(), value, p)))
        })
    }

    /// The proposition that `d` decides, where it is a decider at its
    /// arguments (`logic.decide.facts`).
    fn decides(&mut self, d: Tm) -> Option<(Decider, Tm)> {
        if let Some(known) = self.deciders.get(&d) {
            return *known;
        }
        let logic = &mut self.host.logic;
        let found = deciders::read(logic.k, logic.st, d);
        self.deciders.insert(d, found);
        found
    }

    /// What proves `d = value`, where `d` decides a proposition.
    fn decision(&mut self, d: Tm, value: bool) -> Option<Decision> {
        if let Some(known) = self.decisions.get(&(d, value)) {
            return *known;
        }
        let logic = &mut self.host.logic;
        let found = decisions::to_prove(logic.k, logic.st, d, value);
        self.decisions.insert((d, value), found);
        found
    }

    /// What `h : d = value` says, with its proof, where `d` decides a
    /// proposition.
    fn says(&mut self, d: Tm, value: bool, h: Tm) -> Vec<(Tm, Tm)> {
        if let Some((decider, q)) = self.decides(d) {
            let st = self.st();
            return vec![match value {
                true => (decider.sound(st, h), q),
                false => (decider.refute(st, h), not(st, q)),
            }];
        }
        let logic = &mut self.host.logic;
        decisions::facts(logic.k, logic.st, d, value, h)
    }

    /// `linear` at a proposition it takes.
    fn arithmetic(&mut self, b: &Branch, p: Tm) -> Option<Tm> {
        self.steps += 1;
        if self.steps > STEPS {
            return None;
        }
        let logic = &mut self.host.logic;
        linear(logic.k, logic.st, &b.l, p).ok()
    }

    /// A proof of `p` that takes no search of its own.
    fn quick(&mut self, b: &Branch, p: Tm) -> Option<Tm> {
        if let Some(h) = self.known(b, p) {
            return Some(h);
        }
        if let Some([x, y]) = args_of(self.st(), p, "And") {
            let (hx, hy) = (self.quick(b, x)?, self.quick(b, y)?);
            return Some(tm!(self.st(), ["And.intro" x y hx hy]));
        }
        if let Some([x, y]) = args_of(self.st(), p, "Or") {
            for (side, q) in [("Or.inl", x), ("Or.inr", y)] {
                if let Some(h) = self.quick(b, q) {
                    let side = konst(self.st(), side);
                    return Some(apps(self.st(), side, &[x, y, h]));
                }
            }
            return None;
        }
        if let Some((level, [ty, x, y])) = eq_at(self.st(), p) {
            if self.logic().alike(x, y) {
                return Some(tm!(self.st(), ["Eq.refl" @[level] ty x]));
            }
            // Explicit search can rebuild a range-certified value when
            // the equality of its projections is already in scope.
            if let Some((sides, projected)) = super::super::search::certificate_goal(self.st(), p)
                && let Some(h) = self.known(b, projected)
            {
                return Some(super::super::search::bounded_proof(self.st(), sides, h));
            }
            if let Some((at, x, y)) = data_equation(self.st(), p) {
                return chained(self.st(), b, at, x, y);
            }
        }
        if arithmetic(self.st(), p) {
            return self.arithmetic(b, p);
        }
        // a comparison under conditions
        let (domain, body) = pi(self.st(), p)?;
        if !self.is_prop(b, domain) {
            return None;
        }
        let mut inner = b.inner();
        let (x, var) = self.local();
        inner.l.push((x.clone(), prop(domain)));
        self.learn(&mut inner, var, domain);
        // what the condition gives at once
        for p in std::mem::take(&mut inner.pending) {
            if p.premises.iter().all(|(_, q)| arithmetic(self.st(), *q))
                && let Some((h, q)) = self.with_premises(&p, &mut |s, q| s.quick(&inner, q))
            {
                self.bind(&mut inner, h, q);
            }
        }
        let body = instantiate(self.st(), body, var);
        let h = self.quick(&inner, body)?;
        let st = self.st();
        let h = within(st, h, &inner.defs)?;
        let h = bind_var(st, h, &x)?;
        Some(mk::lam(st, domain, h))
    }

    /// Apply the implications whose premises hold: did one?
    fn apply(&mut self, b: &mut Branch) -> bool {
        let mut any = false;
        for p in std::mem::take(&mut b.pending) {
            if self.known(b, p.concl).is_some() {
                continue;
            }
            let premises: Vec<Tm> = p.premises.iter().map(|(_, q)| *q).collect();
            if b.tried.get(&premises) == Some(&b.facts.len()) {
                b.pending.push(p);
                continue;
            }
            match self.with_premises(&p, &mut |s, q| s.quick(b, q)) {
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
        let equations = prop_equations(self.st(), b);
        for i in 0..n {
            let Fact { says, proof } = b.facts[i];
            for e in equations.iter().filter(|e| e.left == says) {
                let proof = whole(self.st(), *e, proof);
                self.bind(b, proof, e.right);
            }
            let (h, q) = self.decide_ifs(b, proof, says);
            if q != says {
                self.bind(b, h, q);
            }
            if let Some(d) = self.opens_to(says)
                && let Some((value, h)) = self.condition(b, d)
            {
                let says = bool_eq(self.st(), d, value);
                self.bind(b, h, says);
            }
        }
        b.facts.len() > n
    }

    /// Equalities between calls of one function whose arguments are equal
    /// numbers: `f x = f y`, or `P y` from `P x` for propositions.
    fn congruences(&mut self, b: &mut Branch, goal: Tm) -> bool {
        let n = b.facts.len();
        let mut calls: Vec<Tm> = self.ground(b, goal).into_iter().map(|(t, _)| t).collect();
        // a call at the proof of a premise that waits for one is no term yet
        let here: FxMap<&str, ()> = b.l.iter().map(|(x, _)| (&**x, ())).collect();
        let waits = |x: &str| x.starts_with(super::NEW) && !here.contains_key(x);
        calls.retain(|t| !any_var(&*self.host.logic.st, *t, &waits));
        let mut ground = vec![];
        for call in calls {
            ground.push((call, self.sort(b, call)));
        }
        // a literal counts where a call reads it
        let mut read = FxMap::<Tm, ()>::default();
        let mut next: Vec<Tm> = vec![];
        for (call, sort) in &ground {
            if *sort != Sort::Literal {
                next.extend(arguments(self.st(), *call));
            }
        }
        while let Some(t) = next.pop() {
            if self.sorts.get(&t) == Some(&Sort::Literal) && read.insert(t, ()).is_none() {
                next.extend(arguments(self.st(), t));
            }
        }
        ground.retain(|(t, sort)| *sort != Sort::Literal || read.contains_key(t));
        let calls: Vec<(Tm, TmIds)> = ground
            .iter()
            .map(|(t, _)| mk::spine(self.st(), *t))
            .collect();
        for i in 0..ground.len() {
            for j in i + 1..ground.len() {
                let ((f, xs), (g, ys)) = (&calls[i], &calls[j]);
                if f != g || xs.len() != ys.len() {
                    continue;
                }
                let logic = &mut self.host.logic;
                let differ: Vec<usize> = (0..xs.len())
                    .filter(|&i| !logic.alike(xs[i], ys[i]) && !logic.is_proof(*f, i))
                    .collect();
                let mut equal = vec![];
                for &i in &differ {
                    match self.equal(b, xs[i], ys[i]) {
                        Some(h) => equal.push((i, h)),
                        None => break,
                    }
                }
                if !equal.is_empty() && equal.len() == differ.len() {
                    let ((x, sort), (y, _)) = (ground[i], ground[j]);
                    self.congruent(b, sort, x, y, &equal);
                }
            }
        }
        b.facts.len() > n
    }

    /// The calls that an equation rewrites in an argument, at its other side:
    /// `f(g(x)) = f(y)` from `g(x) = y`, and `f(g(x).a) = f(b)` from
    /// `g(x) = S { a: b }`. Not for numbers, which [`Self::congruences`]
    /// compares by `linear`. The same for the fields that facts read:
    /// `g(x).a = y.a`.
    fn rewrites(&mut self, b: &mut Branch, goal: Tm, equations: &[Equation]) -> bool {
        let n = b.facts.len();
        let mut of: Vec<Tm> = self.ground(b, goal).into_iter().map(|(t, _)| t).collect();
        let mut seen = FxMap::<Tm, ()>::default();
        for fact in &b.facts {
            let reads = self.reads(fact.says);
            of.extend(reads.iter().filter(|t| seen.insert(**t, ()).is_none()));
        }
        for call in of {
            for e in equations {
                if !in_parts(self.st(), call, e.left)
                    || b.made.insert(Made::rewrite(call, e), ()).is_some()
                {
                    continue;
                }
                let Some(at) = self.host.logic.at(&b.l, call) else {
                    continue;
                };
                let Some(r) = self.host.logic.rewrite(&b.l, call, e) else {
                    continue;
                };
                let st = self.st();
                let refl = at.refl(st, call);
                let p = at.eq(st, call, r.result);
                let r = r.map(|t| at.eq(st, call, t));
                let proof = r.forward(st, e, refl);
                self.bind(b, proof, p);
            }
        }
        b.facts.len() > n
    }

    /// The facts that hold a `match` on the left side of an equation, at its
    /// other side.
    fn matches_read(&mut self, b: &mut Branch, equations: &[Equation]) -> bool {
        let n = b.facts.len();
        for i in 0..n {
            let on = self.matched(b.facts[i].says);
            for e in equations.iter().filter(|e| on.contains(&e.left)) {
                let Fact { says, proof } = b.facts[i];
                if b.made.insert(Made::rewrite(says, e), ()).is_some() {
                    continue;
                }
                let Some(r) = self.host.logic.rewrite(&b.l, says, e) else {
                    continue;
                };
                let proof = r.forward(self.st(), e, proof);
                self.bind(b, proof, r.result);
            }
        }
        b.facts.len() > n
    }

    /// A proof of `goal` at what every equation between data makes of it,
    /// each used from left to right. None if they change nothing, or go on
    /// too long to end.
    fn rewritten(&mut self, b: &Branch, goal: Tm, depth: u32) -> Option<Option<Tm>> {
        let equations = data_equations(self.logic(), b);
        let mut at = goal;
        let mut steps = vec![];
        let logic = &mut self.host.logic;
        let mut next = |t: Tm| {
            equations.iter().find_map(|e| {
                let found = occurs(logic.st, e.left, t);
                Some((e, found.then(|| logic.rewrite(&b.l, t, e))??))
            })
        };
        while let Some((e, r)) = next(at) {
            if b.replaced + steps.len() == ROUNDS {
                return None;
            }
            at = r.result;
            steps.push((e, r));
        }
        if steps.is_empty() {
            return None;
        }
        let mut inner = b.inner();
        inner.replaced += steps.len();
        let proof = self.prove(inner, at, depth);
        let st = self.st();
        let back = |proof, (e, r): (&Equation, super::term::Rewrite)| r.back(st, e, proof);
        Some(proof.map(|proof| steps.into_iter().rev().fold(proof, back)))
    }

    /// A proof that the numbers `x` and `y` are equal.
    fn equal(&mut self, b: &mut Branch, x: Tm, y: Tm) -> Option<Tm> {
        let numeral = |st: &Store, t| matches!(st.tm_view(t), View::Nat { .. });
        if numeral(self.st(), x) && numeral(self.st(), y) {
            return None;
        }
        // `known` does not compare types
        let p = tm!(self.st(), ["Eq" @[1] ["Nat"] x y]);
        if let Some(h) = self.known(b, p)
            && self.number(b, x)
        {
            return Some(h);
        }
        if b.unequal.get(&(x, y)) == Some(&b.comparisons) {
            return None;
        }
        if self.number(b, x)
            && self.number(b, y)
            && let Some(h) = self.arithmetic(b, p)
        {
            return Some(h);
        }
        b.unequal.insert((x, y), b.comparisons);
        None
    }

    fn sort(&mut self, b: &Branch, x: Tm) -> Sort {
        if let Some(sort) = self.sorts.get(&x) {
            return *sort;
        }
        let logic = &mut self.host.logic;
        // `List.get` is named like a constructor of `List`, but is none
        let made = head_const(logic.st, x).is_some_and(|name| {
            let of = name
                .rsplit_once('.')
                .and_then(|(ty, _)| logic.k.inductive(ty));
            of.is_some_and(|of| of.ctors.iter().any(|ctor| ctor.name == name))
        });
        let sort = if made {
            Sort::Literal
        } else if logic.is_prop(&b.l, x) {
            Sort::Prop
        } else {
            Sort::Value
        };
        self.sorts.insert(x, sort);
        sort
    }

    fn number(&mut self, b: &Branch, x: Tm) -> bool {
        let nat = konst(self.st(), "Nat");
        matches!(self.st().tm_view(x), View::Nat { .. }) || self.logic().has_type(&b.l, x, nat)
    }

    /// `x = y`, or `y` from `x`, for two calls whose arguments differ where
    /// `equal` has proofs that they are equal numbers.
    fn congruent(&mut self, b: &mut Branch, sort: Sort, x: Tm, y: Tm, equal: &[(usize, Tm)]) {
        let nat = konst(self.st(), "Nat");
        let (xs, ys) = (arguments(self.st(), x), arguments(self.st(), y));
        // what is stated of `y`, and the motive's start: `P x` itself, or
        // `f x = f x`
        let (of, mut proof) = if sort == Sort::Prop {
            match (self.known(b, x), self.known(b, y)) {
                (Some(h), None) => (None, h),
                (None, Some(_)) => {
                    // the other way round
                    let (st, nat) = (self.st(), At::data(nat));
                    let flip =
                        |(i, h): &(usize, Tm)| (*i, nat.along(xs[*i], ys[*i], *h).back(st).h);
                    let equal: Vec<_> = equal.iter().map(flip).collect();
                    return self.congruent(b, sort, y, x, &equal);
                }
                _ => return,
            }
        } else {
            let Some(of) = self.host.logic.at(&b.l, x) else {
                return;
            };
            (Some(of), of.refl(self.st(), x))
        };
        let states = |st: &mut Store, t: Tm| match of {
            Some(of) => of.eq(st, x, t),
            None => t,
        };
        let (f, mut at) = (head(self.st(), x), xs.clone());
        for (i, h) in equal {
            let e = Equation {
                at: At::data(nat),
                left: xs[*i],
                right: ys[*i],
                proof: *h,
            };
            let logic = &mut self.host.logic;
            let Some(r) = logic.rewrite_argument(&b.l, (f, &at), *i, &e) else {
                return;
            };
            at = arguments(logic.st, r.result);
            let r = r.map(|t| states(logic.st, t));
            proof = r.forward(logic.st, &e, proof);
        }
        let says = states(self.st(), y);
        self.bind(b, proof, says);
    }

    // ---- the goal ----

    /// A proof of `goal` in the branch, closed under what it derives.
    fn prove(&mut self, mut b: Branch, goal: Tm, depth: u32) -> Option<Tm> {
        b.goals += 1;
        if self.steps > STEPS || b.goals > GOALS {
            return None;
        }
        let goal = beta_head(self.st(), goal);
        let goal = self.logic().settle(goal);
        let goal = self.spelled(&mut b, goal);
        if let Some((domain, body)) = pi(self.st(), goal) {
            let defs = std::mem::take(&mut b.defs);
            let (x, var) = self.local();
            b.l.push((x.clone(), prop(domain)));
            if self.is_prop(&b, domain) {
                b.introduced = true;
                self.learn(&mut b, var, domain);
            }
            let body = instantiate(self.st(), body, var);
            let entered = b.introduced;
            let p = self.prove(b, body, depth)?;
            if is_const(self.st(), body, "False")
                && !p.any_var(self.st(), &|name| *name == x)
                && !self.allows_elimination(entered, body)
            {
                return None;
            }
            let st = self.st();
            let p = bind_var(st, p, &x)?;
            let p = mk::lam(st, domain, p);
            return within(st, p, &defs);
        }
        if let Some([x, y]) = args_of(self.st(), goal, "And") {
            let hx = self.prove(b.clone(), x, depth)?;
            let hy = self.prove(b, y, depth)?;
            return Some(tm!(self.st(), ["And.intro" x y hx hy]));
        }
        // that `d` decides `p` with `true` is `p`
        if let Some((d, value)) = decided(self.st(), goal)
            && self.known(&b, goal).is_none()
            && let Some(decision) = self.decision(d, value)
        {
            let says = decision.said(self.st(), value);
            let p = self.prove(b, says, depth)?;
            return Some(decision.goal(self.st(), value, p));
        }
        if let Some(fields) = self.fields(&b, goal) {
            return self.by_fields(&b, goal, fields, depth);
        }
        let outer = std::mem::take(&mut b.defs);
        if let Some(e) = self.replaces(&b, goal) {
            let back = self.substitute(&mut b, goal, &e)?;
            let p = self.prove(b, back.result, depth)?;
            let p = e.backward(self.st(), back, p);
            return within(self.st(), p, &outer);
        }
        let proof = self.atomic(&mut b, goal, depth)?;
        let proof = within(self.st(), proof, &b.defs)?;
        within(self.st(), proof, &outer)
    }

    /// Where the sides of `goal` differ, and the types there, if both are
    /// values of one constructor.
    fn fields(&mut self, b: &Branch, goal: Tm) -> Option<Vec<(usize, At)>> {
        let logic = &mut self.host.logic;
        let (at, x, y) = data_equation(logic.st, goal)?;
        let View::Const { name: ty, .. } = logic.st.tm_view(head(logic.st, at.ty)) else {
            return None;
        };
        let of = logic.constructors(ty)?;
        let ((ctor, xs), (other, ys)) = (mk::spine(logic.st, x), mk::spine(logic.st, y));
        let made = mk::as_const(logic.st, ctor)?;
        if ctor != other || xs.len() != ys.len() || !of.each.iter().any(|(c, _)| made == c) {
            return None;
        }
        let mut out = vec![];
        for (i, (x, y)) in xs.into_iter().zip(ys).enumerate() {
            if logic.alike(x, y) {
                continue;
            }
            let at = logic.at(&b.l, x)?;
            if !logic.has_type(&b.l, y, at.ty) {
                return None;
            }
            out.push((i, at));
        }
        (!out.is_empty()).then_some(out)
    }

    /// `C(xs) === C(ys)` from the equations of the arguments that differ.
    fn by_fields(
        &mut self,
        b: &Branch,
        goal: Tm,
        fields: Vec<(usize, At)>,
        depth: u32,
    ) -> Option<Tm> {
        let (at, x, y) = data_equation(self.st(), goal)?;
        let ((ctor, mut xs), ys) = (mk::spine(self.st(), x), arguments(self.st(), y));
        let mut proof = at.refl(self.st(), x);
        for (i, of) in fields {
            let states = of.eq(self.st(), xs[i], ys[i]);
            let h = self.prove(b.clone(), states, depth)?;
            let st = self.st();
            let along = of.along(xs[i], ys[i], h);
            xs[i] = mk::bound(st, 1);
            let now = apps(st, ctor, &xs);
            let body = at.eq(st, x, now);
            proof = along.forward(st, body, proof);
            xs[i] = ys[i];
        }
        Some(proof)
    }

    /// The equation `p` between a struct literal and another value, with
    /// that value as the literal of its fields.
    fn literal(&mut self, b: &Branch, p: Tm) -> Option<Literal> {
        let logic = &mut self.host.logic;
        let (at, x, y) = data_equation(logic.st, p)?;
        let ty = at.ty;
        let (of, params) = mk::spine(logic.st, ty);
        let View::Const { name, levels } = logic.st.tm_view(of) else {
            return None;
        };
        let of = logic.constructors(name)?;
        let name = logic.st.name(name).to_owned();
        let by = Eliminator::for_cases(logic.k.types(), logic.k.inductive(&name)?);
        let [(ctor, _)] = of.each.as_slice() else {
            return None;
        };
        let made = |t| head_const(logic.st, t) == Some(ctor);
        let left = match (made(x), made(y)) {
            (false, true) => true,
            (true, false) => false,
            _ => return None,
        };
        let levels = logic.st.items(levels).to_vec();
        let make = mk::c(logic.st, ctor, &levels);
        let make = apps(logic.st, make, &params);
        // the types of the fields, none a proof or named by another's type
        let mut fields = vec![];
        let mut sorts = vec![];
        let mut rest = logic.type_of(&b.l, make)?.0;
        while let Some((domain, body)) = pi(logic.st, rest) {
            if !closed(logic.st, domain) || logic.is_prop(&b.l, domain) {
                return None;
            }
            sorts.push(logic.k.sort_of(logic.st, &b.l, &domain)?);
            fields.push(domain);
            rest = body;
        }
        let st = &mut *logic.st;
        let read = |st: &mut Store, level: u32, motive: Tm, arm: Tm, t: Tm| {
            let rec = by.at(st, &name, &levels, level);
            let rec = apps(st, rec, &params);
            let arm = fields.iter().rfold(arm, |arm, ty| mk::lam(st, *ty, arm));
            tm!(st, [rec motive arm t])
        };
        let count = fields.len() as u32;
        let literal = |st: &mut Store, t: Tm| {
            fields.iter().zip(0..).fold(make, |made, (of, i)| {
                let arm = mk::bound(st, count - 1 - i);
                let motive = mk::lam(st, ty, *of);
                let field = read(st, sorts[i as usize], motive, arm, t);
                mk::app(st, made, field)
            })
        };
        let side = if left { x } else { y };
        let var = mk::bound(st, 0);
        let same = literal(st, var);
        let same = at.eq(st, same, var);
        let motive = mk::lam(st, ty, same);
        let own = (0..count).rev().fold(make, |made, i| {
            let field = mk::bound(st, i);
            mk::app(st, made, field)
        });
        let refl = at.refl(st, own);
        let same = read(st, 0, motive, refl, side);
        let written = literal(st, side);
        let with = |st: &mut Store, t: Tm| match left {
            true => at.eq(st, t, y),
            false => at.eq(st, x, t),
        };
        let value = mk::bound(st, 1);
        Some(Literal {
            states: with(st, written),
            body: with(st, value),
            same: at.along(written, side, same),
        })
    }

    /// An equation `x === t` of a variable that `goal` or another fact
    /// still mentions.
    fn replaces(&mut self, b: &Branch, goal: Tm) -> Option<Variable> {
        for fact in &b.facts {
            let Some(e) = Variable::of(self.st(), *fact) else {
                continue;
            };
            let st = &*self.host.logic.st;
            let mentions = |t| occurs(st, e.is.t, t);
            let mut others = b.facts.iter().filter(|f| f.says != fact.says);
            if !others.any(|f| mentions(f.says)) && !mentions(goal) {
                continue;
            }
            // a proof about `x`, or a value of a type that names it, stays
            // where it is used
            let typed = |a: &c::LogicalTy| prop_of(a).is_some_and(mentions);
            let bound = b.l.iter().filter(|(_, a)| typed(a));
            let bound: Vec<&str> = bound.map(|(y, _)| &**y).collect();
            let fixed = |t| any_var(st, t, &|y| bound.contains(&y));
            if bound.is_empty() || !fixed(goal) && !b.facts.iter().any(|f| fixed(f.says)) {
                return Some(e);
            }
        }
        None
    }

    /// Replace the variable of `e` in every other fact of the branch and in
    /// `goal`. What was found of it before is found again.
    fn substitute(&mut self, b: &mut Branch, goal: Tm, e: &Variable) -> Option<Replaced> {
        let mentions = |st: &Store, t| occurs(st, e.is.t, t);
        let back = e.replace(self.st(), goal)?;
        let facts = std::mem::take(&mut b.facts);
        b.written.clear();
        b.calls = Calls::default();
        b.made.clear();
        b.tried.clear();
        b.unequal.clear();
        let st = self.st();
        b.rules.retain(|rule| {
            let mut binders = rule.binders.iter();
            !binders.any(|b| mentions(st, b.ty)) && !mentions(st, rule.concl)
        });
        for p in std::mem::take(&mut b.pending) {
            let st = self.st();
            if !p.premises.iter().any(|(_, q)| mentions(st, *q)) && !mentions(st, p.concl) {
                self.wait(b, p);
            }
        }
        let st = self.st();
        let (same, changed): (Vec<_>, Vec<_>) = facts
            .into_iter()
            .partition(|f| f.says == e.states || !mentions(st, f.says));
        for f in same {
            self.know(b, f.proof, f.says);
        }
        // each of these is new to all the others
        for f in changed {
            let q = e.replace(self.st(), f.says)?;
            if !self.says_nothing(q.result) {
                let proof = e.forward(self.st(), &q, f.proof);
                self.bind(b, proof, q.result);
            }
        }
        Some(back)
    }

    /// `a === a`, or `p || q` where one side is.
    fn says_nothing(&mut self, p: Tm) -> bool {
        if let Some((_, [_, x, y])) = eq_at(self.st(), p) {
            return self.logic().alike(x, y);
        }
        let sides = args_of::<2>(self.st(), p, "Or");
        sides.is_some_and(|sides| sides.into_iter().any(|q| self.says_nothing(q)))
    }

    fn atomic(&mut self, b: &mut Branch, goal: Tm, depth: u32) -> Option<Tm> {
        for _ in 0..ROUNDS {
            if let Some(h) = self.close(b, goal) {
                return Some(h);
            }
            let mut any = self.instances(b, goal, false);
            // a goal with a decided `if` is proved at its arm
            if let Some((d, value, h)) = self.decided_if(b, goal) {
                let known = condition(self.st(), d, value, h);
                let r = self.host.logic.decide(&b.l, goal, &known)?;
                let p = self.prove(b.inner(), r.result, depth)?;
                return Some(r.back(self.st(), &known, p));
            }
            // a goal that opens is proved open, as far as is known; one that
            // opens to a `match` on a value not known yet waits for it
            let st = self.st();
            let opened = prop_equations(st, b);
            let opens = |e: &Equation| e.left == goal && !waits(st, e.right);
            if let Some(e) = opened.into_iter().rfind(opens) {
                let p = self.prove(b.inner(), e.right, depth)?;
                return Some(whole_back(self.st(), e, p));
            }
            any |= self.open_facts(b);
            any |= self.apply(b);
            let equations = data_equations(self.logic(), b);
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
        if arithmetic(self.st(), goal)
            && let Some(h) = self.arithmetic(b, goal)
        {
            return Some(h);
        }
        let absurd = falsehood(self.st());
        if let Some(h) = self.arithmetic(b, absurd)
            && (goal == absurd || self.allows_elimination(b.introduced, absurd))
        {
            return Some(ex_falso(self.st(), goal, h));
        }
        // an equation of a variable found on the way
        if self.replaces(b, goal).is_some() {
            return self.prove(b.inner(), goal, depth);
        }
        if let Some(proof) = self.rewritten(b, goal, depth) {
            return proof;
        }
        if let Some(e) = self.literal(b, goal) {
            let p = self.prove(b.inner(), e.states, depth)?;
            return Some(e.back(self.st(), p));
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
        if let Some([x, y]) = args_of(self.st(), goal, "Or") {
            for (side, q) in [("Or.inl", x), ("Or.inr", y)] {
                if let Some(h) = self.prove(b.inner(), q, 0) {
                    let side = konst(self.st(), side);
                    return Some(apps(self.st(), side, &[x, y, h]));
                }
            }
        }
        if let Some((h, x, y)) = self.open_or(b) {
            return self.either(b, goal, (h, x, y), depth - 1);
        }
        let d = self.undecided(b, goal)?;
        self.split(b, goal, d, depth - 1)
    }

    fn allows_elimination(&mut self, introduced: bool, falsity: Tm) -> bool {
        if !introduced {
            self.initially_absurd = Some(true);
            return false;
        }
        if let Some(denied) = self.initially_absurd {
            return !denied;
        }
        // While proving False at entry, do not probe recursively.
        self.initially_absurd = Some(false);
        let root = self.initial_branch.take().expect("initial branch");
        let denied = self.prove(root, falsity, DEPTH).is_some();
        self.initially_absurd = Some(denied);
        !denied
    }

    fn close(&mut self, b: &Branch, goal: Tm) -> Option<Tm> {
        if let Some(h) = self.known(b, goal) {
            return Some(h);
        }
        let absurd = falsehood(self.st());
        if let Some(h) = self.known(b, absurd)
            && (goal == absurd || self.allows_elimination(b.introduced, absurd))
        {
            return Some(ex_falso(self.st(), goal, h));
        }
        if arithmetic(self.st(), goal) {
            return None;
        }
        for e in prop_equations(self.st(), b) {
            if e.left == goal
                && let Some(h) = self.known(b, e.right)
            {
                return Some(whole_back(self.st(), e, h));
            }
        }
        self.quick(b, goal)
    }

    /// An implication whose premise is a definition to open or a `forall`:
    /// prove the premise in its own right, once, and go on with the conclusion. Those
    /// with the fewest premises to prove go first.
    fn by_premise(&mut self, b: &mut Branch, goal: Tm, depth: u32) -> Option<Tm> {
        if b.nested {
            return None;
        }
        let mut order: Vec<(usize, usize)> = vec![];
        for (i, p) in b.pending.iter().enumerate() {
            let premises = p.premises.iter();
            let open = premises.filter(|(_, q)| self.quick(b, *q).is_none());
            order.push((open.count(), i));
        }
        order.sort_unstable();
        for (_, i) in order {
            let p = b.pending[i].clone();
            let st = self.st();
            let opens = |q| pi(st, q).is_some() && !arithmetic(st, q) || is_call(st, q);
            if !p.premises.iter().any(|(_, q)| opens(*q)) {
                continue;
            }
            let premises = p.premises.iter().map(|(_, q)| *q).collect();
            if b.made.insert(Made::Premises(premises), ()).is_some() {
                continue;
            }
            let proved = self.with_premises(&p, &mut |s, q| {
                if let Some(h) = s.quick(b, q) {
                    return Some(h);
                }
                let mut inner = b.inner();
                inner.pending.remove(i);
                inner.nested = true;
                s.prove(inner, q, depth - 1)
            });
            if let Some((h, q)) = proved {
                b.pending.remove(i);
                self.fact_at_ifs(b, h, q);
                return self.atomic(b, goal, depth - 1);
            }
        }
        None
    }

    /// A known `x || y` of which neither side is known, with its proof.
    fn open_or(&mut self, b: &Branch) -> Option<(Tm, Tm, Tm)> {
        b.facts.iter().find_map(|f| {
            let [x, y] = args_of(self.st(), f.says, "Or")?;
            let open = self.known(b, x).is_none() && self.known(b, y).is_none();
            open.then_some((f.proof, x, y))
        })
    }

    /// The condition to split on: an `if`'s, what a call opens to, or a
    /// comparison that an implication waits for. Not one that the facts
    /// already decide: a case split on it would tell nothing.
    fn undecided(&mut self, b: &Branch, goal: Tm) -> Option<Tm> {
        let mut all = self.ifs(goal).to_vec();
        for f in &b.facts {
            all.extend(self.ifs(f.says).iter());
            all.extend(self.opens_to(f.says));
        }
        for p in &b.pending {
            for (_, q) in &p.premises {
                comparisons(self.st(), *q, &mut all);
            }
        }
        all.into_iter().find(|d| self.condition(b, *d).is_none())
    }

    /// The decider that the call in the fact `p` opens to.
    fn opens_to(&mut self, p: Tm) -> Option<Tm> {
        let (at, _, d) = data_equation(self.st(), p)?;
        (is_const(self.st(), at.ty, "Bool") && self.decides(d).is_some()).then_some(d)
    }

    /// `goal` where `p` holds as well, as a function of the proof of `p`.
    fn case(&mut self, b: &Branch, goal: Tm, p: Tm, depth: u32) -> Option<Tm> {
        let (x, var) = self.local();
        let mut inner = b.inner();
        inner.introduced = true;
        inner.l.push((x.clone(), prop(p)));
        self.learn(&mut inner, var, p);
        let proof = self.prove(inner, goal, depth)?;
        let proof = bind_var(self.st(), proof, &x)?;
        Some(mk::lam(self.st(), p, proof))
    }

    /// `goal` from `h : x || y`, by cases.
    fn either(&mut self, b: &Branch, goal: Tm, (h, x, y): (Tm, Tm, Tm), depth: u32) -> Option<Tm> {
        let left = self.case(b, goal, x, depth)?;
        let right = self.case(b, goal, y, depth)?;
        Some(tm!(self.st(), ["Or.elim" x y goal h left right]))
    }

    /// `goal` by cases on the condition `d`.
    fn split(&mut self, b: &Branch, goal: Tm, d: Tm, depth: u32) -> Option<Tm> {
        let [holds, fails] = [true, false].map(|value| bool_eq(self.st(), d, value));
        let no = self.case(b, goal, fails, depth)?;
        let yes = self.case(b, goal, holds, depth)?;
        Some(by_value(self.st(), d, goal, no, yes))
    }
}

/// A call and the definition that opens it.
struct ToOpen {
    call: Tm,
    of: Defines,
}

/// `x === t` for a variable `x`. A number only where `t` is a variable or a
/// call, which rules may match, and a `bool` only where it is a variable:
/// `linear` and the facts about conditions use the others.
struct Variable {
    is: Along,
    /// The fact that says so, which may be `t === x`.
    states: Tm,
}

/// A proposition with the variable replaced.
struct Replaced {
    result: Tm,
    /// The proposition as a function of the variable, for a motive.
    body: Tm,
}

/// An equation of a struct with one side written as the literal of its
/// fields.
struct Literal {
    states: Tm,
    /// The equation as a function of that side.
    body: Tm,
    /// The literal is the value.
    same: Along,
}

impl Literal {
    fn back(self, st: &mut Store, p: Tm) -> Tm {
        self.same.forward(st, self.body, p)
    }

    fn ahead(&self, st: &mut Store, p: Tm) -> Tm {
        self.same.transport(st, self.body, p)
    }
}

impl Variable {
    /// What `fact` says of a variable.
    fn of(st: &mut Store, fact: Fact) -> Option<Self> {
        let (at, a, b) = equation(st, fact.says)?;
        let ty = at.ty;
        let is_var = |st: &Store, t| matches!(st.tm_view(t), View::Var { .. });
        let named = is_var(st, a) && is_var(st, b);
        let is = |st: &Store, t| is_var(st, t) || is_call(st, t);
        let left_to_others = match is_number(st, ty) {
            true => !is(st, a) || !is(st, b),
            false => is_const(st, ty, "Bool") && !named,
        };
        if ty == mk::sort(st, 0) || left_to_others {
            return None;
        }
        let is = at.along(a, b, fact.proof);
        let is = if is_var(st, a) && !occurs(st, a, b) {
            is
        } else if !is_var(st, a) && is_var(st, b) && !occurs(st, b, a) {
            is.back(st)
        } else {
            return None;
        };
        let states = fact.says;
        Some(Self { is, states })
    }

    fn replace(&self, st: &mut Store, p: Tm) -> Option<Replaced> {
        let open = abstract_term(st, p, self.is.t, 0)?;
        Some(Replaced {
            result: instantiate(st, open, self.is.v),
            body: abstract_term(st, p, self.is.t, 1)?,
        })
    }

    /// `result` from a proof of what it was made of.
    fn forward(&self, st: &mut Store, to: &Replaced, proof: Tm) -> Tm {
        self.is.forward(st, to.body, proof)
    }

    /// What `from` was made of, from a proof of its `result`.
    fn backward(&self, st: &mut Store, from: Replaced, proof: Tm) -> Tm {
        self.is.transport(st, from.body, proof)
    }
}

/// The equations between values that are not numbers in the facts, from a
/// variable, a call or a field to a term without it. A variable goes to what
/// it equals, as in [`Broad::substitute`], and a call or a field to a struct
/// or enum literal. A literal of parts of `x` goes to `x`. A call that opens to a `match` on a value not known yet
/// stays as it is, and only the first of `x === y` and `y === x` counts.
fn data_equations(logic: &mut Logic<'_, '_>, b: &Branch) -> Vec<Equation> {
    let mut out: Vec<Equation> = vec![];
    for f in &b.facts {
        let Some((at, x, y)) = data_equation(logic.st, f.says) else {
            continue;
        };
        let ty = at.ty;
        // the model of a run-time value, as `x` in `x === E::None`
        let models = [x, y].map(|t| logic.is_model(&b.l, t));
        let st = &mut *logic.st;
        if is_const(st, ty, "Bool") {
            continue;
        }
        let is_var = |t| matches!(st.tm_view(t), View::Var { .. });
        let known_as = |t, is_model| {
            (is_var(t) || is_model || is_value(st, t) || is_field(st, t) || is_call(st, t))
                && !is_literal(st, t, ty)
        };
        let known = [known_as(x, models[0]), known_as(y, models[1])];
        let turned = is_var(y) && !is_var(x) && !occurs(st, y, x) || known[1] && !known[0];
        // `xs === Cons(head(xs), tail(xs))` can only be read towards `xs`
        let whole = |t, u| is_literal(st, t, ty) && occurs(st, u, t);
        let (turned, whole) = match (whole(x, y), whole(y, x)) {
            (true, _) => (false, true),
            (_, true) => (true, true),
            _ => (turned, false),
        };
        let (left, right) = if turned { (y, x) } else { (x, y) };
        if (whole || known[turned as usize])
            && !occurs(st, left, right)
            && !waits(st, right)
            && !out.iter().any(|e| e.left == right && e.right == left)
        {
            let along = at.along(x, y, f.proof);
            let proof = if turned { along.back(st).h } else { f.proof };
            out.push(Equation {
                at,
                left,
                right,
                proof,
            });
        }
    }
    out
}

/// The type and the sides of an equation between values that are not
/// numbers.
fn data_equation(st: &Store, p: Tm) -> Option<(At, Tm, Tm)> {
    let (at, x, y) = equation(st, p)?;
    let sort = matches!(st.tm_view(at.ty), View::Sort { u: 0 });
    (!sort && !is_number(st, at.ty)).then_some((at, x, y))
}

/// `x === y` from a few equations in the facts, each used either way.
fn chained(st: &mut Store, b: &Branch, at: At, x: Tm, y: Tm) -> Option<Tm> {
    let equations = b.facts.iter().filter_map(|f| {
        let (_, u, v) = data_equation(st, f.says).filter(|(of, ..)| *of == at)?;
        Some(at.along(u, v, f.proof))
    });
    let equations: Vec<Along> = equations.collect();
    // what equals `x`, and the proofs
    let refl = at.refl(st, x);
    let mut found = vec![(x, refl)];
    let mut next = 0;
    while next < found.len() && found.len() < CHAIN {
        let (t, proof) = found[next];
        next += 1;
        for e in &equations {
            let to = if e.t == t { e.v } else { e.t };
            if e.t != t && e.v != t || found.iter().any(|(t, _)| *t == to) {
                continue;
            }
            let e = if e.t == t { *e } else { e.back(st) };
            let value = mk::bound(st, 1);
            let body = at.eq(st, x, value);
            let proof = e.forward(st, body, proof);
            if to == y {
                return Some(proof);
            }
            found.push((to, proof));
        }
    }
    None
}

/// The equations between propositions in the facts, as of a call and its
/// body.
fn prop_equations(st: &Store, b: &Branch) -> Vec<Equation> {
    let mut out = vec![];
    for f in &b.facts {
        if let Some((at, left, right)) = equation(st, f.says)
            && let View::Sort { u: 0 } = st.tm_view(at.ty)
        {
            out.push(Equation {
                at,
                left,
                right,
                proof: f.proof,
            });
        }
    }
    out
}

// ---- terms ----

/// Whether `t` is a call the search matches on: of a function of the
/// program, or of one that a variable or a field holds, or the read of an
/// element, `xs[i]`. Not of another one of the logic or of arithmetic.
fn is_call(st: &Store, t: Tm) -> bool {
    let View::App { f: of, .. } = st.tm_view(t) else {
        return false;
    };
    match st.tm_view(of) {
        View::Const { name, .. } => match st.name(name) {
            // The slice's list identifies its snapshot even when the
            // surrounding map is a recursor and gives no trigger itself.
            "PSigma.fst" => {
                of_field(st, t)
                    || matches!(args_of::<3>(st, t, "PSigma.fst"), Some([ty, _, _]) if head_const(st, ty) == Some("List"))
            }
            "List.get" => arity(st, t) == 4,
            name if eliminates(name).is_some() => of_field(st, t),
            _ => is_value(st, of),
        },
        View::Var { .. } => true,
        _ => false,
    }
}

/// Whether `t` is a name of the program, such as `fn empty() -> T`.
fn is_value(st: &Store, t: Tm) -> bool {
    mk::as_const(st, t).is_some_and(|name| {
        name.contains("::") && eliminates(name).is_none() && !name.starts_with('$')
    })
}

/// Whether `t` calls what a field holds, as in `(s.f)(x)`.
fn of_field(st: &Store, t: Tm) -> bool {
    let (f, args) = mk::spine(st, t);
    (1..args.len()).any(|n| reads_field(st, f, &args[..n]))
}

/// Whether `t` is written as a constructor of its type `ty`.
fn is_literal(st: &Store, t: Tm, ty: Tm) -> bool {
    let (Some(name), Some(ty)) = (head_const(st, t), head_const(st, ty)) else {
        return false;
    };
    let member = name.strip_prefix(ty);
    member.is_some_and(|m| m.starts_with('.')) && eliminates(name).is_none()
}

/// Whether `t`, of the type `ty`, is a name or a call that is no literal, and
/// so doesn't become one before it is opened.
fn stays(st: &Store, t: Tm, ty: Tm) -> bool {
    let named = matches!(st.tm_view(t), View::Var { .. }) || is_value(st, t) || is_call(st, t);
    named && !is_literal(st, t, ty)
}

/// Whether `t` reads a field, `s.f`: `S.rec(params.., motive, |.., f, ..| f, s)`,
/// or a projection where `s` is a tuple. A `match` on an enum has another arm
/// where this has the motive.
fn is_field(st: &Store, t: Tm) -> bool {
    let (f, args) = mk::spine(st, t);
    reads_field(st, f, &args)
}

/// [`is_field`] of `f(args)`.
fn reads_field(st: &Store, f: Tm, args: &[Tm]) -> bool {
    let Some(name) = mk::as_const(st, f) else {
        return false;
    };
    if name == "PSigma.fst" {
        return args.len() == 3;
    }
    let (Some(ty), &[ref params @ .., motive, mut arm, _]) = (eliminates(name), args) else {
        return false;
    };
    let View::Lam { domain, .. } = st.tm_view(motive) else {
        return false;
    };
    let mut fields = 0;
    while let View::Lam { body, .. } = st.tm_view(arm) {
        arm = body;
        fields += 1;
    }
    matches!(st.tm_view(arm), View::Bound { i } if i < fields)
        && head_const(st, domain) == Some(ty)
        && arity(st, domain) == params.len()
}

/// Whether `x` stands in `t` outside the arguments of another call.
fn shows(st: &Store, t: Tm, x: Tm) -> bool {
    t == x || !is_call(st, t) && in_parts(st, t, x)
}

/// Whether `x` is what `t` applies, as `f(a)` in `f(a, b)`, or stands in an
/// argument outside those of another call.
fn in_parts(st: &Store, t: Tm, x: Tm) -> bool {
    let (f, args) = mk::spine(st, t);
    let applied = !args.is_empty() && f == x || after(st, t, x).is_some();
    applied || args.into_iter().any(|a| shows(st, a, x))
}

/// The choices of calls among `all` that together name each of `vars`: at
/// every step one of those with the most variables still missing.
fn together(st: &Store, vars: &[Tm], all: &[Tm]) -> Vec<Vec<Tm>> {
    fn choose(
        st: &Store,
        missing: &[Tm],
        all: &[Tm],
        chosen: &mut Vec<Tm>,
        out: &mut Vec<Vec<Tm>>,
    ) {
        if missing.is_empty() {
            let same = |other: &Vec<Tm>| chosen.iter().all(|t| other.contains(t));
            if !out.iter().any(same) {
                out.push(chosen.clone());
            }
            return;
        }
        let names = |t: Tm| missing.iter().filter(|x| occurs(st, **x, t)).count();
        let most = all.iter().map(|t| names(*t)).max().unwrap_or(0);
        for &t in all.iter().filter(|t| most > 0 && names(**t) == most) {
            if out.len() == CHOICES {
                return;
            }
            let rest = missing.iter().filter(|x| !occurs(st, **x, t));
            chosen.push(t);
            choose(st, &rest.copied().collect::<Vec<_>>(), all, chosen, out);
            chosen.pop();
        }
    }
    let mut out = vec![];
    choose(st, vars, all, &mut vec![], &mut out);
    out
}

/// What the `match`es of `t` that no arm is taken of yet are applied to.
fn matched(st: &Store, t: Tm) -> Vec<Tm> {
    let mut out = vec![];
    let parts = |st: &Store, t| match st.tm_view(t) {
        View::IsBool { t, .. } => TmIds::from_slice(&[t]),
        _ => plain_parts(st, t),
    };
    each(st, t, parts, &mut |t| {
        if waits(st, t) {
            out.extend(arguments(st, t));
        }
        false
    });
    out
}

/// Whether `t` is a `match` that no arm is taken of yet.
fn waits(st: &Store, t: Tm) -> bool {
    is_elimination(st, t) && conditional(st, t).is_none() && !is_field(st, t) && !of_field(st, t)
}

/// Whether `p` says that something is not itself.
fn never(st: &Store, p: Tm) -> bool {
    let same = negation(st, p).and_then(|p| eq_at(st, p));
    same.is_some_and(|(_, [_, x, y])| x == y)
}

/// The conditions of the `if`s of `t` that name no binder of it, each once.
fn ifs(st: &Store, t: Tm) -> Vec<Tm> {
    let mut out = vec![];
    each(st, t, plain_parts, &mut |t| {
        if let Some((d, _, _)) = conditional(st, t)
            && !matches!(st.tm_view(d), View::Const { .. })
            && closed(st, d)
            && !out.contains(&d)
        {
            out.push(d);
        }
        false
    });
    out
}

fn is_number(st: &Store, ty: Tm) -> bool {
    is_const(st, ty, "Nat") || is_const(st, ty, "Int")
}

/// A proposition `linear` takes.
fn arithmetic(st: &Store, p: Tm) -> bool {
    if let Some((domain, body)) = pi(st, p) {
        return is_const(st, body, "False") && arithmetic(st, domain);
    }
    match head_const(st, p) {
        Some("Nat.le" | "Int.le" | "Int.lt" | "False") => true,
        Some("Eq") => eq_at(st, p).is_some_and(|(_, [ty, ..])| is_number(st, ty)),
        _ => false,
    }
}

/// The conditions that decide the comparisons in a premise.
fn comparisons(st: &mut Store, p: Tm, out: &mut Vec<Tm>) {
    if let Some(p) = negation(st, p) {
        return comparisons(st, p, out);
    }
    let Some((name, _, args)) = spine(st, p) else {
        return;
    };
    match (name, args.as_slice()) {
        ("And" | "Or", _) => args.iter().for_each(|a| comparisons(st, *a, out)),
        ("Nat.le", &[x, y]) => out.push(tm!(st, ["Nat.ble" x y])),
        ("Eq", &[ty, x, y]) if is_const(st, ty, "Nat") => out.push(tm!(st, ["Nat.beq" x y])),
        _ => {}
    }
}

/// `d = true` or `d = false`.
fn decided(st: &Store, p: Tm) -> Option<(Tm, bool)> {
    let (_, [_, d, value]) = eq_at(st, p)?;
    Some((d, bool_value(st, value)?))
}

// ---- proofs ----

fn falsehood(st: &mut Store) -> Tm {
    konst(st, "False")
}

/// `!p`, which is `p -> False`.
fn not(st: &mut Store, p: Tm) -> Tm {
    tm!(st, [pi p ["False"]])
}

fn ex_falso(st: &mut Store, goal: Tm, h: Tm) -> Tm {
    tm!(st, ["False.elim" @[0] goal h])
}

/// `goal` by the value of the condition `d`, from a proof where it is false
/// and one where it is true.
pub(super) fn by_value(st: &mut Store, d: Tm, goal: Tm, no: Tm, yes: Tm) -> Tm {
    let motive = tm!(st, [fun ["Bool"] [pi ["Eq" @[1] ["Bool"] d {0}] goal]]);
    tm!(st, ["Bool.rec" @[0] motive no yes d ["Eq.refl" @[1] ["Bool"] d]])
}

/// The right side of `e`, an equation between propositions, from `proof` of
/// its left side.
fn whole(st: &mut Store, e: Equation, proof: Tm) -> Tm {
    let body = mk::bound(st, 1);
    e.along().forward(st, body, proof)
}

/// The left side of `e`, from `proof` of its right side.
fn whole_back(st: &mut Store, e: Equation, proof: Tm) -> Tm {
    let body = mk::bound(st, 1);
    e.along().transport(st, body, proof)
}
