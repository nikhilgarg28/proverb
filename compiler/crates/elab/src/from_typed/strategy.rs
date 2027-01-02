//! Proof strategies (`logic.strategy`, RFC 0101): a proof found by a logic
//! fn, from the goal as data to a proof as data.
//!
//! `prove!(P) by s` leaves the hole `?i s locals names ..` at `P`: the
//! strategy, what the program calls the locals of its place, and what each
//! name of its `names!` gives ([`request`]). [`prove`] runs `s`
//! ([`run`]), and builds the term that the result describes. The kernel
//! checks that term as it checks any proof, so a wrong step here makes a
//! program fail and never pass wrongly.
//!
//! The library side is `std::proof`. A goal, a fact, an equation or a proof
//! is a number there, and what it is stands in the tables of [`Host`],
//! which runs the steps declared without a body ([`STEPS`]).
//!
//! A step that changes a goal records how a proof of the new goal proves the
//! old one. So a proof is always of a goal that no step made from another:
//! the one that is due, or a part of one that a step takes apart.

mod broad;
mod fields;
mod opening;
mod run;
mod show;
mod term;

use std::rc::Rc;

use proverb_core::chapter13 as c;
use proverb_core::chapter13::error::{Unfound, Why};
use proverb_core::chapter13::terms::{Terms, View, instantiate, mk};
use proverb_core::chapter13::tree::{app as applied, apps as applied_to, nat};
use proverb_core::proof_kernel::Term;
use proverb_store::terms::{PAYLOADS, Store};

use c::TmTree as Tree;

use super::search::{self, FactSearch, by_compute, has_type, prop, prop_of};
use super::term::{
    Along, At, Tm, args_of, bind_var, bool_const, bool_eq, bool_value, head_const, is_const, konst,
    occurs, pi, spine, tm,
};
use super::{holes, index_bound, linear, open_bodies, trees};
use opening::{Constructors, Defined};
use run::{List, Machine, R, Stop, Thunk, Value};
use term::{Binder, Context, Form, Logic, apps, arguments, closed, conditional, replaced, within};

/// The names of the locals that steps add, `$s12`.
const NEW: &str = "$s";

/// How many rewrites `simplify` makes, and `learn` for each fact.
const SIMPLIFY: usize = 100;
const LEARN: usize = 20;

/// The steps of `std::proof` that have no body: the language item of each,
/// its path in the module, and how many arguments it takes.
pub(super) const STEPS: &[(&str, &str, usize)] = &[
    ("proof.step.check", "Goal::check", 1),
    ("proof.step.compute", "Goal::compute", 1),
    ("proof.step.linear", "Goal::linear", 1),
    ("proof.step.search", "Goal::search", 2),
    ("proof.step.open", "Goal::open", 2),
    ("proof.step.simplify", "Goal::simplify", 2),
    ("proof.step.learn", "Goal::learn", 2),
    ("proof.step.substitute", "Goal::substitute", 1),
    ("proof.step.swap", "Goal::swap", 2),
    ("proof.step.have", "Goal::have", 2),
    ("proof.step.equation", "Goal::equation", 3),
    ("proof.step.decided", "Goal::decided", 2),
    ("proof.step.case", "Goal::case", 3),
    ("proof.step.half", "Goal::half", 2),
    ("proof.step.rest", "Goal::rest", 1),
    ("proof.step.whole", "Goal::whole", 2),
    ("proof.step.fact_equation", "Fact::equation", 1),
    ("proof.step.with", "Fact::with", 2),
    ("proof.step.specialize", "Fact::specialize", 2),
    ("proof.step.same", "same", 2),
];

/// The definition of the step with the language item `item`, which only
/// says that its type has a value: `None`, `false` or the argument of that
/// type. It is opaque, so nothing is proved from what it returns
/// (`logic.strategy.steps`).
pub(super) fn declared(item: &str, path: &str, domains: &[Tree], result: &Tree) -> Option<Tree> {
    let (_, name, arity) = STEPS.iter().find(|(i, _, _)| *i == item)?;
    if !path.ends_with(&format!("::{name}")) || domains.len() != *arity {
        return None;
    }
    let value = match trees::spine(result)? {
        ("foundation::option::Option.model", levels, of) => applied_to(
            c::tree::at_levels(NONE, levels.to_vec()),
            of.into_iter().cloned(),
        ),
        ("Bool", _, _) => c::tree::c("Bool.false", &[]),
        _ => {
            let own = domains.iter().rev().position(|d| d == result)?;
            Tree::Bound { i: own as u32 }
        }
    };
    let binders = domains.iter().rev();
    Some(binders.fold(value, |value, d| c::tree::lam(d.clone(), value)))
}

// ---- what is asked ----

/// How the kernel knows what a call of a logic fn opens to.
pub(super) struct Opens {
    /// The constant that states it. None where the kernel sees the body.
    pub equation: Option<String>,
    pub arity: usize,
    /// It calls itself on a part of an argument, so a call opens only where
    /// that argument is a known constructor.
    pub recursive: bool,
    /// The decider written from its body, and how a call of that opens.
    pub decider: Option<(String, Box<Opens>)>,
}

/// What `path` gives a strategy, in a request: a lemma its statement, and a
/// definition its opening.
pub(super) fn name(path: &str, opens: Option<Opens>) -> Tree {
    let named = |name: &str| c::tree::c(name, &[]);
    let Some(opens) = opens else {
        return named(path);
    };
    let equation = opens.equation.as_deref().unwrap_or("Eq.refl");
    let arity = nat(opens.arity as u128);
    let recursive = nat(u128::from(opens.recursive));
    let decider = opens.decider.map(|(d, opens)| name(&d, Some(*opens)));
    let parts = [named(equation), arity, recursive];
    applied_to(named(path), parts.into_iter().chain(decider))
}

/// In a request, `std::proof::compute` and `std::proof::linear` by
/// themselves: they take the goal as it is.
pub(super) const READER_FIELD: &str = "$reader_field";
pub(super) const COMPUTE: &str = "$compute";
pub(super) const LINEAR: &str = "$linear";
/// In a request, what `v[i]` asks for its bound (`ops.index.bound`).
pub(super) const INDEX: &str = "$index";

/// The hole `id` for a proof that `strategy` finds, in a declaration of the
/// crate `within`. `locals` are those of its place whose names here are not
/// the program's own.
pub(super) fn request(
    id: u32,
    strategy: Tree,
    within: &str,
    locals: impl IntoIterator<Item = (String, Tree)>,
    quantified: Vec<String>,
    names: Vec<Tree>,
) -> Tree {
    let within = c::tree::c(&format!("{WITHIN}{within}"), &[]);
    let start = if quantified.is_empty() {
        within
    } else {
        let labels = format!("{QUANTIFIED}{}", quantified.join(" "));
        applied(within, c::tree::c(&labels, &[]))
    };
    let place = locals.into_iter().fold(start, |all, (name, local)| {
        let name = c::tree::c(&format!("{NAMED}{name}"), &[]);
        applied(applied(all, name), local)
    });
    let parts = [strategy, place].into_iter().chain(names);
    applied_to(Tree::Hole { id }, parts)
}

/// Before the name of the crate, in a request.
const WITHIN: &str = "$within ";
/// Before the program's name for a local, in a request.
const NAMED: &str = "$named ";
/// Source identifiers of the leading universal binders of the written goal.
const QUANTIFIED: &str = "$forall ";

/// The crate of the declaration `path`.
pub(super) fn crate_of(path: &str) -> &str {
    path.split_once("::").map_or(path, |(first, _)| first)
}

// ---- what a run knows ----

#[derive(Clone, Copy, Debug, PartialEq)]
struct GoalId(usize);

struct Goal {
    l: Rc<Context>,
    /// The facts that steps added to those of the context of the proof, the
    /// oldest first.
    added: Vec<Fact>,
    want: Tm,
    from: From,
}

/// What a proof of a goal proves.
enum From {
    /// The goal alone. It is the one that is due, or a part of another.
    Itself(Option<Part>),
    /// The goal `of`, which this one is after a rewrite by the equation.
    Rewritten {
        of: GoalId,
        step: (term::Rewrite, Equation),
    },
    /// The goal `of`, with these facts.
    Known {
        of: GoalId,
        facts: Vec<(String, Tm, Tm)>,
    },
}

#[derive(Clone)]
struct Part {
    of: GoalId,
    is: PartKind,
}

#[derive(Clone)]
enum PartKind {
    /// Where the condition is this value, by the fact of this name.
    Case(Tm, bool, String),
    /// The first half of `p && q`, or the second.
    Half(bool),
    /// `p` of `forall |x: a| p`.
    Rest(String, Tm),
}

/// `proof : left = right`.
#[derive(Clone, Copy)]
struct Equation {
    at: At,
    left: Tm,
    right: Tm,
    proof: Tm,
}

impl Equation {
    fn along(&self) -> Along {
        self.at.along(self.left, self.right, self.proof)
    }

    fn states(&self, st: &mut Store) -> Tm {
        self.at.eq(st, self.left, self.right)
    }
}

#[derive(Clone, Copy)]
struct Fact {
    says: Tm,
    proof: Tm,
}

/// What a name of `names!` gives.
enum Gives {
    /// A definition, and the decider written from its body where it has one:
    /// `decide!(f(xs))` opens where `f(xs)` does (`logic.decide.known`).
    Definition(Defines, Option<Defines>),
    Lemma(Rule),
}

impl Gives {
    /// The definitions whose calls it opens.
    fn defines(&self) -> impl Iterator<Item = Defines> {
        let (own, decider) = match self {
            Gives::Definition(own, decider) => (Some(*own), *decider),
            Gives::Lemma(_) => (None, None),
        };
        own.into_iter().chain(decider)
    }
}

/// A definition of a name.
#[derive(Clone, Copy)]
struct Defines {
    path: Tm,
    arity: usize,
    /// The equation name before the call supplies its universe arguments.
    proof: Tm,
    opens: Option<Opening>,
}

#[derive(Clone, Copy)]
enum Opening {
    /// The kernel sees the body.
    Body { value: Tm, recursive: bool },
    /// `proof` is of `forall xs, f xs = right`, which is `states`. The body
    /// of a fn with a measure is a definition of its own that `right` calls,
    /// with this value.
    Call {
        proof: Tm,
        states: Tm,
        body: Option<(Tm, Tm)>,
    },
    /// The whole fn is its recursion.
    Fn(Defined),
}

/// A lemma, its binders opened.
struct Rule {
    lemma: Tm,
    /// What it says, with its binders.
    says: Tm,
    binders: Vec<Binder>,
    /// Its type and sides, where it states an equation in whose left side
    /// every parameter that is no proof occurs, but for those `any` gives.
    states: Option<(At, Tm, Tm)>,
    /// What is passed for a type parameter that only the lemma's proof uses:
    /// the lemma is about every type, and says the same of each.
    any: Vec<(Tm, Tm)>,
}

impl Rule {
    // A named lemma is cached at ordinary levels. A call on the left
    // of an equation or the conclusion of a lemma can suggest another
    // instance. The kernel supplies its statement
    // and the strategy still matches all arguments and premises.
    fn polymorphic_head<'a>(&self, st: &'a Store) -> Option<(&'a str, &'a str, Vec<u32>)> {
        let (name, levels, _) = spine(st, self.lemma)?;
        if levels.is_empty() {
            return None;
        }
        let call = match self.states {
            Some((_, left, _)) => left,
            None => {
                let mut conclusion = self.says;
                while let Some((_, body)) = pi(st, conclusion) {
                    conclusion = body;
                }
                conclusion
            }
        };
        let (head, us, _) = spine(st, call)?;
        (levels == us).then_some((name, head, us))
    }
}

/// A value of the type `ty` for one of the variables of a type parameter
/// that nothing reads: the type `Nat` for its snapshot type and its model,
/// and then its model function from the one to the other.
fn any_type(st: &mut Store, ty: Tm) -> Option<Tm> {
    let nat = konst(st, "Nat");
    if ty == mk::sort(st, 1) {
        return Some(nat);
    }
    let (from, to) = pi(st, ty)?;
    let itself = mk::bound(st, 0);
    (from == nat && to == nat).then(|| mk::lam(st, nat, itself))
}

enum Later {
    Term(Tm),
    /// The facts of this goal.
    Facts(GoalId),
}

struct Host<'a, 'p> {
    logic: Logic<'a, 'p>,
    /// The hole it fills.
    hole: u32,
    search: &'a FactSearch,
    /// The crate being checked.
    within: String,
    /// `foundation::proof::`, the module of the types.
    module: String,
    /// The program's names for locals.
    names: show::Names,
    quantified: Vec<String>,
    given: Vec<Tm>,
    gives: Vec<Option<Rc<Gives>>>,
    /// The facts of the context of the proof, the oldest first.
    known: Option<Rc<Vec<Fact>>>,
    /// How large that context is.
    weight: u64,
    goals: Vec<Goal>,
    equations: Vec<Equation>,
    facts: Vec<Fact>,
    proofs: Vec<(GoalId, Tm)>,
    symbols: Vec<Tm>,
    later: Vec<Later>,
    fresh: usize,
    /// The last goal that a step tried to finish, and the step.
    tried: Option<(&'static str, GoalId)>,
}

/// The goal `a` in the words of the program, if all of it can be written so.
pub(super) fn wanted(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<String> {
    let goal = prop_of(a)?;
    let l = Rc::new(l.to_vec());
    let mut logic = Logic::new(k, st, l.clone());
    let goal = logic.read(&l, goal);
    let mut names = show::Names::new();
    show::Show::new(&mut logic, Context::clone(&l), &mut names, &[]).whole(goal)
}

/// Prefer source spellings, including the binder when it has a name.
pub(super) fn describe_fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    names: &[(String, String)],
    name: &str,
    ty: &c::LogicalTy,
) -> Option<String> {
    let t = prop_of(ty)?;
    let l = Rc::new(l.to_vec());
    let mut logic = Logic::new(k, st, l.clone());
    let t = logic.read(&l, t);
    let mut names = names.iter().rev().cloned().collect();
    let fact = show::Show::new(&mut logic, Context::clone(&l), &mut names, &[]).fact(t);
    match (show::local_name(&names, name), fact) {
        (Some(x), Some(p)) => Some(format!("`{x}: @({p})`")),
        (Some(x), None) => Some(format!("`{x}`")),
        (None, Some(p)) => Some(format!("`{p}`")),
        _ => None,
    }
}

/// The proof of `want` that `hole`, a hole applied to its [`request`], asks
/// for: of a strategy, or of an index for its bound.
pub(super) fn prove(
    search: &FactSearch,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    hole: Tm,
    want: &c::LogicalTy,
    site: Option<&c::check::SearchContext<'_, '_>>,
) -> Result<Tm, Option<Why>> {
    let (head, args) = mk::spine(st, hole);
    if let (View::Hole { .. }, [asks, ..]) = (st.tm_view(head), args.as_slice())
        && is_const(st, *asks, INDEX)
        && let Some(want) = prop_of(want)
    {
        return index_bound::prove(search, k, st, l, want);
    }
    by_strategy(search, k, st, l, hole, want, site).map_err(Some)
}

fn by_strategy(
    search: &FactSearch,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    hole: Tm,
    want: &c::LogicalTy,
    site: Option<&c::check::SearchContext<'_, '_>>,
) -> Result<Tm, Why> {
    let (id, args) = mk::spine(st, hole);
    let (View::Hole { id }, [strategy, place, given @ ..]) = (st.tm_view(id), args.as_slice())
    else {
        return Err(Why::Broken(
            "a proof left to find without a strategy".into(),
        ));
    };
    let Some(want) = prop_of(want) else {
        return Err(Why::Broken("a strategy for a value".into()));
    };
    let mut strategy = *strategy;
    let direct = match mk::as_const(st, strategy) {
        Some(READER_FIELD) => {
            if let Some(proof) = super::search::field_bound(k, st, l, want)
                .or_else(|| search.check(k, st, l, &prop(want)))
            {
                return Ok(proof);
            }
            Some(("check", None))
        }
        Some(LINEAR) => {
            let opened = open_bodies::opened(k, st, l, &prop(want));
            let (l, want) = match &opened {
                Some((l, a)) => (&l[..], prop_of(a).unwrap_or(want)),
                None => (l, want),
            };
            match linear::prove(k, st, l, want) {
                Ok(proof) => return Ok(proof),
                Err(why) => Some(("linear", Some(why.reason()))),
            }
        }
        // computation does not look at the scope, and proves nothing in one
        // with a `let` that is wrong: the error is of that `let`
        Some(COMPUTE) => {
            match by_compute(k, st, want).filter(|p| has_type(k, st, l, *p, &prop(want))) {
                Some(proof) => return Ok(proof),
                None => Some(("compute", None)),
            }
        }
        _ => None,
    };
    if st.info(strategy.0).has_hole() || st.info(strategy.0).has_now() {
        strategy = holes::fill_with(search, k, st, l, strategy, None).map_err(|e| match e {
            holes::Unfilled::Unproved { why: Some(why), .. } => why,
            _ => Why::Strategy(Box::new(Unfound {
                hole: id,
                code: crate::codes::PROOF_NOT_FOUND.0,
                message: super::Unproved::MESSAGE.into(),
                label: "a proof in this strategy is left to find".into(),
                notes: vec![],
                help: "Establish the fact before the strategy, or write its proof.".into(),
            })),
        })?;
    }
    let (within, locals) = mk::spine(st, *place);
    let within = mk::as_const(st, within).and_then(|name| name.strip_prefix(WITHIN));
    let within = within.unwrap_or_default().to_string();
    let l = Rc::new(l.to_vec());
    let mut host = Host {
        logic: Logic::new(k, st, l.clone()),
        hole: id,
        search,
        within,
        module: String::new(),
        names: show::Names::new(),
        quantified: vec![],
        given: given.to_vec(),
        gives: given.iter().map(|_| None).collect(),
        known: None,
        weight: 0,
        goals: vec![],
        equations: vec![],
        facts: vec![],
        proofs: vec![],
        symbols: vec![],
        later: vec![],
        fresh: l.len(),
        tried: None,
    };
    let due = host.due(l.clone(), want);
    if let Some((step, reason)) = direct {
        host.tried = Some((step, due));
        host.diagnostic_names(site, &locals);
        let (want, mut e) = host.left(due);
        e.message = format!("cannot prove {want} by {step}");
        e.notes.extend(reason);
        return Err(Why::Strategy(Box::new(e)));
    }
    match host.found(due, strategy) {
        Ok(proof) => {
            // the steps write out each struct and model that they read
            let proof = host.logic.named(&l, proof);
            debug_assert!(
                host.proves(due, proof),
                "a step made a proof of something else: {:?}",
                c::tree::tree(host.logic.st, proof)
            );
            Ok(proof)
        }
        Err(stop) => {
            host.diagnostic_names(site, &locals);
            Err(host.why(stop, due))
        }
    }
}

impl Host<'_, '_> {
    /// The goal that is due.
    fn due(&mut self, l: Rc<Context>, want: Tm) -> GoalId {
        for (_, ty) in l.iter() {
            if let Some(p) = prop_of(ty) {
                self.weight += self.logic.size(p);
            }
        }
        let want = self.logic.read(&l, want);
        self.goal(Goal {
            l,
            added: vec![],
            want,
            from: From::Itself(None),
        })
    }

    /// The proof that `strategy` finds of the goal `due`.
    fn found(&mut self, due: GoalId, strategy: Tm) -> Result<Tm, Option<Stop>> {
        let l = self.goals[due.0].l.clone();
        let domain = match self.logic.st.tm_view(strategy) {
            View::Lam { domain, .. } => Some(domain),
            _ => {
                let ty = self.logic.type_of(&l, strategy);
                ty.and_then(|(ty, _)| Some(pi(self.logic.st, ty)?.0))
            }
        };
        let Some(domain) = domain else {
            return Err(Some(Stop::Broken("a strategy that is no function")));
        };
        self.module = match mk::as_const(self.logic.st, domain) {
            Some(name) => name.strip_suffix("Goal").unwrap_or_default().to_string(),
            _ => return Err(Some(Stop::Broken("a strategy that takes no goal"))),
        };
        let mut m = Machine::default();
        let code = self.lowered(&l, strategy)?;
        let goal = self.goal_value(&mut m, due);
        let locals = self.logic.outer.len() + l.len();
        let found = m.run(self, &code, locals as u32, goal)?;
        let (_, fields, _) = m.read_data(found)?;
        let Some(&proof) = fields.first() else {
            return Err(None);
        };
        let (goal, proof) = self.proofs[self.id(&m, proof)?];
        if goal != due {
            return Err(Some(Stop::Elsewhere));
        }
        Ok(proof)
    }

    /// `t` in the context `l`, as the kernel writes it: a variable counts
    /// those of `l` after it, and one of the type parameters all of `l`.
    fn lowered(&mut self, l: &[(String, c::LogicalTy)], t: Tm) -> R<Term> {
        let l = [&*self.logic.outer, l].concat();
        let lowered = self.logic.k.lowered_in(self.logic.st, &l, t);
        lowered.map_err(|_| Stop::Broken("a strategy of this form"))
    }

    /// Whether a strategy may run the body of `name`
    /// (`logic.strategy.crate`). A name with no crate is the logic's own.
    fn runs(&self, name: &str) -> bool {
        let of = crate_of(name);
        of == name || of == self.within || matches!(of, "std" | "foundation")
    }

    // ---- what the diagnostic says ----

    /// A fact can mention a result not read in the goal. Label only the
    /// exact variable still in the place. In particular do not follow
    /// equations to earlier versions or add reads to the proof request.
    fn diagnostic_names(
        &mut self,
        site: Option<&c::check::SearchContext<'_, '_>>,
        mut locals: &[Tm],
    ) {
        // Successful strategies need neither a name index nor the
        // context's runtime locals. Decode the labels only on failure.
        let st = &*self.logic.st;
        if let Some((&x, rest)) = locals.split_first()
            && let Some(ids) = mk::as_const(st, x).and_then(|n| n.strip_prefix(QUANTIFIED))
        {
            self.quantified = ids.split_whitespace().map(str::to_owned).collect();
            locals = rest;
        }
        for &[label, local] in locals.as_chunks::<2>().0 {
            if let Some(name) = mk::as_const(st, label).and_then(|n| n.strip_prefix(NAMED))
                && !name.contains(['$', '%'])
                && let Some(x) = mk::as_var(st, local)
            {
                self.names
                    .entry(x.to_owned())
                    .or_insert_with(|| name.to_owned());
            }
        }
        let Some(site) = site else { return };
        for (name, value) in site.current_values() {
            if name.contains(['$', '%']) || name == "_" {
                continue;
            }
            let current = mk::as_var(self.logic.st, value);
            if current != Some(name) {
                // The variable with the parameter's original name still
                // refers to the value on entry, even after an assignment.
                self.names
                    .entry(name.to_owned())
                    .or_insert_with(|| format!("{name} (earlier)"));
            }
            if let Some(x) = current
                && x.starts_with(['$', '%'])
            {
                self.names
                    .entry(x.to_owned())
                    .or_insert_with(|| name.to_owned());
            }
        }
    }

    fn why(&mut self, stop: Option<Stop>, due: GoalId) -> Why {
        let hole = self.hole;
        let plain = |message: String, label: &str, help: &str| {
            Why::Strategy(Box::new(Unfound {
                hole,
                code: crate::codes::STRATEGY_NOT_RUN.0,
                message,
                label: label.into(),
                notes: vec![],
                help: help.into(),
            }))
        };
        match stop {
            None => Why::Strategy(Box::new(self.left(due).1)),
            Some(Stop::Unknown(x)) => plain(
                match show::local_name(&self.names, &x) {
                    Some(name) => format!("the value of `{name}` is not known here"),
                    None => "a value that the strategy asks for is not known here".into(),
                },
                "the next step of the strategy depends on it",
                "A strategy sees how the goal and its facts are written, and not the values that a program has when it runs. Split the proof first, or decide by `g.want()`.",
            ),
            Some(Stop::Limit) => plain(
                format!("the strategy stopped after {} steps", run::LIMIT),
                "no proof was found before the limit",
                "Name fewer definitions, or prove a part of the goal as a lemma.",
            ),
            Some(Stop::Closed(name)) => {
                let last = name.rsplit("::").next().unwrap_or(&name);
                if self.runs(&name) {
                    return plain(
                        "the strategy runs a logic fn that has no body".into(),
                        &format!("`{last}` has no body"),
                        "A strategy may run any logic fn that has a body, and the steps of `std::proof`.",
                    );
                }
                // a crate of a dependency is told from others by `#n`
                let of = crate_of(&name).split('#').next().unwrap_or_default();
                plain(
                    "the strategy runs a logic fn of another crate".into(),
                    &format!("`{last}` is in another crate, `{of}`"),
                    &format!(
                        "A strategy may run the logic fns of this crate and of std. Write the steps that it needs from `{of}` here."
                    ),
                )
            }
            Some(Stop::Elsewhere) => plain(
                "the strategy returned a proof of another goal".into(),
                "this proof is of a part of the goal, or of another part",
                "Give `by_cases`, `and` and `intro` a strategy that proves the goal it is given.",
            ),
            Some(Stop::Broken(what)) => Why::Broken(what.into()),
        }
    }

    /// What a strategy that found no proof was left to prove, and the error
    /// that says so.
    fn left(&mut self, due: GoalId) -> (String, Unfound) {
        let (step, goal) = match self.tried {
            Some((step, goal)) => (Some(step), goal),
            None => (None, due),
        };
        let l = Context::clone(&self.goals[goal.0].l);
        let want = self.goals[goal.0].want;
        let facts = self.facts_of(goal);
        // Each intro peels a Pi off the original goal. Replay only
        // that prefix. After a rewrite or a split it would be wrong
        // to give the resulting binders names from a different term.
        // Every parent predates its child, so this walk is bounded.
        let mut path = vec![];
        let mut cursor = goal;
        let mut labels = self.quantified.as_slice();
        while !labels.is_empty() && cursor != due {
            let step = &self.goals[cursor.0].from;
            let parent = match step {
                From::Itself(Some(Part { of, .. }))
                | From::Known { of, .. }
                | From::Rewritten { of, .. }
                    if of.0 < cursor.0 =>
                {
                    *of
                }
                _ => {
                    labels = &[];
                    break;
                }
            };
            path.push(step);
            cursor = parent;
        }
        for step in path.into_iter().rev() {
            match (step, labels.split_first()) {
                (From::Known { .. }, _) => {}
                (
                    From::Itself(Some(Part {
                        is: PartKind::Rest(x, _),
                        ..
                    })),
                    Some((label, rest)),
                ) => {
                    self.names.insert(x.clone(), label.clone());
                    labels = rest;
                }
                _ => {
                    labels = &[];
                    break;
                }
            }
        }
        let advice = search::quantified_advice(self.logic.st, &l, want, |x| {
            show::local_name(&self.names, x)
        });
        let mut show = show::Show::new(&mut self.logic, l, &mut self.names, labels);
        let want = show.goal(want);
        let known = facts.iter().filter_map(|f| show.fact(f.says));
        let known: Vec<String> = known.collect();
        let mut notes = vec![];
        if !known.is_empty() {
            let known: Vec<String> = known.iter().rev().map(|f| format!("`{f}`")).collect();
            notes.push(format!("known here: {}", known.join(", ")));
        }
        notes.extend(advice.map(|text| format!("{text}.")));
        let e = Unfound {
            hole: self.hole,
            code: crate::codes::PROOF_NOT_FOUND.0,
            message: "the strategy found no proof".into(),
            label: match step {
                Some(step) => format!("`{step}` could not prove `{want}`"),
                None => format!("nothing tried to prove `{want}`"),
            },
            notes,
            help: match step {
                Some("compute") => "`compute` evaluates the goal alone, and uses no facts. `check` uses them, as `_` does.",
                _ => "Add a step that brings the goal closer to what is known, or prove what is missing as a lemma and name it with `names!`.",
            }
            .into(),
        };
        (want, e)
    }

    // ---- goals ----

    fn goal(&mut self, goal: Goal) -> GoalId {
        self.goals.push(goal);
        GoalId(self.goals.len() - 1)
    }

    fn fresh(&mut self) -> String {
        self.fresh += 1;
        format!("{NEW}{}", self.fresh)
    }

    /// `of` after the rewrite `r` of its proposition by `by`.
    fn rewritten(&mut self, of: GoalId, by: Equation, r: term::Rewrite) -> GoalId {
        let goal = &self.goals[of.0];
        let goal = Goal {
            l: goal.l.clone(),
            added: goal.added.clone(),
            want: r.result,
            from: From::Rewritten { of, step: (r, by) },
        };
        self.goal(goal)
    }

    /// `of` with these facts as well.
    fn with_facts(&mut self, of: GoalId, facts: Vec<Fact>) -> GoalId {
        if facts.is_empty() {
            return of;
        }
        let mut l = (*self.goals[of.0].l).clone();
        let mut added = self.goals[of.0].added.clone();
        let mut named = vec![];
        for f in facts {
            let x = self.fresh();
            let says = self.logic.named(&l, f.says);
            l.push((x.clone(), prop(says)));
            added.push(Fact {
                says: f.says,
                proof: mk::var(self.logic.st, &x),
            });
            named.push((x, f.says, f.proof));
        }
        let want = self.goals[of.0].want;
        self.goal(Goal {
            l: Rc::new(l),
            added,
            want,
            from: From::Known { of, facts: named },
        })
    }

    /// A part of `of`: `want`, where `x` has the type `ty` as well.
    fn part(&mut self, of: GoalId, is: PartKind, want: Tm, x: Option<(String, Tm)>) -> GoalId {
        let goal = &self.goals[of.0];
        let (mut l, mut added) = (goal.l.clone(), goal.added.clone());
        if let Some((x, ty)) = x {
            let mut wider = (*l).clone();
            if self.logic.is_prop(&l, ty) {
                added.push(Fact {
                    says: self.logic.settle(ty),
                    proof: mk::var(self.logic.st, &x),
                });
            }
            wider.push((x, prop(self.logic.named(&l, ty))));
            l = Rc::new(wider);
        }
        self.goal(Goal {
            l,
            added,
            want,
            from: From::Itself(Some(Part { of, is })),
        })
    }

    fn proves(&mut self, goal: GoalId, proof: Tm) -> bool {
        let goal = &self.goals[goal.0];
        self.logic.has_type(&goal.l, proof, goal.want)
    }

    /// The goal that a proof of `goal` proves in the end, and its proof.
    fn finish(&mut self, mut goal: GoalId, mut proof: Tm) -> R<(GoalId, Tm)> {
        let st = &mut *self.logic.st;
        loop {
            match &self.goals[goal.0].from {
                From::Itself(_) => return Ok((goal, proof)),
                From::Rewritten { of, step } => {
                    let (rewrite, by) = step;
                    proof = rewrite.back(st, by, proof);
                    goal = *of;
                }
                From::Known { of, facts } => {
                    proof = within(st, proof, facts).ok_or(Stop::Broken("a proof of this form"))?;
                    goal = *of;
                }
            }
        }
    }

    /// The facts of `goal`, the oldest first.
    fn facts_of(&mut self, goal: GoalId) -> Vec<Fact> {
        let mut all = (*self.known()).clone();
        all.extend(&self.goals[goal.0].added);
        all
    }

    /// The facts of the context of the proof.
    fn known(&mut self) -> Rc<Vec<Fact>> {
        if let Some(known) = &self.known {
            return known.clone();
        }
        let l = self.goals[0].l.clone();
        let mut known = vec![];
        for (x, ty) in l.iter() {
            // what elaboration notes for itself
            if [search::END_FACT, search::CONTINUED_FACT]
                .iter()
                .any(|p| x.starts_with(p))
            {
                continue;
            }
            if let Some(p) = prop_of(ty)
                && !is_const(self.logic.st, p, "True")
                && self.logic.is_prop(&l, p)
            {
                known.push(Fact {
                    says: self.logic.read(&l, p),
                    proof: mk::var(self.logic.st, x),
                });
            }
        }
        let known = Rc::new(known);
        self.known = Some(known.clone());
        known
    }

    /// Whether every variable of `t` is one of `goal`.
    fn in_scope(&self, goal: GoalId, t: Tm) -> bool {
        self.logic.covers(&self.goals[goal.0].l, t)
    }

    // ---- finding ----

    /// What the search for a hole costs, by the terms it reads.
    fn charge_search(&mut self, m: &mut Machine, goal: GoalId) -> R<()> {
        let goal = &self.goals[goal.0];
        let mut read = self.weight + self.logic.size(goal.want);
        for fact in &goal.added {
            read += self.logic.size(fact.says);
        }
        m.charge(1000 + 10 * read)
    }

    /// A proof of `want` as `_` finds it where `goal` stands.
    fn check(&mut self, l: &Context, want: Tm) -> Option<Tm> {
        let want = self.logic.named(l, want);
        let (k, st) = (self.logic.k, &mut *self.logic.st);
        self.search.check(k, st, l, &prop(want)).or_else(|| {
            // Substitution can make a transparent predicate an implication
            // whose conclusion is one of its premises.
            let body = search::unfold_predicate(k, st, l, want)?;
            if !matches!(st.tm_view(body), View::Pi { .. }) {
                return None;
            }
            self.search.check(k, st, l, &prop(body))
        })
    }

    /// The value of the condition `t`, and the proof of `t = value`.
    fn decided(&mut self, m: &mut Machine, goal: GoalId, t: Tm) -> R<Option<(bool, Tm)>> {
        if !closed(self.logic.st, t) || !self.in_scope(goal, t) {
            return Ok(None);
        }
        for fact in self.facts_of(goal).into_iter().rev() {
            if let Some(e) = equation(self.logic.st, fact)
                && let Some(value) = bool_value(self.logic.st, e.right)
                && self.logic.alike(e.left, t)
            {
                return Ok(Some((value, fact.proof)));
            }
        }
        let l = self.goals[goal.0].l.clone();
        for value in [true, false] {
            self.charge_search(m, goal)?;
            let want = bool_eq(self.logic.st, t, value);
            if let Some(proof) = self.check(&l, want) {
                return Ok(Some((value, proof)));
            }
        }
        Ok(None)
    }

    fn gives(&mut self, name: usize) -> R<Rc<Gives>> {
        if let Some(gives) = self.gives.get(name).cloned().flatten() {
            return Ok(gives);
        }
        let broken = || Stop::Broken("a name that gives nothing");
        let given = *self.given.get(name).ok_or_else(broken)?;
        let (path, args) = mk::spine(self.logic.st, given);
        let gives = if let [_, _, _, decider @ ..] = args.as_slice() {
            let decider = decider.first().map(|d| self.defines(*d));
            Gives::Definition(self.defines(given)?, decider.transpose()?)
        } else {
            let states = self.logic.declared(path).ok_or_else(broken)?;
            Gives::Lemma(self.rule(path, states))
        };
        let gives = Rc::new(gives);
        self.gives[name] = Some(gives.clone());
        Ok(gives)
    }

    /// The definition that a request names with how it opens.
    fn defines(&mut self, given: Tm) -> R<Defines> {
        let broken = || Stop::Broken("a definition that does not open");
        let (path, args) = mk::spine(self.logic.st, given);
        let [proof, arity, recursive, ..] = args[..] else {
            return Err(broken());
        };
        let number = |t| match self.logic.st.tm_view(t) {
            View::Nat { n } => self.logic.st.digits(n).parse().ok(),
            _ => None,
        };
        let numbers = number(arity).zip(number(recursive));
        let (arity, recursive): (usize, usize) = numbers.ok_or_else(broken)?;
        let opens = if is_const(self.logic.st, proof, "Eq.refl") {
            let name = mk::as_const(self.logic.st, path).map(str::to_string);
            let value = self.value_of(&name.ok_or_else(broken)?);
            let value = value.ok_or_else(broken)?;
            let recursive = recursive != 0;
            Some(Opening::Body { value, recursive })
        } else {
            // a fn with a measure may be without its equation
            let states = self.logic.declared(proof);
            states.and_then(|states| self.states(path, arity, proof, states))
        };
        Ok(Defines {
            path,
            arity,
            opens,
            proof,
        })
    }

    /// The value of the definition `name`.
    fn value_of(&mut self, name: &str) -> Option<Tm> {
        let body = self.logic.k.body_of(self.logic.st, name)?;
        Some(c::kernel::embed(self.logic.st, &body))
    }

    /// How `proof`, of the proposition `states`, opens a call of the
    /// definition `path`.
    fn states(&mut self, path: Tm, arity: usize, proof: Tm, states: Tm) -> Option<Opening> {
        // one that recurses has parameters
        if let Some(("Eq", levels, args)) = spine(self.logic.st, states)
            && let (&[level], &[ty, _, value]) = (levels.as_slice(), args.as_slice())
            && arity > 0
        {
            return Some(Opening::Fn(Defined {
                proof,
                ty,
                value,
                level,
            }));
        }
        let mut equation = states;
        while let Some((_, inner)) = pi(self.logic.st, equation) {
            equation = inner;
        }
        let (_, _, right) = super::term::equation(self.logic.st, equation)?;
        let name = super::fuel::body_name(mk::as_const(self.logic.st, path)?);
        let mut body = None;
        if head_const(self.logic.st, right) == Some(&name) {
            body = Some((konst(self.logic.st, &name), self.value_of(&name)?));
        }
        Some(Opening::Call {
            proof,
            states,
            body,
        })
    }

    fn rule(&mut self, lemma: Tm, says: Tm) -> Rule {
        let mut l = vec![];
        let mut binders: Vec<Binder> = vec![];
        let mut states = says;
        while let Some((ty, body)) = pi(self.logic.st, states) {
            let x = self.fresh();
            let var = mk::var(self.logic.st, &x);
            let premise = self.logic.is_prop_under(&l, ty);
            states = instantiate(self.logic.st, body, var);
            l.push((x, prop(ty)));
            binders.push(Binder { var, ty, premise });
        }
        let states = Fact {
            says: self.logic.settle(states),
            proof: lemma,
        };
        let states = equation(self.logic.st, states).map(|e| (e.at, e.left, e.right));
        let mut any = vec![];
        let states = states.filter(|(_, left, right)| {
            let st = &mut *self.logic.st;
            let premises = binders.iter().filter(|b| b.premise).map(|b| b.ty);
            let read: Vec<Tm> = premises.chain([*left, *right]).collect();
            for b in binders.iter().filter(|b| !b.premise) {
                if occurs(st, b.var, *left) {
                    continue;
                }
                if read.iter().any(|t| occurs(st, b.var, *t)) {
                    return false;
                }
                let ty = replaced(st, b.ty, &any);
                match any_type(st, ty) {
                    Some(value) => any.push((b.var, value)),
                    None => return false,
                }
            }
            true
        });
        Rule {
            lemma,
            says,
            binders,
            states,
            any,
        }
    }

    /// The equation of `name` whose left side is `t`, where `goal` stands.
    fn equation(
        &mut self,
        m: &mut Machine,
        goal: GoalId,
        name: usize,
        t: Tm,
    ) -> R<Option<Equation>> {
        let gives = self.gives(name)?;
        if let Gives::Lemma(rule) = &*gives {
            if let Some((name, head, us)) = rule.polymorphic_head(self.logic.st)
                && let Some((target, vs, _)) = spine(self.logic.st, t)
                && head == target
                && us != vs
                && us.len() == vs.len()
            {
                let name = name.to_owned();
                let lemma = mk::c(self.logic.st, &name, &vs);
                if let Some(says) = self.logic.declared(lemma) {
                    let actual = self.rule(lemma, says);
                    return self.applied(m, goal, &actual, t);
                }
            }
            return self.applied(m, goal, rule, t);
        }
        let l = self.goals[goal.0].l.clone();
        Ok(gives.defines().find_map(|of| self.opened(&l, of, t)))
    }

    /// One layer of `t`, where it is a call of the definition `of`.
    fn opened(&mut self, l: &Context, of: Defines, t: Tm) -> Option<Equation> {
        let Defines {
            path,
            arity,
            opens,
            proof,
        } = of;
        let (f, args) = mk::spine(self.logic.st, t);
        if !same_definition(self.logic.st, f, path)
            || args.len() != arity
            || !closed(self.logic.st, t)
            || !self.logic.covers(l, t)
        {
            return None;
        }
        let at = self.logic.at(l, t)?;
        // A generic equation has no type until the call supplies its levels.
        let opens = opens.or_else(|| {
            let (_, levels, _) = spine(self.logic.st, f)?;
            if levels.is_empty() {
                return None;
            }
            let name = mk::as_const(self.logic.st, proof)?.to_owned();
            let proof = mk::c(self.logic.st, &name, &levels);
            let states = self.logic.declared(proof)?;
            self.states(f, arity, proof, states)
        });
        let (right, proof) = match opens? {
            Opening::Body { value, recursive } => {
                let (_, us, _) = spine(self.logic.st, f)?;
                let value = c::instantiate_levels(self.logic.st, value, &us)?;
                let layer = self.logic.layer(f, value, &args);
                if recursive && !layer.taken {
                    return None;
                }
                (layer.body, at.refl(self.logic.st, t))
            }
            Opening::Fn(def) => {
                let recursion = opening::recursion(self.logic.st);
                let layer = self.logic.layer(recursion, def.value, &args);
                if !layer.taken {
                    return None;
                }
                opening::recursive_equation(self.logic.st, def, f, &args, at, layer.body)?
            }
            Opening::Call {
                proof,
                states,
                body,
            } => {
                let mut states = states;
                for a in &args {
                    let (_, body) = pi(self.logic.st, states)?;
                    states = instantiate(self.logic.st, body, *a);
                }
                let (_, _, right) = super::term::equation(self.logic.st, states)?;
                let layer = match body {
                    Some((name, value)) => {
                        let args = arguments(self.logic.st, right);
                        self.logic.layer(name, value, &args)
                    }
                    None => self.logic.layer(f, right, &[]),
                };
                (layer.body, apps(self.logic.st, proof, &args))
            }
        };
        Some(Equation {
            at,
            left: t,
            right: self.logic.settle(right),
            proof,
        })
    }

    /// The equation of a lemma at the arguments that make its left side
    /// `t`, where `check` proves what it needs of them.
    fn applied(
        &mut self,
        m: &mut Machine,
        goal: GoalId,
        rule: &Rule,
        t: Tm,
    ) -> R<Option<Equation>> {
        let Some((at, left, right)) = rule.states else {
            return Ok(None);
        };
        let mut values = vec![];
        if !self
            .logic
            .matches(left, t, &rule.binders, false, &mut values)
            || !closed(self.logic.st, t)
            || !self.in_scope(goal, t)
        {
            return Ok(None);
        }
        let l = self.goals[goal.0].l.clone();
        let mut set: Vec<(Tm, Tm)> = vec![];
        for b in &rule.binders {
            let value = if b.premise {
                self.charge_search(m, goal)?;
                let needs = replaced(self.logic.st, b.ty, &set);
                let needs = self.logic.settle(needs);
                self.check(&l, needs)
            } else {
                let mut values = values.iter().chain(&rule.any);
                values.find(|(x, _)| *x == b.var).map(|(_, v)| *v)
            };
            let Some(value) = value else {
                return Ok(None);
            };
            set.push((b.var, value));
        }
        let right = replaced(self.logic.st, right, &set);
        let args: Vec<Tm> = set.iter().map(|(_, v)| *v).collect();
        let ty = replaced(self.logic.st, at.ty, &set);
        Ok(Some(Equation {
            at: At { ty, ..at },
            left: t,
            right: self.logic.settle(right),
            proof: apps(self.logic.st, rule.lemma, &args),
        }))
    }

    /// The first rewrite that applies to `t` where `goal` stands, by one of
    /// `names`, or where `ifs` by the value of an `if`'s condition.
    fn first(
        &mut self,
        m: &mut Machine,
        goal: GoalId,
        names: &[usize],
        undecided: Option<&mut Vec<Tm>>,
        t: Tm,
    ) -> R<Option<(Equation, term::Rewrite)>> {
        m.charge(self.logic.size(t))?;
        // every part that could be rewritten, in order: whether it can is
        // for the search to say, which needs all of `self`
        let l = self.goals[goal.0].l.clone();
        let gives = names.iter().map(|n| Ok((*n, self.gives(*n)?)));
        let gives: Vec<_> = gives.collect::<R<_>>()?;
        let mut parts: Vec<(Tm, Option<usize>)> = vec![];
        let ifs = undecided.is_some();
        self.logic.first(t, &mut |logic, t| {
            if ifs && let Some((c, _, _)) = conditional(logic.st, t) {
                parts.push((c, None));
            }
            for (n, gives) in &gives {
                let may = match &**gives {
                    Gives::Definition(..) => {
                        let (f, args) = mk::spine(logic.st, t);
                        (gives.defines()).any(|of| {
                            same_definition(logic.st, f, of.path) && args.len() == of.arity
                        })
                    }
                    Gives::Lemma(rule) => rule.states.is_some_and(|(_, left, _)| {
                        logic.matches(left, t, &rule.binders, false, &mut vec![])
                    }),
                };
                if may {
                    parts.push((t, Some(*n)));
                }
            }
            None::<()>
        });
        let mut none = vec![];
        let undecided = undecided.unwrap_or(&mut none);
        for (part, name) in parts {
            if let Some(name) = name {
                if let Some(e) = self.equation(m, goal, name, part)?
                    && let Some(r) = self.logic.rewrite(&l, t, &e)
                {
                    return Ok(Some((e, r)));
                }
                continue;
            }
            if undecided.contains(&part) {
                continue;
            }
            match self.decided(m, goal, part)? {
                Some((value, proof)) => {
                    let known = condition(self.logic.st, part, value, proof);
                    if let Some(r) = self.logic.decide(&l, t, &known) {
                        return Ok(Some((known, r)));
                    }
                }
                None => undecided.push(part),
            }
        }
        Ok(None)
    }

    /// `goal` rewritten by `e`, where it can be.
    fn swap(&mut self, goal: GoalId, e: Equation) -> GoalId {
        if !self.in_scope(goal, e.proof) || !self.in_scope(goal, e.right) {
            return goal;
        }
        let (l, want) = (self.goals[goal.0].l.clone(), self.goals[goal.0].want);
        match self.logic.rewrite(&l, want, &e) {
            Some(r) => self.rewritten(goal, e, r),
            None => goal,
        }
    }

    fn open(&mut self, m: &mut Machine, mut goal: GoalId, names: &[usize]) -> R<GoalId> {
        for name in names {
            let want = self.goals[goal.0].want;
            let Some((e, r)) = self.first(m, goal, &[*name], None, want)? else {
                continue;
            };
            goal = self.rewritten(goal, e, r);
            // the fn's decider at the arguments, or the fn at the decider's
            let (f, args) = mk::spine(self.logic.st, e.left);
            for of in self.gives(*name)?.defines() {
                if same_definition(self.logic.st, f, of.path) {
                    continue;
                }
                let l = self.goals[goal.0].l.clone();
                let call = apps(self.logic.st, of.path, &args);
                if let Some(e) = self.opened(&l, of, call) {
                    goal = self.swap(goal, e);
                }
            }
        }
        Ok(goal)
    }

    fn simplify(&mut self, m: &mut Machine, mut goal: GoalId, names: &[usize]) -> R<GoalId> {
        let mut undecided = vec![];
        for _ in 0..SIMPLIFY {
            let want = self.goals[goal.0].want;
            let Some((e, r)) = self.first(m, goal, names, Some(&mut undecided), want)? else {
                break;
            };
            goal = self.rewritten(goal, e, r);
        }
        Ok(goal)
    }

    fn learn(&mut self, m: &mut Machine, goal: GoalId, names: &[usize]) -> R<GoalId> {
        let mut undecided = vec![];
        let mut learnt = vec![];
        for mut fact in self.facts_of(goal) {
            let mut changed = false;
            for _ in 0..LEARN {
                // a fact does not decide its own condition
                let says = fact.says;
                let Some((e, r)) = self.first(m, goal, names, Some(&mut undecided), says)? else {
                    break;
                };
                fact = moved(self.logic.st, fact, &e, r);
                changed = true;
            }
            if changed && !is_const(self.logic.st, fact.says, "True") {
                learnt.push(fact);
            }
        }
        Ok(self.with_facts(goal, learnt))
    }

    fn substitute(&mut self, mut goal: GoalId) -> GoalId {
        for fact in self.facts_of(goal).into_iter().rev() {
            if let Some(e) = equation(self.logic.st, fact) {
                goal = self.swap(goal, e);
            }
        }
        goal
    }

    fn case(&mut self, goal: GoalId, c: Tm, holds: bool) -> Option<GoalId> {
        let l = self.goals[goal.0].l.clone();
        let of = konst(self.logic.st, "Bool");
        if !closed(self.logic.st, c) || !self.in_scope(goal, c) || !self.logic.has_type(&l, c, of) {
            return None;
        }
        let x = self.fresh();
        let st = &mut *self.logic.st;
        let (says, proof) = (bool_eq(st, c, holds), mk::var(st, &x));
        let known = condition(st, c, holds, proof);
        let want = self.goals[goal.0].want;
        let kind = PartKind::Case(c, holds, x.clone());
        let part = self.part(goal, kind, want, Some((x, says)));
        Some(match self.logic.decide(&l, want, &known) {
            Some(r) => self.rewritten(part, known, r),
            None => part,
        })
    }

    fn half(&mut self, goal: GoalId, first: bool) -> Option<GoalId> {
        let Some(("And", _, args)) = spine(self.logic.st, self.goals[goal.0].want) else {
            return None;
        };
        let want = args[usize::from(!first)];
        Some(self.part(goal, PartKind::Half(first), want, None))
    }

    fn rest(&mut self, goal: GoalId) -> Option<GoalId> {
        let (domain, body) = pi(self.logic.st, self.goals[goal.0].want)?;
        let x = self.fresh();
        let var = mk::var(self.logic.st, &x);
        let want = instantiate(self.logic.st, body, var);
        let kind = PartKind::Rest(x.clone(), domain);
        Some(self.part(goal, kind, want, Some((x, domain))))
    }

    /// The proof of `goal` from those of all its parts.
    fn whole(&mut self, goal: GoalId, parts: &[(GoalId, Tm)]) -> R<Tm> {
        let mut kinds = vec![];
        for (part, proof) in parts {
            match &self.goals[part.0].from {
                From::Itself(Some(Part { of, is })) if *of == goal => {
                    kinds.push((is.clone(), *proof));
                }
                _ => return Err(Stop::Elsewhere),
            }
        }
        let want = self.goals[goal.0].want;
        let st = &mut *self.logic.st;
        let under = |st: &mut Store, x: &str, ty: Tm, proof: Tm| {
            let body = bind_var(st, proof, x).ok_or(Stop::Broken("a proof of this form"))?;
            Ok(mk::lam(st, ty, body))
        };
        match kinds.as_slice() {
            [
                (PartKind::Case(c, true, x), yes),
                (PartKind::Case(d, false, y), no),
            ] if c == d => {
                let [holds, fails] = [true, false].map(|value| bool_eq(st, *c, value));
                let (yes, no) = (under(st, x, holds, *yes)?, under(st, y, fails, *no)?);
                Ok(broad::by_value(st, *c, want, no, yes))
            }
            [
                (PartKind::Half(true), first),
                (PartKind::Half(false), second),
            ] => {
                let [p, q] = args_of(st, want, "And").ok_or(Stop::Elsewhere)?;
                Ok(tm!(st, ["And.intro" p q (*first) (*second)]))
            }
            [(PartKind::Rest(x, ty), rest)] => under(st, x, *ty, *rest),
            _ => Err(Stop::Elsewhere),
        }
    }

    // ---- values ----

    fn at(&self, name: &str) -> String {
        format!("{}{name}", self.module)
    }

    fn later(&mut self, m: &mut Machine, what: Later) -> Thunk {
        self.later.push(what);
        m.later(self.later.len() as u32 - 1)
    }

    /// A value of `std::proof` that is number `id` in its table here.
    fn made(&mut self, m: &mut Machine, name: &str, mut fields: Vec<Thunk>, id: usize) -> Value {
        let n = m.number(id.into());
        fields.push(m.done(n));
        m.data(&self.at(name), &fields, Some(id as u32))
    }

    fn goal_value(&mut self, m: &mut Machine, id: GoalId) -> Value {
        let want = self.goals[id.0].want;
        let fields = vec![
            self.later(m, Later::Term(want)),
            self.later(m, Later::Facts(id)),
        ];
        self.made(m, "Goal.mk", fields, id.0)
    }

    fn fact_value(&mut self, m: &mut Machine, fact: Fact) -> Value {
        let says = self.later(m, Later::Term(fact.says));
        self.facts.push(fact);
        self.made(m, "Fact.mk", vec![says], self.facts.len() - 1)
    }

    fn equation_value(&mut self, m: &mut Machine, e: Equation) -> Value {
        self.equations.push(e);
        self.made(m, "Equation.mk", vec![], self.equations.len() - 1)
    }

    /// Which of its table a value is.
    fn id(&self, m: &Machine, t: Thunk) -> R<usize> {
        match m.read_data(t)? {
            (_, _, Some(id)) => Ok(id as usize),
            _ => Err(Stop::Broken("a value that no step made")),
        }
    }

    fn names(&self, m: &Machine, t: Thunk) -> R<Vec<usize>> {
        let list = self.list(m, t)?;
        list.into_iter().map(|t| self.name(m, t)).collect()
    }

    fn name(&self, m: &Machine, t: Thunk) -> R<usize> {
        let (_, fields, _) = m.read_data(t)?;
        let n = m.read_number(fields[0])?;
        usize::try_from(n).map_err(|_| Stop::Broken("a name of this number"))
    }

    fn list(&self, m: &Machine, mut t: Thunk) -> R<Vec<Thunk>> {
        let mut out = vec![];
        while let (_, &[x, rest], _) = m.read_data(t)? {
            out.push(x);
            t = rest;
        }
        Ok(out)
    }

    /// The term that `t` describes; none for one that has no type.
    fn term(&mut self, m: &Machine, l: &Context, t: Thunk) -> R<Option<Tm>> {
        let (constructor, fields, host) = m.read_data(t)?;
        if let Some(id) = host {
            return match &self.later[id as usize] {
                Later::Term(t) => Ok(Some(*t)),
                Later::Facts(_) => Err(Stop::Broken("a list that is no term")),
            };
        }
        let index =
            |i: usize| -> R<Option<usize>> { Ok(usize::try_from(m.read_number(fields[i])?).ok()) };
        let form = match constructor.rsplit('.').next().unwrap_or_default() {
            "Local" => index(0)?
                .and_then(|i| self.goals.iter().find_map(|g| g.l.get(i)))
                .map(|(x, _)| Form::Local(self.logic.st.sym(x))),
            "Bound" => index(0)?
                .and_then(|i| u32::try_from(i).ok().filter(|i| *i < PAYLOADS))
                .map(Form::Bound),
            "Number" => {
                let n = m.read_number(fields[0])?.to_string();
                Some(Form::Number(self.logic.st.numeral(&n)))
            }
            "Name" => {
                let id = self.id(m, fields[0])?;
                Some(Form::Name(self.symbols[id]))
            }
            "Unlisted" => match index(0)?.and_then(|i| self.later.get(i)) {
                Some(Later::Term(t)) => return Ok(Some(*t)),
                _ => None,
            },
            other => {
                let mut parts = vec![];
                for t in fields {
                    match self.term(m, l, *t)? {
                        Some(t) => parts.push(t),
                        None => return Ok(None),
                    }
                }
                match (other, <[Tm; 2]>::try_from(parts)) {
                    ("Call", Ok([f, a])) => Some(Form::Call(f, a)),
                    ("Same", Ok([a, b])) => Some(Form::Same(a, b)),
                    ("Both", Ok([p, q])) => Some(Form::Both(p, q)),
                    ("Forall", Ok([a, p])) => Some(Form::Forall(a, p)),
                    ("If", Err(parts)) => match <[Tm; 3]>::try_from(parts) {
                        Ok([c, yes, no]) => Some(Form::If(c, yes, no)),
                        Err(_) => None,
                    },
                    _ => None,
                }
            }
        };
        Ok(form.and_then(|form| self.logic.build(l, form)))
    }

    /// `t` as a value, one layer of it.
    fn term_value(&mut self, m: &mut Machine, id: u32, t: Tm) -> Value {
        let number = |m: &mut Machine, n: usize| {
            let n = m.number(n.into());
            vec![m.done(n)]
        };
        let mut parts = vec![];
        let (name, fields) = match self.logic.form(t) {
            Form::Local(x) => {
                let x = self.logic.st.name(x);
                let mut goals = self.goals.iter().rev();
                match goals.find_map(|g| g.l.iter().position(|(y, _)| x == y)) {
                    Some(i) => ("Local", number(m, i)),
                    None => ("Unlisted", number(m, id as usize)),
                }
            }
            Form::Bound(i) => ("Bound", number(m, i as usize)),
            Form::Number(n) => {
                let n = self.logic.st.digits(n).parse().unwrap_or_default();
                let n = m.number(n);
                ("Number", vec![m.done(n)])
            }
            Form::Name(t) => {
                let known = self.symbols.iter().position(|s| *s == t);
                let id = known.unwrap_or_else(|| {
                    self.symbols.push(t);
                    self.symbols.len() - 1
                });
                let symbol = self.made(m, "Symbol.mk", vec![], id);
                ("Name", vec![m.done(symbol)])
            }
            Form::Unlisted => ("Unlisted", number(m, id as usize)),
            Form::Call(f, a) => {
                parts = vec![f, a];
                ("Call", vec![])
            }
            Form::Same(a, b) => {
                parts = vec![a, b];
                ("Same", vec![])
            }
            Form::If(c, yes, no) => {
                parts = vec![c, yes, no];
                ("If", vec![])
            }
            Form::Both(p, q) => {
                parts = vec![p, q];
                ("Both", vec![])
            }
            Form::Forall(a, p) => {
                parts = vec![a, p];
                ("Forall", vec![])
            }
        };
        let parts = parts.into_iter().map(|t| self.later(m, Later::Term(t)));
        let fields: Vec<Thunk> = fields.into_iter().chain(parts).collect();
        m.data(&self.at(&format!("Term.{name}")), &fields, Some(id))
    }
}

/// The equation that `fact` states, where it states one.
fn equation(st: &mut Store, fact: Fact) -> Option<Equation> {
    if let View::IsBool { t, value } = st.tm_view(fact.says) {
        return Some(condition(st, t, value, fact.proof));
    }
    // a rewrite is at a type of the program, or at `Prop`
    let (at, left, right) = super::term::equation(st, fact.says)?;
    Some(Equation {
        at,
        left,
        right,
        proof: fact.proof,
    })
}

/// `c = value`, by `proof`.
fn condition(st: &mut Store, c: Tm, value: bool, proof: Tm) -> Equation {
    Equation {
        at: At::data(konst(st, "Bool")),
        left: c,
        right: bool_const(st, value),
        proof,
    }
}

/// `fact` after the rewrite `r` of what it says by `e`.
fn moved(st: &mut Store, fact: Fact, e: &Equation, r: term::Rewrite) -> Fact {
    Fact {
        says: r.result,
        proof: r.forward(st, e, fact.proof),
    }
}

const SOME: &str = "foundation::option::Option.model.Some";
const NONE: &str = "foundation::option::Option.model.None";

fn option(m: &mut Machine, v: Option<Value>) -> Value {
    match v {
        Some(v) => {
            let v = m.done(v);
            m.data(SOME, &[v], None)
        }
        None => m.data(NONE, &[], None),
    }
}

impl run::Host for Host<'_, '_> {
    fn step(&self, name: &str) -> Option<usize> {
        let name = name.strip_prefix(self.module.as_str())?;
        let mut steps = STEPS.iter();
        steps.find(|(_, path, _)| *path == name).map(|s| s.2)
    }

    fn call(&mut self, m: &mut Machine, name: &str, args: List) -> R<Value> {
        let args = m.items(args).to_vec();
        let name = name.strip_prefix(self.module.as_str()).unwrap_or(name);
        let mut about = 0;
        if name != "same" {
            about = self.id(m, args[0])?;
        }
        if let Some(step) = name.strip_prefix("Goal::") {
            return self.goal_step(m, step, GoalId(about), &args[1..]);
        }
        // a term beside a fact or alone has every local there is
        let last = self.goals.last().map(|g| g.l.clone()).unwrap_or_default();
        match (name, args.as_slice()) {
            ("same", &[a, b]) => {
                let (a, b) = (self.term(m, &last, a)?, self.term(m, &last, b)?);
                let same = match (a, b) {
                    (Some(a), Some(b)) => {
                        m.charge(self.logic.size(a) + self.logic.size(b))?;
                        self.logic.alike(a, b)
                    }
                    _ => false,
                };
                Ok(m.boolean(same))
            }
            ("Fact::equation", _) => {
                let e = equation(self.logic.st, self.facts[about]);
                let e = e.map(|e| self.equation_value(m, e));
                Ok(option(m, e))
            }
            ("Fact::with", &[_, e]) => {
                let e = self.equations[self.id(m, e)?];
                let mut fact = self.facts[about];
                m.charge(self.logic.size(fact.says))?;
                if let Some(r) = self.logic.rewrite(&last, fact.says, &e) {
                    fact = moved(self.logic.st, fact, &e, r);
                }
                Ok(self.fact_value(m, fact))
            }
            ("Fact::specialize", &[_, t]) => {
                let fact = self.facts[about];
                let t = self.term(m, &last, t)?;
                let fact = t.and_then(|t| {
                    let (domain, body) = pi(self.logic.st, fact.says)?;
                    if self.logic.is_prop(&last, domain) || !self.logic.has_type(&last, t, domain) {
                        return None;
                    }
                    let says = instantiate(self.logic.st, body, t);
                    Some(Fact {
                        says: self.logic.settle(says),
                        proof: mk::app(self.logic.st, fact.proof, t),
                    })
                });
                let fact = fact.map(|f| self.fact_value(m, f));
                Ok(option(m, fact))
            }
            _ => Err(Stop::Broken("a step that this compiler does not have")),
        }
    }

    fn value(&mut self, m: &mut Machine, id: u32) -> R<Value> {
        match &self.later[id as usize] {
            Later::Term(t) => {
                let t = *t;
                Ok(self.term_value(m, id, t))
            }
            Later::Facts(goal) => {
                let mut list = m.data("List.Nil", &[], None);
                for fact in self.facts_of(*goal) {
                    m.charge(1)?;
                    let fact = self.fact_value(m, fact);
                    let fields = [m.done(fact), m.done(list)];
                    list = m.data("List.Cons", &fields, None);
                }
                Ok(list)
            }
        }
    }

    fn local(&mut self, id: u32) -> R<Term> {
        let l = self.goals[0].l.clone();
        let outer = &self.logic.outer;
        let Some(id) = (id as usize).checked_sub(outer.len()) else {
            return Err(Stop::Unknown(outer[id as usize].0.clone()));
        };
        let (x, ty) = &l[id];
        if let c::LogicalTy::Defined { value, .. } = ty {
            return self.lowered(&l[..id], *value);
        }
        Err(Stop::Unknown(x.clone()))
    }

    fn body(&mut self, name: &str) -> R<Term> {
        let mut body = None;
        if self.runs(name) {
            body = self.logic.k.body_of(self.logic.st, name);
        }
        body.ok_or_else(|| Stop::Closed(name.to_string()))
    }

    fn constructors(&mut self, ty: &str) -> Option<Rc<Constructors>> {
        let ty = self.logic.st.sym(ty);
        self.logic.constructors(ty)
    }
}

impl Host<'_, '_> {
    fn goal_step(&mut self, m: &mut Machine, step: &str, goal: GoalId, args: &[Thunk]) -> R<Value> {
        let l = self.goals[goal.0].l.clone();
        let next = match (step, args) {
            ("check" | "compute" | "linear" | "search", _) => {
                let proof = self.finishing(m, step, goal, args)?;
                let proof = match proof {
                    Some(proof) => Some(self.proof_value(m, goal, proof)?),
                    None => None,
                };
                return Ok(option(m, proof));
            }
            ("open", &[names]) => {
                let names = self.names(m, names)?;
                self.open(m, goal, &names)?
            }
            ("simplify", &[names]) => {
                let names = self.names(m, names)?;
                self.simplify(m, goal, &names)?
            }
            ("learn", &[names]) => {
                let names = self.names(m, names)?;
                self.learn(m, goal, &names)?
            }
            ("substitute", _) => {
                m.charge(self.weight + self.logic.size(self.goals[goal.0].want))?;
                self.substitute(goal)
            }
            ("swap", &[e]) => {
                m.charge(self.logic.size(self.goals[goal.0].want))?;
                let e = self.equations[self.id(m, e)?];
                self.swap(goal, e)
            }
            ("have", &[f]) => {
                let fact = self.facts[self.id(m, f)?];
                if self.in_scope(goal, fact.proof) && self.in_scope(goal, fact.says) {
                    self.with_facts(goal, vec![fact])
                } else {
                    goal
                }
            }
            ("equation", &[name, t]) => {
                let name = self.name(m, name)?;
                let e = match self.term(m, &l, t)? {
                    Some(t) => self.equation(m, goal, name, t)?,
                    None => None,
                };
                let e = e.map(|e| self.equation_value(m, e));
                return Ok(option(m, e));
            }
            ("decided", &[c]) => {
                let bool_ty = konst(self.logic.st, "Bool");
                let e = match self.term(m, &l, c)? {
                    Some(c) if self.logic.has_type(&l, c, bool_ty) => {
                        let decided = self.decided(m, goal, c)?;
                        let st = &mut *self.logic.st;
                        decided.map(|(value, proof)| condition(st, c, value, proof))
                    }
                    _ => None,
                };
                let e = e.map(|e| self.equation_value(m, e));
                return Ok(option(m, e));
            }
            ("case" | "half" | "rest", _) => {
                let part = match (step, args) {
                    ("case", &[c, holds]) => {
                        let holds = m.read_data(holds)?.0 == "Bool.true";
                        let c = self.term(m, &l, c)?;
                        c.and_then(|c| self.case(goal, c, holds))
                    }
                    ("half", &[first]) => {
                        let first = m.read_data(first)?.0 == "Bool.true";
                        self.half(goal, first)
                    }
                    _ => self.rest(goal),
                };
                m.charge(self.logic.size(self.goals[goal.0].want))?;
                let part = part.map(|part| self.goal_value(m, part));
                return Ok(option(m, part));
            }
            ("whole", &[parts]) => {
                let parts = self.list(m, parts)?;
                if parts.is_empty() {
                    return Ok(option(m, None));
                }
                let parts = parts.into_iter().map(|p| Ok(self.proofs[self.id(m, p)?]));
                let parts: Vec<_> = parts.collect::<R<_>>()?;
                let proof = self.whole(goal, &parts)?;
                let proof = self.proof_value(m, goal, proof)?;
                return Ok(option(m, Some(proof)));
            }
            _ => return Err(Stop::Broken("a step that this compiler does not have")),
        };
        Ok(self.goal_value(m, next))
    }

    /// A step that proves `goal` or finds nothing.
    fn finishing(
        &mut self,
        m: &mut Machine,
        step: &str,
        goal: GoalId,
        args: &[Thunk],
    ) -> R<Option<Tm>> {
        self.charge_search(m, goal)?;
        let l = self.goals[goal.0].l.clone();
        let want = self.goals[goal.0].want;
        let (step, proof) = match step {
            "check" => ("check", self.check(&l, want)),
            "compute" => {
                let proof = by_compute(self.logic.k, self.logic.st, want);
                let proof = proof.filter(|p| self.logic.has_type(&l, *p, want));
                ("compute", proof)
            }
            "linear" => {
                let (k, st) = (self.logic.k, &mut *self.logic.st);
                let proof = linear::prove(k, st, &l, want);
                ("linear", proof.ok())
            }
            _ => {
                let names = self.names(m, args[0])?;
                ("search", self.broad(m, goal, &names)?)
            }
        };
        self.tried = Some((step, goal));
        debug_assert!(
            proof.is_none_or(|p| self.proves(goal, p)),
            "`{step}` proved something else: {:?}",
            proof.map(|p| c::tree::tree(self.logic.st, p))
        );
        Ok(proof)
    }

    fn proof_value(&mut self, m: &mut Machine, goal: GoalId, proof: Tm) -> R<Value> {
        let found = self.finish(goal, proof)?;
        self.proofs.push(found);
        Ok(self.made(m, "Proof.mk", vec![], self.proofs.len() - 1))
    }
}

/// A strategy names a declaration. Each call supplies its own levels.
fn same_definition(st: &proverb_store::terms::Store, a: Tm, b: Tm) -> bool {
    a == b
        || matches!((st.tm_view(a),st.tm_view(b)),
        (View::Const {name:x,..},View::Const {name:y,..}) if x==y)
}
