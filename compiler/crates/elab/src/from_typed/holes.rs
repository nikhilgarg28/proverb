//! The proofs a logic fn's body leaves to elaboration (`elab.hole`): a
//! call of a logic fn with `needs` whose proof is not written. Lowering
//! puts each as `let h : P := ?i in h`, the proposition `P` written where
//! the hole stands; the walk here opens every binder of the definition as
//! a named local, so the facts in scope at the hole (the fn's own
//! `needs`, the conditions of the `if`s around it) are a context the
//! search reads, and writes the proof found in place of the `let`.

use super::{laws, quotient, search, term};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::error::Why;
use proverb_core::chapter13::terms::{Terms, TmId, View, map_children, mk};
use proverb_core::chapter13::tree::Part;
use proverb_core::proof_kernel::{Term, WRONG_ENTRY, WRONG_PROOF};
use proverb_core::shared::SharedTm;
use proverb_store::terms::{PAYLOADS, Store};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

// The IDs belong to elaboration. The checker treats them solely as keys
// and checks every returned term. Current values and ordinary holes use
// the first range, half of the numbers that a hole can have in the store.
// A hole that a strategy fills is applied to its request
// (`super::strategy::request`).
pub(super) const LIMIT: u32 = PAYLOADS / 2;

/// A written proof met along the rewrites in force (`logic.rewrite.compare`):
/// its hole is filled from that proof alone, which a marker fact names
/// ([`super::search::WRITTEN_FACT`]).
pub(super) fn written_proof(id: u32) -> u32 {
    id | LIMIT
}

pub(super) fn is_written(id: u32) -> bool {
    id >= LIMIT
}

/// A hole of a logic fn's body: its id and the node that leaves it.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Hole {
    pub id: u32,
    pub node: proverb_typed::NodeId,
    /// The fn whose `needs` it proves, for the message.
    pub callee: String,
}

/// `let h : goal := hole in h`, the form of a hole whose type is `goal`.
pub(super) fn written(goal: c::TmTree, hole: c::TmTree) -> c::TmTree {
    c::TmTree::LetE {
        ty: Arc::new(goal),
        value: Arc::new(hole),
        body: Arc::new(c::TmTree::Bound { i: 0 }),
    }
}

/// `t` as [`written`] writes it: the hole's id, its goal, and the hole with
/// its request.
pub(super) fn as_written(t: &c::TmTree) -> Option<(u32, &c::TmTree, &c::TmTree)> {
    match t {
        c::TmTree::LetE { ty, value, body } if **body == (c::TmTree::Bound { i: 0 }) => {
            Some((value.hole()?, ty, value))
        }
        _ => None,
    }
}

/// [`as_written`] of a term of the store.
pub(super) fn hole_at(st: &Store, t: c::Tm) -> Option<(u32, c::Tm, c::Tm)> {
    match st.tm_view(t) {
        View::LetE { ty, value, body } if st.tm_view(body) == (View::Bound { i: 0 }) => {
            Some((c::terms::hole(st, value)?, ty, value))
        }
        _ => None,
    }
}

/// The proofs that the signature of a logic fn leaves to find
/// (`logic.prove.strategy`). Each becomes a definition of its own over
/// what is in scope where it stands, and the signature names that. So a
/// caller reads a signature with its proofs, and they are found once.
pub(super) struct SignatureProofs<'a> {
    pub path: &'a str,
    /// The generic binders, which are variables in a signature.
    pub generic: &'a [(String, c::TmTree)],
    pub found: Vec<SignatureProof>,
}

/// `name : ty := value`, the generic binders still variables in both.
pub(super) struct SignatureProof {
    pub name: String,
    pub ty: c::TmTree,
    pub value: c::TmTree,
    pub hole: Hole,
    /// How many binders it is over besides the generic ones.
    pub arity: usize,
}

const SIGNATURE_PROOF: &str = ".proof";

/// The logic fn whose signature the definition `name` is a proof of, or
/// itself.
pub(super) fn signature_of(name: &str) -> &str {
    match name.rsplit_once(SIGNATURE_PROOF) {
        Some((path, n)) if n.bytes().all(|b| b.is_ascii_digit()) => path,
        _ => name,
    }
}

impl SignatureProofs<'_> {
    /// `t`, a type in the signature under binders of the types `scope`,
    /// with each of its `holes` named, there and in `openings`.
    pub fn name(
        &mut self,
        t: c::TmTree,
        scope: &[c::TmTree],
        holes: &[Hole],
        openings: &mut [super::opening::Opening],
    ) -> c::TmTree {
        if holes.is_empty() {
            return t;
        }
        let before = self.found.len();
        let of = |id: u32| holes.iter().find(|h| h.id == id);
        let name = |_: u32, n: usize| format!("{}{SIGNATURE_PROOF}{}", self.path, before + n);
        let fact = |name: &str| {
            let generic = self.generic.iter().map(|(x, _)| c::tree::var(x));
            c::tree::apps(c::tree::c(name, &[]), generic)
        };
        let takes = |id: u32, _: &[Around]| of(id).is_some();
        let mut lift = Lift::new(&takes, &name, &fact);
        let mut scope: Vec<_> = scope.iter().cloned().map(Around::variable).collect();
        let t = lift.term(&t, &mut scope);
        for o in openings {
            let terms = [&mut o.call, &mut o.body, &mut o.proof].into_iter();
            for t in terms.chain(&mut o.ty) {
                *t = map_written(t, &mut vec![], &mut |id, _, _, _| lift.put(id).cloned());
            }
        }
        for fact in lift.facts {
            self.found.push(SignatureProof {
                hole: of(fact.id).expect("a hole of this type").clone(),
                name: fact.name,
                ty: fact.ty,
                value: fact.value,
                arity: fact.arity,
            });
        }
        t
    }
}

/// What stands around a term: a variable, or a `let` and its value.
#[derive(Clone)]
pub(super) struct Around {
    ty: c::TmTree,
    value: Option<c::TmTree>,
}

impl Around {
    fn variable(ty: c::TmTree) -> Self {
        Around { ty, value: None }
    }
}

/// A proof taken out of a type.
pub(super) struct Fact {
    pub id: u32,
    pub name: String,
    /// What it proves, over the variables around it.
    pub ty: c::TmTree,
    /// The function of those variables that leaves the proof to the search.
    pub value: c::TmTree,
    /// How many variables it is over.
    pub arity: usize,
}

/// Takes the proofs out of a type (`logic.hole`): in
/// `@(b <= a ==> sub(a, b) === 0)`, that `b <= a` holds at the call of `sub`.
///
/// A type is read in more places than one, and before any proof is searched
/// for. So each proof in it becomes a fact over the variables around the place
/// that needs it, which the type names there: a definition for the signature
/// of a logic fn ([`SignatureProofs`]), and a `let` before the statement in a
/// run-time body. The proof is found once, and each reader of the type has the
/// same term.
pub(super) struct Lift<'f> {
    /// Whether to take out the hole with this id that stands in this scope.
    takes: &'f dyn Fn(u32, &[Around]) -> bool,
    /// The name of the fact for the hole with this id, after as many others.
    name: &'f dyn Fn(u32, usize) -> String,
    /// The fact with this name.
    fact: &'f dyn Fn(&str) -> c::TmTree,
    pub facts: Vec<Fact>,
    /// What stands for the holes: the hole's id, the depth it stood at, its
    /// goal and the term put there.
    put: Vec<(u32, u32, c::TmTree, c::TmTree)>,
}

impl<'f> Lift<'f> {
    pub fn new(
        takes: &'f dyn Fn(u32, &[Around]) -> bool,
        name: &'f dyn Fn(u32, usize) -> String,
        fact: &'f dyn Fn(&str) -> c::TmTree,
    ) -> Self {
        Lift {
            takes,
            name,
            fact,
            facts: vec![],
            put: vec![],
        }
    }

    /// `t`, in `scope`, with the facts in place of its proofs.
    pub fn term(&mut self, t: &c::TmTree, scope: &mut Vec<Around>) -> c::TmTree {
        map_written(t, scope, &mut |id, goal, hole, scope| {
            if !(self.takes)(id, scope) {
                return None;
            }
            let goal = self.term(goal, scope);
            let depth = scope.len() as u32;
            // a proof in the goal of another stands in the type twice, where
            // the goal has binders under more of them
            let same = self.put.iter().find_map(|(other, at, of, term)| {
                let by = depth.checked_sub(*at)?;
                (*other == id && shift(of, by) == goal).then(|| shift(term, by))
            });
            Some(same.unwrap_or_else(|| self.take(id, goal, hole, scope)))
        })
    }

    fn take(&mut self, id: u32, goal: c::TmTree, hole: &c::TmTree, scope: &[Around]) -> c::TmTree {
        let name = (self.name)(id, self.facts.len());
        let over = |t: c::TmTree, bind: fn(c::TmTree, c::TmTree) -> c::TmTree| {
            scope.iter().rev().fold(t, |t, around| match &around.value {
                None => bind(around.ty.clone(), t),
                Some(value) => c::TmTree::LetE {
                    ty: Arc::new(around.ty.clone()),
                    value: Arc::new(value.clone()),
                    body: Arc::new(t),
                },
            })
        };
        let variables = (scope.iter().rev().enumerate().rev())
            .filter(|(_, around)| around.value.is_none())
            .map(|(i, _)| c::TmTree::Bound { i: i as u32 });
        let variables: Vec<_> = variables.collect();
        self.facts.push(Fact {
            id,
            ty: over(goal.clone(), c::tree::pi),
            value: over(written(goal.clone(), hole.clone()), c::tree::lam),
            arity: variables.len(),
            name: name.clone(),
        });
        let term = c::tree::apps((self.fact)(&name), variables);
        self.put.push((id, scope.len() as u32, goal, term.clone()));
        term
    }

    /// What stands for the hole `id`.
    fn put(&self, id: u32) -> Option<&c::TmTree> {
        let put = self.put.iter().find(|(other, ..)| *other == id);
        put.map(|(.., term)| term)
    }
}

/// What [`map_written`] puts for a hole: its id, its goal and the hole with
/// its request, in this scope.
type PutFor<'f> =
    dyn FnMut(u32, &c::TmTree, &c::TmTree, &mut Vec<Around>) -> Option<c::TmTree> + 'f;

/// `t`, in `scope`, with what `f` puts for each hole [`written`] there.
fn map_written(t: &c::TmTree, scope: &mut Vec<Around>, f: &mut PutFor<'_>) -> c::TmTree {
    use c::TmTree as T;
    if let Some((id, goal, hole)) = as_written(t)
        && let Some(t) = f(id, goal, hole, scope)
    {
        return t;
    }
    let mut map = |t: &c::TmTree| map_written(t, scope, f);
    let (around, body) = match t {
        T::Lam { domain, body } | T::Pi { domain, body } => (Around::variable(map(domain)), body),
        T::LetE { ty, value, body } => {
            let (ty, value) = (map(ty), Some(map(value)));
            (Around { ty, value }, body)
        }
        T::App { f, a } => {
            return T::App {
                f: Arc::new(map(f)),
                a: Arc::new(map(a)),
            };
        }
        T::IsBool { t, value } => {
            return T::IsBool {
                t: Arc::new(map(t)),
                value: *value,
            };
        }
        T::Field { t, f } => {
            return T::Field {
                t: Arc::new(map(t)),
                f: f.clone(),
            };
        }
        T::SetField { t, f, v } => {
            return T::SetField {
                t: Arc::new(map(t)),
                f: f.clone(),
                v: Arc::new(map(v)),
            };
        }
        T::Record { s, values } => {
            let values = values.iter().map(&mut map).collect();
            return T::Record {
                s: s.clone(),
                values,
            };
        }
        T::Variant { s, v, values } => {
            let values = values.iter().map(&mut map).collect();
            return T::Variant {
                s: s.clone(),
                v: v.clone(),
                values,
            };
        }
        T::Cases { s, t, r, u, arms } => {
            let (t, r) = (Arc::new(map(t)), Arc::new(map(r)));
            let arms = arms.iter().map(&mut map).collect();
            return T::Cases {
                s: s.clone(),
                t,
                r,
                u: *u,
                arms,
            };
        }
        T::Model { t, r } => {
            return T::Model {
                t: Arc::new(map(t)),
                r: Arc::new(map(r)),
            };
        }
        _ => return t.clone(),
    };
    scope.push(around);
    let body = Arc::new(map_written(body, scope, f));
    let Around { ty, value } = scope.pop().expect("the binder of this body");
    let ty = Arc::new(ty);
    match (t, value) {
        (_, Some(value)) => T::LetE {
            ty,
            value: Arc::new(value),
            body,
        },
        (T::Lam { .. }, None) => T::Lam { domain: ty, body },
        _ => T::Pi { domain: ty, body },
    }
}

/// The names of the constants in the requests of `t`'s holes: what their
/// strategies name and run.
pub(super) fn requested(t: &SharedTm) -> std::collections::BTreeSet<String> {
    t.read(|st, t| {
        let mut out = std::collections::BTreeSet::new();
        let mut seen = std::collections::HashSet::new();
        let mut todo = vec![c::terms::TmId(t)];
        while let Some(t) = todo.pop() {
            if !st.info(t.0).has_hole() || !seen.insert(t) {
                continue;
            }
            match hole_at(st, t) {
                Some((_, goal, hole)) => {
                    let names = c::terms::constants(st, hole.0);
                    out.extend(names.into_iter().map(str::to_owned));
                    todo.push(goal);
                }
                None => st.children(t.0, &mut |part| todo.push(c::terms::TmId(part))),
            }
        }
        out
    })
    .unwrap_or_default()
}

/// Number the proof holes of `t` ([`written`]) that share a number, from
/// `next` on, so that those under the same binders share one and no others
/// do. A goal is copied under binders, as into each branch of an `if` that
/// proves it, and the proof found for one copy names the binders around it.
/// Each copy has its goal, so that a proof is found for it where it stands.
///
/// A hole numbered below `own` came with the goal that `t` proves and is
/// filled where that goal stands, so each one in `t` gets a new number.
///
/// An argument left open has no goal of its own. It keeps its number, which
/// the type of the call has too.
pub(super) fn set_apart(t: &mut c::TmTree, own: u32, next: &mut u32) {
    #[derive(Default)]
    struct Numbers {
        /// Binders entered so far, which numbers the scope of each.
        scopes: u32,
        /// Whether a hole stands somewhere without its goal.
        open: BTreeSet<u32>,
        /// The scopes that a hole stands in, and its number in each.
        of: BTreeMap<u32, BTreeMap<u32, u32>>,
    }
    fn go(
        t: &mut c::TmTree,
        at: u32,
        n: &mut Numbers,
        f: &mut dyn FnMut(&mut u32, u32, &mut Numbers),
    ) {
        let written = as_written(t).is_some();
        let (outside, body): ([Option<&mut c::TmTree>; 2], _) = match t {
            c::TmTree::LetE { ty, value, .. } if written => {
                let mut hole = Arc::make_mut(value);
                while let c::TmTree::App { f, .. } = hole {
                    hole = Arc::make_mut(f);
                }
                if let c::TmTree::Hole { id } = hole {
                    f(id, at, n);
                }
                ([Some(Arc::make_mut(ty)), None], None)
            }
            c::TmTree::Hole { id } => {
                n.open.insert(*id);
                return;
            }
            c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
                ([Some(Arc::make_mut(domain)), None], Some(body))
            }
            c::TmTree::LetE { ty, value, body } => (
                [Some(Arc::make_mut(ty)), Some(Arc::make_mut(value))],
                Some(body),
            ),
            c::TmTree::App { f, a } => ([Some(Arc::make_mut(f)), Some(Arc::make_mut(a))], None),
            c::TmTree::SetField { t, v, .. } => {
                ([Some(Arc::make_mut(t)), Some(Arc::make_mut(v))], None)
            }
            c::TmTree::Model { t, r } => ([Some(Arc::make_mut(t)), Some(Arc::make_mut(r))], None),
            c::TmTree::Field { t, .. } | c::TmTree::IsBool { t, .. } => {
                ([Some(Arc::make_mut(t)), None], None)
            }
            c::TmTree::Record { values, .. } | c::TmTree::Variant { values, .. } => {
                return values.iter_mut().for_each(|v| go(v, at, n, f));
            }
            c::TmTree::Cases { t, r, arms, .. } => {
                arms.iter_mut().for_each(|arm| go(arm, at, n, f));
                ([Some(Arc::make_mut(t)), Some(Arc::make_mut(r))], None)
            }
            _ => return,
        };
        for t in outside.into_iter().flatten() {
            go(t, at, n, f);
        }
        if let Some(body) = body {
            n.scopes += 1;
            go(Arc::make_mut(body), n.scopes, n, f);
        }
    }
    let mut n = Numbers::default();
    go(t, 0, &mut n, &mut |id, at, n| {
        n.of.entry(*id).or_default().insert(at, *id);
    });
    let open = std::mem::take(&mut n.open);
    n.of.retain(|id, at| !open.contains(id) && (*id < own || at.len() > 1));
    if n.of.is_empty() {
        return;
    }
    for (id, at) in &mut n.of {
        for number in at.values_mut().skip(usize::from(*id >= own)) {
            *number = *next;
            *next += 1;
        }
    }
    n.scopes = 0;
    go(t, 0, &mut n, &mut |id, at, n| {
        if let Some(number) = n.of.get(id).and_then(|of| of.get(&at)) {
            *id = *number;
        }
    });
}

/// `t` with each index `i` free at binder depth `d` (`i >= d`) replaced
/// by `f(i - d, d)`.
pub(super) fn map_free(t: &c::TmTree, d: u32, f: &dyn Fn(u32, u32) -> c::TmTree) -> c::TmTree {
    t.map(d, &mut |t, d| match t {
        c::TmTree::Bound { i } if *i >= d => Part::Is(Some(f(i - d, d))),
        _ => Part::Within,
    })
}

/// The goal of a hole written as an argument of the proof `f`, whose
/// proposition elaboration did not know: the premise `f` takes next, read
/// from its type in `l`.
pub(super) fn premise(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    f: c::Tm,
) -> Option<c::Tm> {
    let (ty, _) = k.type_of(st, l, &f)?;
    term::pi(st, ty).map(|(domain, _)| domain)
}

/// `t` with its variables replaced by `s`'s terms, each moved under the
/// binders it lands beneath (terms may have loose binders).
pub(super) fn subst_under(t: &c::TmTree, s: &[(String, c::TmTree)]) -> c::TmTree {
    if s.is_empty() {
        return t.clone();
    }
    t.map(0, &mut |t, d| match t {
        c::TmTree::Var { x } => Part::Is(s.iter().find(|(y, _)| y == x).map(|(_, v)| shift(v, d))),
        _ => Part::Within,
    })
}

/// `t` moved under `by` more binders.
pub(super) fn shift(t: &c::TmTree, by: u32) -> c::TmTree {
    map_free(t, 0, &|j, d| c::TmTree::Bound { i: j + by + d })
}

/// `t`, found under `by` binders, outside them: none where it names one
/// of them.
pub(super) fn unshift(t: &c::TmTree, by: u32) -> Option<c::TmTree> {
    let inner = std::cell::Cell::new(false);
    let out = map_free(t, 0, &|j, d| {
        if j < by {
            inner.set(true);
        }
        c::TmTree::Bound {
            i: j.saturating_sub(by) + d,
        }
    });
    (!inner.get()).then_some(out)
}

/// The body `t` of a binder with its variable replaced by `v`.
pub(super) fn instantiate(t: &c::TmTree, v: &c::TmTree) -> c::TmTree {
    map_free(t, 0, &|j, d| match j {
        0 => shift(v, d),
        j => c::TmTree::Bound { i: j - 1 + d },
    })
}

/// The body `t` of `vs.len()` binders with their variables replaced by
/// `vs`, the outermost binder's first: [`instantiate`] for each binder in
/// turn, in one pass over `t`.
pub(super) fn instantiate_all<A: std::borrow::Borrow<c::TmTree>>(
    t: &c::TmTree,
    vs: &[A],
) -> c::TmTree {
    let n = vs.len() as u32;
    map_free(t, 0, &|j, d| match j.checked_sub(n) {
        None => shift(vs[(n - 1 - j) as usize].borrow(), d),
        Some(j) => c::TmTree::Bound { i: j + d },
    })
}

/// The type `ty` and the value `value` of a definition at its first
/// arguments `args`. None where it has fewer binders.
pub(super) fn instantiate_prefix(
    ty: &c::TmTree,
    value: &c::TmTree,
    args: &[&c::TmTree],
) -> Option<(c::TmTree, c::TmTree)> {
    let (mut cod, mut inner) = (ty, value);
    for _ in args {
        let (c::TmTree::Pi { body: c, .. }, c::TmTree::Lam { body: b, .. }) = (cod, inner) else {
            return None;
        };
        (cod, inner) = (c, b);
    }
    Some((instantiate_all(cod, args), instantiate_all(inner, args)))
}

/// Why a hole of a definition is not filled.
pub(super) enum Unfilled {
    /// No proof of it is found.
    Unproved {
        /// The hole's.
        id: u32,
        /// The context it stands in.
        l: Vec<(String, c::LogicalTy)>,
        /// Why, where there is more to say than that.
        why: Option<Why>,
    },
    /// The walk meets a form it does not look under.
    Form,
}

/// The value `t` of a definition with its holes filled by the search,
/// each proposition read with the binders around it as named locals.
/// `parameters` names the outermost binders, for messages.
pub(super) fn fill(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    t: c::Tm,
    parameters: &[String],
) -> Result<c::Tm, Unfilled> {
    let mut walk = Walk::new(&super::FactSearch, k, st, &[], t);
    walk.parameters = parameters;
    walk.term(st, t)
}

/// `jobs` independent jobs on up to `threads` workers, in order. Each
/// worker has what `fork` makes for it, over the store `st` as it is now. A
/// job works in a store over that one, so a result can hold no term of it.
pub(super) fn each<W, F: FnOnce() -> W + Send, T: Send>(
    st: &mut Store,
    threads: usize,
    jobs: usize,
    fork: impl Fn(Arc<Store>) -> F,
    job: impl Fn(&mut W, usize) -> T + Sync,
) -> Vec<T> {
    let sealed = Arc::new(std::mem::take(st));
    let mut out = Vec::with_capacity(jobs);
    let Ok(()) = proverb_work::ordered_with(
        jobs,
        threads,
        |i| [i as u8; 32],
        || {
            let (worker, job) = (fork(sealed.clone()), &job);
            move || {
                let mut worker = worker();
                move |i| job(&mut worker, i)
            }
        },
        |_, result| {
            out.push(result);
            Ok::<_, std::convert::Infallible>(())
        },
    );
    *st = Arc::into_inner(sealed).expect("the workers are done");
    out
}

/// [`fill`], for a value with the marks that a decider reads
/// ([`super::deciding`]).
pub(super) fn fill_marked(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    t: c::Tm,
    parameters: &[String],
) -> Result<c::Tm, Unfilled> {
    let mut walk = Walk::new(&super::FactSearch, k, st, &[], t);
    walk.parameters = parameters;
    walk.marked = true;
    walk.term(st, t)
}

/// The term `t` with its holes filled in the logical context `l`.
pub(super) fn fill_in(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: c::Tm,
) -> Result<c::Tm, Unfilled> {
    fill_with(&super::FactSearch, k, st, l, t, None)
}

pub(super) fn fill_with(
    search: &search::FactSearch,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: c::Tm,
    answers: Option<&mut Vec<(u32, c::Tm)>>,
) -> Result<c::Tm, Unfilled> {
    let mut walk = Walk::new(search, k, st, l, t);
    walk.answers = answers;
    walk.term(st, t)
}

/// The walk of a definition's value. It leaves the variables of the binders
/// it is under as indices, so that a binder costs nothing to pass: only what
/// is read at a hole or joins the context is opened ([`Walk::opened`]), and
/// only the proof found is closed.
struct Walk<'a, 'p> {
    search: &'a search::FactSearch,
    k: &'a c::kernel::Kernel<'p>,
    l: Vec<(String, c::LogicalTy)>,
    fresh: u32,
    /// The law entries of the first entries of `l` ([`laws::entries`]),
    /// read when a hole first needs them.
    laws: Vec<Vec<laws::Entry>>,
    /// The names in `l` of the binders the walk is under, outermost first.
    names: Vec<String>,
    /// Whether the term the walk began at names a `Nat` quotient at all.
    divides: bool,
    /// The `Nat` quotients written in the term the walk began at and in
    /// each binder's body it has opened on the way to where it stands, its
    /// variables named locals: they give their facts to a hole
    /// ([`Walk::solve`]).
    open: Vec<Vec<(c::Tm, c::Tm)>>,
    /// The program's names of the binders the walk opens next, while it
    /// is among the parameters of a definition.
    parameters: &'a [String],
    /// Each opened parameter's local and the program's name of it.
    written: Vec<(String, String)>,
    /// Whether the term has marks, which a binder's type in the context is
    /// without.
    marked: bool,
    /// Where the proof of each hole is recorded, for a caller that keeps
    /// them.
    answers: Option<&'a mut Vec<(u32, c::Tm)>>,
}

impl<'a, 'p> Walk<'a, 'p> {
    fn new(
        search: &'a search::FactSearch,
        k: &'a c::kernel::Kernel<'p>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        t: c::Tm,
    ) -> Self {
        let mut walk = Self {
            search,
            k,
            l: l.to_vec(),
            fresh: 0,
            laws: vec![],
            names: vec![],
            divides: st.info(t.0).has_hole() && quotient::divides(st, t),
            open: vec![],
            parameters: &[],
            written: vec![],
            marked: false,
            answers: None,
        };
        walk.read_quotients(st, t);
        walk
    }

    /// `t`, written under the binders the walk is under, its variables of
    /// them named.
    fn opened(&self, st: &mut Store, t: c::Tm) -> c::Tm {
        term::open(st, t, &self.names)
    }

    /// Reads the quotients of `t`, where the walk stands, for the holes in it.
    fn read_quotients(&mut self, st: &mut Store, t: c::Tm) {
        let found = if self.divides {
            let t = self.opened(st, t);
            quotient::quotients(st, t)
        } else {
            vec![]
        };
        self.open.push(found);
    }

    /// An annotated call inside a proof closure has no expected result
    /// to match against. Read its named evidence here, where the indices
    /// of the closure and the bounds justifying a read are in scope.
    /// Visit applications of locals before matching, once, without
    /// recursing through the surrounding lemma or looking up its body.
    fn captured_call(
        &mut self,
        st: &mut Store,
        ty: c::Tm,
        value: c::Tm,
    ) -> Result<(c::Tm, c::Tm), Unfilled> {
        let View::App { f, args } = st.tm_view(value) else {
            return Ok((ty, value));
        };
        let mut args = st.args_items(args);
        // Skip ordinary annotated calls, including those whose only
        // holes occur inside arguments. Only a named argument (possibly
        // bound by this closure) can provide captured evidence.
        if !args
            .iter()
            .any(|&a| matches!(st.tm_view(a), View::Hole { .. }))
            || !args.iter().any(|&a| {
                let head = match st.tm_view(a) {
                    View::App { f, .. } => f,
                    _ => a,
                };
                matches!(st.tm_view(head), View::Var { .. } | View::Bound { .. })
            })
        {
            return Ok((ty, value));
        }
        for arg in &mut args {
            if let View::App { f, .. } = st.tm_view(*arg)
                && matches!(st.tm_view(f), View::Var { .. } | View::Bound { .. })
            {
                *arg = self.term(st, *arg)?;
            }
        }
        let value = mk::apps(st, f, args.iter().copied());
        let mut solved = Default::default();
        let named = self.opened(st, value);
        if !search::captured_arguments(self.k, st, &self.l, named, &mut solved) {
            return Err(Unfilled::Form);
        }
        let mut fills = Vec::new();
        for a in args {
            if let View::Hole { id } = st.tm_view(a)
                && let Some(v) = solved.remove(&id)
            {
                let closed = term::under(st, v, &self.names).ok_or(Unfilled::Form)?;
                fills.push((id, closed));
            }
        }
        let result = (ty.fill(st, &fills), value.fill(st, &fills));
        if let Some(answers) = &mut self.answers {
            answers.extend(fills);
        }
        Ok(result)
    }

    fn term(&mut self, st: &mut Store, t: c::Tm) -> Result<c::Tm, Unfilled> {
        if !st.info(t.0).has_hole() {
            return Ok(t);
        }
        if let Some((id, goal, hole)) = hole_at(st, t) {
            let goal = self.term(st, goal)?;
            let (hole, goal) = (self.opened(st, hole), self.opened(st, goal));
            return self.answer(st, id, hole, goal);
        }
        match st.tm_view(t) {
            View::LetE { ty, value, body } => {
                let (ty, value) = if self.answers.is_some()
                    && st.tm_view(body) == (View::Bound { i: 0 })
                    && st.info(ty.0).has_hole()
                {
                    self.captured_call(st, ty, value)?
                } else {
                    (ty, value)
                };
                let ty = self.term(st, ty)?;
                let value = self.term(st, value)?;
                let body = self.under(st, ty, Some(value), body)?;
                Ok(mk::let_e(st, ty, value, body))
            }
            View::Lam { domain, body } => {
                // a binder inside the domain is not a parameter
                let parameters = std::mem::take(&mut self.parameters);
                let domain = self.term(st, domain)?;
                if let Some((name, rest)) = parameters.split_first() {
                    self.written.push((self.local(), name.clone()));
                    self.parameters = rest;
                }
                let body = self.under(st, domain, None, body)?;
                Ok(mk::lam(st, domain, body))
            }
            View::Pi { domain, body } => {
                let domain = self.term(st, domain)?;
                let body = self.under(st, domain, None, body)?;
                Ok(mk::pi(st, domain, body))
            }
            View::App { f, args } => {
                let f = self.term(st, f)?;
                let mut args = st.args_items(args);
                for i in 0..args.len() {
                    let a = args[i];
                    args[i] = match c::terms::hole(st, a) {
                        Some(id) => {
                            // the call up to this argument, which takes it next
                            let before = mk::apps(st, f, args[..i].iter().copied());
                            let (hole, named) = (self.opened(st, a), self.opened(st, before));
                            let goal = premise(self.k, st, &self.l, named).ok_or_else(|| {
                                Unfilled::Unproved {
                                    id,
                                    l: std::mem::take(&mut self.l),
                                    why: None,
                                }
                            })?;
                            self.answer(st, id, hole, goal)?
                        }
                        None => self.term(st, a)?,
                    };
                }
                Ok(mk::apps(st, f, args))
            }
            View::Now { .. } if !self.names.is_empty() => Err(Unfilled::Form),
            _ => c::terms::map_children(st, t, &mut |st, t, _| self.term(st, t)),
        }
    }

    /// The proof of `hole`, the hole `id`, at `goal`, whose variables of the binders
    /// the walk is under are named: closed over them, and recorded where
    /// answers are kept. Solving a hole replaces its whole annotation,
    /// including any proofs inside it, so each is recorded before that.
    fn answer(
        &mut self,
        st: &mut Store,
        id: u32,
        hole: c::Tm,
        goal: c::Tm,
    ) -> Result<c::Tm, Unfilled> {
        let proof = self
            .solve(st, id, hole, goal)
            .map_err(|why| Unfilled::Unproved {
                id,
                l: std::mem::take(&mut self.l),
                why,
            })?;
        let closed = term::under(st, proof, &self.names).ok_or(Unfilled::Form)?;
        if let Some(answers) = &mut self.answers {
            answers.push((id, closed));
        }
        Ok(closed)
    }

    /// A proof of `goal` where the walk stands. Each `Nat` quotient `a % m`
    /// or `a / m` written in the term around the hole, of no variable bound
    /// below where the walk stands, gives its facts (`r < m` for a positive
    /// `m`, and `a = q * m + r`) as it does in a body: they join the
    /// context the search reads, each bound by a `let` around the proof
    /// found.
    fn solve(
        &mut self,
        st: &mut Store,
        id: u32,
        hole: c::Tm,
        goal: c::Tm,
    ) -> Result<c::Tm, Option<Why>> {
        // `rewrite x => unfold!(f(y));` asks for `x === u` with `u` the body
        // of `x`: true by conversion, so it needs none of the facts below
        if !is_written(id)
            && matches!(st.tm_view(hole), View::Hole { .. })
            && let Some((_, [ty, ..])) = term::eq_at(st, goal)
            && matches!(st.tm_view(ty), View::Sort { u: 0 })
            && let Some(proof) = search::reflexivity(self.k, st, &self.l, goal)
        {
            return Ok(proof);
        }
        // A rejected let makes every subsequent kernel query under it
        // fail. Stop before search or its diagnostics try the same bad
        // context for many candidates. As with the laws below, consider
        // only binders opened since the last hole on this path. An
        // incoming context belongs to the caller of fill_in.
        let first = self.laws.len().max(self.l.len() - self.names.len());
        if self.l[first..]
            .iter()
            .any(|(_, a)| matches!(a, c::LogicalTy::Defined { .. }))
            && let Some((at, why)) = self.k.context_error(st, &self.l)
            && at >= first
            && (why.ends_with(WRONG_ENTRY) || why.ends_with(WRONG_PROOF))
        {
            return Err(None);
        }
        let mut pairs: Vec<(c::Tm, c::Tm)> = vec![];
        for q in self.open.iter().flatten() {
            if !pairs.contains(q) {
                pairs.push(*q);
            }
        }
        let mut facts = vec![];
        for (a, m) in pairs {
            for (prop, proof) in quotient::gives(st, a, m) {
                let x = format!("$q{}", self.fresh);
                self.fresh += 1;
                facts.push((x, prop, proof));
            }
        }
        // each law of each relation's dictionary in scope, named
        // (`logic.hole.laws`)
        for (x, a) in &self.l[self.laws.len()..] {
            self.laws.push(laws::entries(self.k, st, x, a));
        }
        facts.extend(self.laws.iter().flatten().cloned());
        facts.extend(laws::concrete_entries(self.k, st, &self.l, goal));
        let mut l = self.l.clone();
        l.extend(facts.iter().map(|(x, p, _)| (x.clone(), search::prop(*p))));
        let goal = search::prop(goal);
        let found = self.search.solution(id, hole, self.k, st, &l, &goal);
        found
            .and_then(|proof| term::lets(st, proof, &facts).ok_or(None))
            .map_err(|why| {
                why.or_else(|| self.search.why(id, self.k, st, &l, &goal, &self.written))
            })
    }

    /// The body of a binder of type `ty`, its variable a named local while
    /// the walk is under it, which keeps the `value` a `let` gives it
    /// (`core.ctx`), as where Core checks the body.
    fn under(
        &mut self,
        st: &mut Store,
        ty: c::Tm,
        value: Option<c::Tm>,
        body: c::Tm,
    ) -> Result<c::Tm, Unfilled> {
        if !st.info(body.0).has_hole() {
            return Ok(body);
        }
        let mut ty = self.opened(st, ty);
        if self.marked {
            ty = super::deciding::unmarked(st, ty);
        }
        let mut domain = search::entry(st, ty);
        if let Some(value) = value {
            domain = c::LogicalTy::Defined {
                r#type: std::sync::Arc::new(domain),
                value: self.opened(st, value),
            };
        }
        let x = self.local();
        self.fresh += 1;
        self.l.push((x.clone(), domain));
        self.names.push(x);
        self.read_quotients(st, body);
        let filled = self.term(st, body);
        self.open.pop();
        self.names.pop();
        self.l.pop();
        self.laws.truncate(self.l.len());
        filled
    }

    /// The name the next binder's variable gets.
    fn local(&self) -> String {
        format!("$b{}", self.fresh)
    }
}

/// The `let` that invalidated the context of a later hole, as written,
/// and whether its value or an argument inside it failed to check.
pub(super) fn misstated(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    types: c::lower::TypeDecls<'_>,
    l: &[(String, c::LogicalTy)],
) -> Option<(Term, String)> {
    let (at, why) = k.context_error(st, l)?;
    if !why.ends_with(WRONG_ENTRY) && !why.ends_with(WRONG_PROOF) {
        return None;
    }
    let c::LogicalTy::Defined { r#type, value } = &l[at].1 else {
        return None;
    };
    let c::LogicalTy::Ty { r#type } = **r#type else {
        return None;
    };
    let names: Vec<String> = l[..at].iter().map(|(y, _)| y.clone()).collect();
    let mut lower = |t| {
        let t = c::kernel::lower_under_at(st, types, &names, t);
        t.ok().map(Box::new)
    };
    let failed = Term::LetE {
        r#type: lower(r#type)?,
        value: lower(*value)?,
        body: Box::new(Term::Bound { index: 0 }),
    };
    Some((failed, why))
}

/// A term before its holes are filled, to compare with what it became
/// ([`Pattern::fits`]).
pub(super) struct Pattern(Term);

impl Pattern {
    const ANY: &str = "$any";

    /// `None` for a form the proof checker does not represent.
    pub fn new(t: &c::TmTree) -> Option<Pattern> {
        // Only the program's type declarations say what the model of a
        // run-time value is, and they are not at hand here.
        fn without_models(st: &mut Store, t: TmId) -> TmId {
            if matches!(st.tm_view(t), View::Model { .. }) {
                return term::konst(st, Pattern::ANY);
            }
            let Ok(t) = map_children(st, t, &mut |st, part, _| {
                Ok::<_, std::convert::Infallible>(without_models(st, part))
            });
            t
        }
        let any = || c::tree::c(Pattern::ANY, &[]);
        let holes: Vec<_> = t.holes().into_iter().map(|(id, _)| (id, any())).collect();
        // a generic binder is a name here, and abstracted in the definition
        let names = std::cell::RefCell::new(std::collections::BTreeSet::new());
        t.any_var(&|x| {
            names.borrow_mut().insert(x.to_string());
            false
        });
        let names: Vec<_> = names.into_inner().into_iter().map(|x| (x, any())).collect();
        let st = &mut c::new_store();
        let t = c::tree::id(st, &t.fill(&holes).subst(&names));
        let t = without_models(st, t);
        c::kernel::lower_under(st, &[], t).ok().map(Pattern)
    }

    /// Whether `t` is the pattern with its holes filled.
    pub fn fits(&self, t: &Term) -> bool {
        fn go(p: &Term, t: &Term) -> bool {
            let any = |p: &Term| matches!(p, Term::Constant { name, .. } if name == Pattern::ANY);
            match (p, t) {
                _ if any(p) => true,
                (Term::LetE { value, .. }, _) if any(value) => true,
                (Term::App { r#fn: f, arg: a }, Term::App { r#fn: g, arg: b })
                | (Term::Lam { domain: f, body: a }, Term::Lam { domain: g, body: b })
                | (Term::Pi { domain: f, body: a }, Term::Pi { domain: g, body: b }) => {
                    go(f, g) && go(a, b)
                }
                (
                    Term::LetE {
                        r#type: a,
                        value: v,
                        body: e,
                    },
                    Term::LetE {
                        r#type: b,
                        value: w,
                        body: f,
                    },
                ) => go(a, b) && go(v, w) && go(e, f),
                _ => p == t,
            }
        }
        go(&self.0, t)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use c::tree::{app, bound, lam, pi, var};

    #[test]
    fn a_bad_definition_stops_the_walk_before_a_later_hole() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let goal = mk::c(st, "True", &[]);
        let hole = mk::hole(st, 0);
        let here = mk::bound(st, 0);
        let tail = mk::let_e(st, goal, hole, here);
        // Even a literal match for the goal cannot justify searching
        // under an ill-typed let. The final admission would reject it.
        for value in ["True.intro", "Nat", "True.intro"] {
            let value_term = mk::c(st, value, &[]);
            let body = mk::let_e(st, goal, value_term, tail);
            let result = fill(&k, st, body, &[]);
            if value == "Nat" {
                let Err(Unfilled::Unproved { id: 0, l, .. }) = result else {
                    panic!("searched past an invalid definition")
                };
                assert_eq!(k.context_error(st, &l).unwrap().0, 0);
            } else {
                assert!(result.is_ok());
            }
        }
    }

    #[test]
    fn a_prefix_is_instantiated_as_its_binders_are_one_by_one() {
        // the arguments name binders around the call, and the body names
        // them too, under a binder of its own
        let ty = pi(
            var("A"),
            pi(bound(0), pi(bound(2), app(bound(2), bound(4)))),
        );
        let value = lam(
            var("A"),
            lam(
                bound(0),
                lam(app(bound(1), bound(3)), app(bound(0), bound(1))),
            ),
        );
        let args = [app(var("f"), bound(0)), lam(bound(1), bound(0))];
        let one_by_one = |t: &c::TmTree| {
            args.iter().fold(t.clone(), |t, a| match &t {
                c::TmTree::Pi { body, .. } | c::TmTree::Lam { body, .. } => instantiate(body, a),
                _ => unreachable!("two binders"),
            })
        };
        let prefix: Vec<_> = args.iter().collect();
        assert_eq!(
            instantiate_prefix(&ty, &value, &prefix),
            Some((one_by_one(&ty), one_by_one(&value)))
        );
        let a = &args[0];
        assert_eq!(instantiate_prefix(&ty, &value, &[a, a, a, a]), None);
    }
}
