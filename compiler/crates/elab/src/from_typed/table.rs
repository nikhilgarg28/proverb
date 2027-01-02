//! One table of what a scope says, for the hole search (`logic.hole`).
//!
//! Every goal of a function is asked under facts that it shares with the
//! goals before it. The table reads each fact once, when it comes into
//! scope, and takes it back when it leaves. It holds:
//!
//! * classes of terms that are known to be equal, closed under congruence
//!   (`f(a) = f(b)` once `a = b`), and under what a known value computes: a
//!   `match` on a known constructor, a field of a known struct;
//! * for each class of propositions, whether they hold or not.
//!
//! A goal is then a lookup. What holds is written as a proof only for a goal
//! that is proved: a link between two terms says why they are equal, and the
//! path between two terms of a class is the proof that they are. Until then
//! a proof names what it needs of the table by a variable ([`Later`]).
//!
//! Nothing here is trusted: the kernel checks each proof found.

mod follows;
mod goals;
mod proofs;
mod terms;
#[cfg(test)]
mod tests;

use super::readings::Entry;
use super::search::{compares, entry, facts_of_entry, prop, prop_of};
use super::term::{At, Tm, has_loose, konst, pi, tm};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{ShapeId, Terms, View, instantiate, mk};
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Store, Sym};
use std::rc::Rc;
use terms::{is_type, is_value, plain};

/// How many links one fact or goal may add: a table that computes without
/// end stops here, and what it knows by then is right.
const LINKS: usize = 4000;

/// Where a proof is wanted.
#[derive(Clone, Copy)]
struct Cx<'a, 'k> {
    k: &'a c::kernel::Kernel<'k>,
    l: &'a [Entry],
}

type NodeId = u32;

/// What a term is made of, but for its parts.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Op {
    App,
    /// `p -> q`, where `q` does not name the proof of `p`
    Implies,
    Field(Sym),
    IsBool(bool),
    Record(ShapeId),
    Variant(ShapeId, Sym),
    /// a `match`, by its motive and arms at a value that it does not have
    Cases(Tm),
    /// the model of a snapshot, by its type
    Model(Tm),
    Leaf(Tm),
}

/// The part of a call that is a proof: any two are equal.
const PROOF: NodeId = NodeId::MAX;

struct Node {
    term: Tm,
    op: Op,
    parts: Box<[NodeId]>,
    /// Which parts are the motive and the arms of a `match`: two are the same
    /// only as they are written (`logic.hole.equal`).
    arms: std::ops::Range<usize>,
    /// The class it is in, by one of its nodes. What follows is of that one.
    class: NodeId,
    /// The next node of its class, in a circle.
    next: NodeId,
    size: u32,
    /// The nodes that have a part in the class.
    uses: Vec<NodeId>,
    /// A node of the class that is a constructor at its fields.
    value: Option<NodeId>,
    holds: Option<Known>,
    fails: Option<Known>,
    /// What this node computes to at what is known.
    reduct: Option<NodeId>,
    /// The links of this node in the tree that joins its class.
    links: Vec<Link>,
}

/// Why a class of propositions holds, or fails: `proof` proves the term of
/// `node`, or that it is false.
#[derive(Clone, Copy)]
struct Known {
    node: NodeId,
    proof: Tm,
    // Remember the part used to build this proof, even through equations.
    // For introductions requiring both parts, mark the whole formula.
    origin: Option<NodeId>,
}

impl Known {
    fn independent(self, n: NodeId) -> bool {
        self.node != n || self.origin.is_none()
    }

    fn uses(self, table: &Table, part: NodeId) -> bool {
        self.origin.is_some_and(|source| table.same(source, part))
    }

    fn prefer(a: Option<Self>, b: Option<Self>) -> Option<Self> {
        match (a, b) {
            (Some(x), Some(y)) if x.origin.is_some() && y.origin.is_none() => Some(y),
            _ => a.or(b),
        }
    }

    fn new(node: NodeId, proof: Tm) -> Self {
        Self {
            node,
            proof,
            origin: None,
        }
    }
}

/// `from = to`.
#[derive(Clone, Copy)]
struct Link {
    from: NodeId,
    to: NodeId,
    why: Why,
}

#[derive(Clone, Copy)]
enum Why {
    /// The kernel converts one to the other.
    Same,
    /// The same operation at parts that are equal.
    Congruent,
    /// `proof` proves the equation, at this type.
    Equation { at: At, proof: Tm },
    /// The two are part `part` of the equal values `left` and `right`.
    Part {
        left: NodeId,
        right: NodeId,
        part: u32,
    },
}

/// What a proof needs of the table, named by a variable in it.
#[derive(Clone, Copy)]
enum Later {
    /// The term of `to`, which is in the class of `known.node`, holds.
    Holds { known: Known, to: NodeId },
    /// It is false.
    Fails { known: Known, to: NodeId },
    /// Two nodes of a class are equal.
    Equal(NodeId, NodeId),
}

/// What takes back one change.
enum Undo {
    Node,
    Use(NodeId),
    Signed(Signature),
    Merged {
        child: NodeId,
        into: NodeId,
        uses: usize,
        value: Option<NodeId>,
        holds: Option<Known>,
        fails: Option<Known>,
    },
    Link(NodeId, NodeId),
    Holds(NodeId, Option<Known>),
    Fails(NodeId, Option<Known>),
    Split(NodeId),
    Opened(NodeId),
    Asked(NodeId),
    Later,
    Reduct(NodeId),
    Number,
    Absurd,
}

type Signature = (Op, Box<[NodeId]>);

/// The parameters of a function that is called.
struct Params {
    /// The type of each, under those before it.
    types: Vec<Tm>,
    proof: Vec<bool>,
}

#[derive(Default)]
pub(super) struct Table {
    scope: Vec<Entry>,
    /// How long `undo` was before each entry.
    marks: Vec<usize>,
    undo: Vec<Undo>,
    nodes: Vec<Node>,
    ids: FxMap<Tm, NodeId>,
    signed: FxMap<Signature, NodeId>,
    /// The nodes whose proposition was taken apart.
    split: FxMap<NodeId, ()>,
    /// The propositions that hold, in the order that they were learned.
    stated: Vec<NodeId>,
    /// The calls that were joined with the function's body, or can't be.
    opened: FxMap<NodeId, ()>,
    /// What the hole at hand asked for once (`Table::more`): with other facts
    /// the answer can differ.
    asked: FxMap<NodeId, ()>,
    /// The comparisons that hold, and what denies one, each with its proof.
    numbers: Vec<(Tm, Tm)>,
    /// A proof of `False`.
    absurd: Option<Tm>,
    /// How many entries the scope of the goal has, before what the goal adds.
    outside: usize,
    later: Vec<Later>,
    params: FxMap<Tm, Option<Rc<Params>>>,
    /// Terms without the redexes in them.
    plain: FxMap<Id, Id>,
    /// Work not done yet.
    joins: Vec<Link>,
    again: Vec<NodeId>,
    left: usize,
}

/// The proof of `goal` that the table finds in the scope `l`.
pub(super) fn prove(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[Entry],
    goal: Tm,
) -> Option<Tm> {
    super::readings::tabled(k, st, |st, table| {
        table.enter(k, st, l);
        table.outside = l.len();
        let mark = table.undo.len();
        let cx = Cx { k, l };
        let mut proof = table.goal(cx, st, goal, 0);
        while proof.is_none() && table.more(cx, st, goal) {
            proof = table.goal(cx, st, goal, 0);
        }
        let proof = proof.and_then(|p| table.written(cx, st, p));
        let proof = proof.filter(|&p| k.has_type(st, l, &p, &prop(goal)));
        // What a goal says is no part of the scope: an answer depends on these
        // two alone, whatever was asked before.
        table.take_back(mark);
        proof
    })
}

impl Table {
    fn class(&self, n: NodeId) -> NodeId {
        self.nodes[n as usize].class
    }

    fn same(&self, a: NodeId, b: NodeId) -> bool {
        a == b || a != PROOF && b != PROOF && self.class(a) == self.class(b)
    }

    fn of(&self, n: NodeId) -> &Node {
        &self.nodes[n as usize]
    }

    fn term(&self, n: NodeId) -> Tm {
        self.of(n).term
    }

    /// The nodes of the class of `n`.
    fn members(&self, n: NodeId) -> impl Iterator<Item = NodeId> + '_ {
        let first = self.class(n);
        std::iter::successors(Some(first), move |&m| {
            Some(self.of(m).next).filter(|&m| m != first)
        })
    }

    fn value(&self, n: NodeId) -> Option<NodeId> {
        self.of(self.class(n)).value
    }

    fn plain(&mut self, st: &mut Store, t: Tm) -> Tm {
        plain(st, &mut self.plain, t.0).into()
    }

    /// The parameters of `head`, a constant.
    fn params(&mut self, cx: Cx, st: &mut Store, head: Tm) -> Option<Rc<Params>> {
        if let Some(known) = self.params.get(&head) {
            return known.clone();
        }
        let params = (|| {
            mk::as_const(st, head)?;
            let (mut ty, _) = cx.k.type_of(st, &[], &head)?;
            let mut l: Vec<Entry> = vec![];
            let mut params = Params {
                types: vec![],
                proof: vec![],
            };
            let mut open = ty;
            while let Some((domain, body)) = pi(st, open) {
                params.proof.push(cx.k.sort_of(st, &l, &domain) == Some(0));
                params.types.push(pi(st, ty)?.0);
                ty = pi(st, ty)?.1;
                let x = format!("$param{}", l.len());
                l.push((x.clone(), entry(st, domain)));
                let x = mk::var(st, &x);
                open = instantiate(st, body, x);
            }
            Some(Rc::new(params))
        })();
        self.params.insert(head, params.clone());
        params
    }

    /// The node of the term `t`.
    fn node(&mut self, cx: Cx, st: &mut Store, t: Tm) -> NodeId {
        if let Some(&n) = self.ids.get(&t) {
            return n;
        }
        let (op, terms) = self.parts_of(st, t);
        let params = match op {
            Op::App => self.params(cx, st, terms[0]),
            _ => None,
        };
        let is_proof = |i: usize| {
            let params = params.as_ref().zip(i.checked_sub(1));
            params.is_some_and(|(p, i)| p.proof.get(i) == Some(&true))
        };
        let mut parts = Vec::with_capacity(terms.len());
        for (i, &part) in terms.iter().enumerate() {
            parts.push(if is_proof(i) {
                PROOF
            } else {
                self.node(cx, st, part)
            });
        }
        let arms = match (op, mk::as_const(st, terms.first().copied().unwrap_or(t))) {
            (Op::App, Some(name)) => terms::arms(cx.k, name),
            _ => 0..0,
        };
        let parts: Box<[NodeId]> = parts.into();
        let n = self.nodes.len() as NodeId;
        self.nodes.push(Node {
            term: t,
            op,
            parts: parts.clone(),
            arms,
            class: n,
            next: n,
            size: 1,
            uses: vec![],
            value: is_value(cx.k, st, t).then_some(n),
            holds: None,
            fails: None,
            reduct: None,
            links: vec![],
        });
        self.ids.insert(t, n);
        self.undo.push(Undo::Node);
        for &part in parts.iter().filter(|&&part| part != PROOF) {
            let class = self.class(part);
            self.nodes[class as usize].uses.push(n);
            self.undo.push(Undo::Use(class));
        }
        self.sign(n);
        self.again.push(n);
        n
    }

    /// The operation of `t` and the terms it is at.
    fn parts_of(&self, st: &mut Store, t: Tm) -> (Op, Vec<Tm>) {
        if has_loose(st, t) {
            return (Op::Leaf(t), vec![]);
        }
        match st.tm_view(t) {
            View::App { f, args } => {
                let args = st.args_items(args);
                (Op::App, [f].into_iter().chain(args).collect())
            }
            View::Pi { domain, body } if !has_loose(st, body) => (Op::Implies, vec![domain, body]),
            View::Field { t, f } => (Op::Field(f), vec![t]),
            View::IsBool { t, value } => (Op::IsBool(value), vec![t]),
            View::Record { s, values } => (Op::Record(s), st.tms_items(values)),
            View::Variant { s, v, values } => (Op::Variant(s, v), st.tms_items(values)),
            View::Cases { s, t, r, u, arms } => {
                let nothing = konst(st, "True.intro");
                let rest = st.tm(View::Cases {
                    s,
                    t: nothing,
                    r,
                    u,
                    arms,
                });
                (Op::Cases(rest), vec![t])
            }
            View::Model { t, r } => (Op::Model(r), vec![t]),
            _ => (Op::Leaf(t), vec![]),
        }
    }

    /// File `n` under its parts' classes, or join it with the node there.
    fn sign(&mut self, n: NodeId) {
        let node = self.of(n);
        if node.parts.is_empty() {
            return;
        }
        let class = |(i, &part): (usize, &NodeId)| match part {
            part if part == PROOF || node.arms.contains(&i) => part,
            part => self.class(part),
        };
        let parts = node.parts.iter().enumerate();
        let key = (node.op, parts.map(class).collect::<Box<[_]>>());
        match self.signed.get(&key) {
            Some(&m) if self.same(m, n) => {}
            Some(&m) => self.joins.push(Link {
                from: m,
                to: n,
                why: Why::Congruent,
            }),
            None => {
                self.undo.push(Undo::Signed(key.clone()));
                self.signed.insert(key, n);
            }
        }
    }
}

// -- What comes and goes -----------------------------------------------------

impl Table {
    fn take_back(&mut self, to: usize) {
        self.joins.clear();
        self.again.clear();
        while self.undo.len() > to {
            match self.undo.pop().expect("longer than `to`") {
                Undo::Node => {
                    let node = self.nodes.pop().expect("a node that came");
                    self.ids.remove(&node.term);
                }
                Undo::Use(n) => {
                    self.nodes[n as usize].uses.pop();
                }
                Undo::Signed(key) => {
                    self.signed.remove(&key);
                }
                Undo::Merged {
                    child,
                    into,
                    uses,
                    value,
                    holds,
                    fails,
                } => {
                    let there = self.of(child).next;
                    let here = self.of(into).next;
                    self.nodes[child as usize].next = here;
                    self.nodes[into as usize].next = there;
                    let mut n = child;
                    loop {
                        self.nodes[n as usize].class = child;
                        n = self.of(n).next;
                        if n == child {
                            break;
                        }
                    }
                    let size = self.of(child).size;
                    let node = &mut self.nodes[into as usize];
                    node.size -= size;
                    node.uses.truncate(uses);
                    (node.value, node.holds, node.fails) = (value, holds, fails);
                }
                Undo::Link(a, b) => {
                    self.nodes[a as usize].links.pop();
                    self.nodes[b as usize].links.pop();
                }
                Undo::Reduct(n) => self.nodes[n as usize].reduct = None,
                Undo::Later => {
                    self.later.pop();
                }
                Undo::Holds(n, old) => self.nodes[n as usize].holds = old,
                Undo::Fails(n, old) => self.nodes[n as usize].fails = old,
                Undo::Split(n) => {
                    self.split.remove(&n);
                    self.stated.pop();
                }
                Undo::Opened(n) => {
                    self.opened.remove(&n);
                }
                Undo::Asked(n) => {
                    self.asked.remove(&n);
                }
                Undo::Number => {
                    self.numbers.pop();
                }
                Undo::Absurd => self.absurd = None,
            }
        }
    }

    /// Take back what the entries that are not in `l` said, and read the new
    /// ones.
    fn enter(&mut self, k: &c::kernel::Kernel<'_>, st: &mut Store, l: &[Entry]) {
        let shared = self.scope.iter().zip(l).take_while(|(a, b)| a == b).count();
        if let Some(&mark) = self.marks.get(shared) {
            self.take_back(mark);
            self.marks.truncate(shared);
            self.scope.truncate(shared);
        }
        if self.nodes.is_empty() {
            let cx = Cx { k, l: &[] };
            let (yes, no) = (konst(st, "True"), konst(st, "False"));
            let (yes, never) = (self.node(cx, st, yes), self.node(cx, st, no));
            let proof = konst(st, "True.intro");
            self.hold(st, yes, proof);
            let proof = tm!(st, [fun no {0}]);
            self.fail(st, never, proof);
        }
        for (at, (x, a)) in l.iter().enumerate().skip(shared) {
            self.marks.push(self.undo.len());
            self.scope.push((x.clone(), a.clone()));
            let cx = Cx { k, l: &l[..=at] };
            let var = mk::var(st, x);
            if let c::LogicalTy::Defined { value, .. } = a {
                let value = self.plain(st, *value);
                let (from, to) = (self.node(cx, st, var), self.node(cx, st, value));
                let why = Why::Same;
                self.joins.push(Link { from, to, why });
            }
            if let Some(t) = prop_of(a) {
                self.state(cx, st, t, var);
            } else {
                for (proof, t) in facts_of_entry(k, st, x, a, &[]) {
                    self.state(cx, st, t, proof);
                }
            }
            self.settle(cx, st);
        }
    }

    /// `proof` proves `t`.
    fn state(&mut self, cx: Cx, st: &mut Store, t: Tm, proof: Tm) {
        // what is no proposition is a value in scope
        if is_type(cx, st, t) {
            return;
        }
        let t = self.plain(st, t);
        let n = self.node(cx, st, t);
        self.hold(st, n, proof);
    }

    /// `proof` proves the term of `n`.
    fn hold(&mut self, st: &mut Store, n: NodeId, proof: Tm) {
        self.record_hold(st, n, proof, None);
    }

    fn record_hold(&mut self, st: &mut Store, n: NodeId, proof: Tm, origin: Option<NodeId>) {
        let class = self.class(n);
        let old = self.of(class).holds;
        // An independent fact can appear after the formula was built.
        // Restore the earlier proof when that fact leaves scope.
        if old.is_some_and(|k| origin.is_some() || k.origin.is_none()) {
            return;
        }
        self.nodes[class as usize].holds = Some(Known {
            node: n,
            proof,
            origin,
        });
        self.undo.push(Undo::Holds(class, old));
        self.decided(st, class);
    }

    /// `proof` proves that the term of `n` is false.
    fn fail(&mut self, st: &mut Store, n: NodeId, proof: Tm) {
        self.record_failure(st, n, proof, None);
    }

    fn record_failure(&mut self, st: &mut Store, n: NodeId, proof: Tm, origin: Option<NodeId>) {
        let class = self.class(n);
        let old = self.of(class).fails;
        if old.is_some_and(|k| origin.is_some() || k.origin.is_none()) {
            return;
        }
        self.nodes[class as usize].fails = Some(Known {
            node: n,
            proof,
            origin,
        });
        self.undo.push(Undo::Fails(class, old));
        let term = self.term(n);
        if compares(st, term) {
            self.numbers.push((tm!(st, [pi term ["False"]]), proof));
            self.undo.push(Undo::Number);
        }
        self.decided(st, class);
    }

    /// What names a proposition of this class is read again.
    fn decided(&mut self, st: &mut Store, class: NodeId) {
        let node = self.of(class);
        if let (Some(_), Some(no)) = (node.holds, node.fails) {
            let yes = self.holds(st, no.node).expect("a class that holds");
            self.contradict(tm!(st, [(no.proof) yes]));
        }
        self.again.extend(self.members(class).collect::<Vec<_>>());
        self.again
            .extend_from_slice(&self.nodes[class as usize].uses);
    }

    fn contradict(&mut self, proof: Tm) {
        if self.absurd.is_none() {
            self.absurd = Some(proof);
            self.undo.push(Undo::Absurd);
        }
    }

    // -- What the table knows, as proofs that name it --

    fn name(&mut self, st: &mut Store, later: Later) -> Tm {
        self.later.push(later);
        self.undo.push(Undo::Later);
        mk::var(st, &format!("{LATER}{}", self.later.len() - 1))
    }

    /// The proof of the term of `n`, if its class holds.
    fn holds(&mut self, st: &mut Store, n: NodeId) -> Option<Tm> {
        let known = self.of(self.class(n)).holds?;
        Some(match known.node == n {
            true => known.proof,
            false => self.name(st, Later::Holds { known, to: n }),
        })
    }

    /// The proof that the term of `n` is false, if its class fails.
    fn fails(&mut self, st: &mut Store, n: NodeId) -> Option<Tm> {
        let known = self.of(self.class(n)).fails?;
        Some(match known.node == n {
            true => known.proof,
            false => self.name(st, Later::Fails { known, to: n }),
        })
    }
}

/// How the name of a [`Later`] starts.
const LATER: &str = "$table.";
