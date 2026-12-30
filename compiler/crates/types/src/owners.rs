//! What a type leads to (`types.owner`), and that no type owns itself
//! (`types.owner.circle`): a way from a declaration back to it that passes a
//! shared claim to memory and an open one could tie a value into a circle
//! that nobody ends. What each declaration leads to is worked out once, for
//! its parameters, and an instance puts its arguments in.

use crate::codes;
use crate::items::{GenericKind, ImplId, Reader, Sigs};
use crate::queries::{Named, Owners, Place, Right, Settled, settle};
use crate::revise::Row;
use crate::send::{LIMIT, hides, size};
use crate::ty::{FastMap, Interner, Kind, Store, Ty};
use proverb_resolve::{Def, FileId, ItemId, Resolved};
use proverb_syntax::{Diagnostic, Kind as K, Span};
use std::collections::HashMap;
use std::collections::VecDeque;

/// The claims to memory, by std's language items.
#[derive(Clone, Copy, Debug, Default, serde::Serialize, serde::Deserialize)]
pub(crate) struct Claims {
    /// `Claim`, `Holding` and `Taken`
    items: [Option<ItemId>; 3],
    /// The system's handle to something that runs, such as a started thread.
    /// What that gives in the end may own the handle, by something that both
    /// share.
    handle: Option<ItemId>,
    owners: Option<Owners>,
}

impl Claims {
    pub fn of(resolved: &Resolved, sigs: &Sigs) -> Self {
        let item = |name| resolved.world.lang_item(name);
        let owners = || {
            let over = item("corp.over")?;
            let names = &sigs.traits.unrecorded().get(&over)?.associated;
            Some(Owners {
                over,
                named: names.first()?.token,
                sole: item("corp.sole")?,
                still: item("corp.still")?,
                exact: item("corp.exact")?,
                send_only: item("corp.send_only")?,
            })
        };
        Self {
            items: ["corp.claim", "corp.holding", "atomic.taken"].map(item),
            handle: item("handle"),
            owners: owners(),
        }
    }

    /// How the claim `id` says what it is about. None for other types.
    pub fn right(&self, id: ItemId) -> Option<(Right, Owners)> {
        let at = self.items.iter().position(|&item| item == Some(id))?;
        let right = if at == 0 { Right::State } else { Right::Stake };
        Some((right, self.owners?))
    }
}

/// A declaration.
#[derive(
    Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
pub(crate) enum Node {
    Data(ItemId),
    /// the associated type of this token that an implementation defines
    Defined(ImplId, u32),
}

/// What a way has passed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) struct Passed {
    shared: bool,
    opened: bool,
}

impl Passed {
    const BOTH: Self = Self {
        shared: true,
        opened: true,
    };

    fn join(self, other: Self) -> Self {
        Self {
            shared: self.shared || other.shared,
            opened: self.opened || other.opened,
        }
    }

    fn index(self) -> usize {
        usize::from(self.shared) + 2 * usize::from(self.opened)
    }
}

/// Where a way out of a type ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum End {
    Node(Node),
    Param(u32),
    /// an associated type of what the declaration is given, or a claim that
    /// such a thing settles
    Open(Ty),
    /// a claim that doesn't say what it owns
    Every,
    /// a claim that the solver cannot answer for
    Unknown,
}

type Ways = Vec<(End, Passed)>;

/// Its order is the same in every run, since it is stored with std. A
/// declaration that leads nowhere is left out.
pub(crate) type WayTable = FastMap<Node, Ways>;

/// What the places of declarations settle of the types written there. A
/// question is answered between two rounds over the declarations, when the
/// types can be added to.
#[derive(Default)]
pub(crate) struct Answers {
    known: FastMap<(Node, Ty), Settled>,
    asked: Vec<(Node, Ty)>,
}

impl Answers {
    /// None where it is not known yet.
    pub fn of(&mut self, at: Node, t: Ty) -> Option<Settled> {
        let known = self.known.get(&(at, t)).copied();
        if known.is_none() {
            self.asked.push((at, t));
        }
        known
    }

    /// Answer what was asked. Whether anything was.
    pub fn ask(&mut self, reader: &Reader<'_>, sigs: &mut Sigs) -> bool {
        let mut asked = std::mem::take(&mut self.asked);
        asked.sort_unstable();
        asked.dedup();
        for &(at, t) in &asked {
            let answer = answer(reader, sigs, at, t);
            self.known.insert((at, t), answer);
        }
        !asked.is_empty()
    }

    /// Answer all again. Whether one is another now.
    pub fn renew(&mut self, reader: &Reader<'_>, sigs: &mut Sigs) -> bool {
        if self.known.is_empty() {
            return false;
        }
        // its declarations have the rows as they were
        sigs.solver = Default::default();
        let mut changed = false;
        let mut all: Vec<_> = self.known.keys().copied().collect();
        all.sort_unstable();
        for (at, t) in all {
            let new = answer(reader, sigs, at, t);
            changed |= self.known.insert((at, t), new) != Some(new);
        }
        changed
    }
}

fn answer(reader: &Reader<'_>, sigs: &mut Sigs, at: Node, t: Ty) -> Settled {
    let row = match at {
        Node::Data(id) => Row::Adt(id),
        Node::Defined(id, _) => Row::Impl(id.0 as usize),
    };
    let _row = sigs.owner_reads.note(row);
    let place = match at {
        Node::Data(id) => {
            let a = &sigs.adts[&id];
            Place {
                file: a.file,
                generics: &a.generics,
                bounds: &a.bounds,
                trait_scope: false,
            }
        }
        Node::Defined(id, _) => Place::of_impl(&sigs.impls[id.0 as usize]),
    };
    let Ok(answer) = settle(reader, sigs, &sigs.interner, place, t) else {
        return Settled::Unknown;
    };
    let mut store = std::mem::take(&mut sigs.interner);
    let settled = answer.decode(&mut store, sigs);
    sigs.interner = store;
    settled.unwrap_or(Settled::Unknown)
}

/// Work out what each declaration still to go through leads to: the least
/// answer, by those of the others.
pub(crate) fn lead_all(reader: &Reader<'_>, sigs: &mut Sigs, answers: &mut Answers) {
    let mut rows = Vec::new();
    for id in sigs.owner_adts() {
        let node = Node::Data(id);
        sigs.ways.remove(&node);
        let a = &sigs.adts[&id];
        if a.logical && !a.phantom || sigs.claims.right(id).is_some() {
            continue;
        }
        let mut parts = parts(sigs, id);
        let given = (a.generics.iter().zip(0..))
            .filter(|(g, _)| g.kind == GenericKind::Type)
            .map(|(_, i)| i);
        if sigs.claims.handle == Some(id) {
            let ways = given.map(|i| (End::Param(i), Passed::BOTH)).collect();
            sigs.ways.insert(node, ways);
        } else if a.phantom && !holds_claim(sigs, id, &mut vec![]) {
            let own: Vec<u32> = given.collect();
            parts.extend(own.into_iter().map(|i| sigs.interner.mk(Kind::Param(i))));
        }
        rows.push((node, parts));
    }
    for i in sigs.owner_impls() {
        let imp = &sigs.impls.unrecorded()[i];
        let Some((Def::Item(id), _)) = &imp.interface else {
            continue;
        };
        let members = sigs.traits.get(id).into_iter().flat_map(|t| &t.associated);
        for member in members {
            let node = Node::Defined(ImplId(i as u32), member.token);
            sigs.ways.remove(&node);
            if let Some(value) = imp.associated_value(&member.name) {
                rows.push((node, vec![value]));
            }
        }
    }
    loop {
        let mut table = std::mem::take(&mut sigs.ways);
        let mut changed = false;
        for (node, parts) in &rows {
            let mut store = std::mem::take(&mut sigs.interner);
            let mut walk = Walk {
                sigs,
                table: &table,
                answers,
                of: *node,
                out: table.get(node).cloned().unwrap_or_default(),
            };
            let before = walk.out.len();
            for &t in parts {
                walk.lead(&mut store, t, Passed::default(), 0, &mut vec![]);
            }
            let out = walk.out;
            sigs.interner = store;
            if out.len() > before {
                table.insert(*node, out);
                changed = true;
            }
        }
        sigs.ways = table;
        if !answers.ask(reader, sigs) && !changed {
            break;
        }
    }
}

/// The types of the parts of a struct, enum or union that a value of it has.
fn parts(sigs: &Sigs, id: ItemId) -> Vec<Ty> {
    let a = &sigs.adts[&id];
    let fields = a.fields.iter().filter(|f| !f.logical).map(|f| f.ty);
    let payloads = a.variants.iter().flat_map(|v| v.payload.iter().copied());
    fields.chain(payloads).collect()
}

/// Whether a permission has a claim to memory as a part: it is no more than
/// its parts then.
fn holds_claim(sigs: &Sigs, id: ItemId, seen: &mut Vec<ItemId>) -> bool {
    if seen.contains(&id) {
        return false;
    }
    seen.push(id);
    parts(sigs, id)
        .into_iter()
        .any(|t| match sigs.interner.global_kind(t) {
            Kind::Adt(id, _) => {
                sigs.claims.right(id).is_some()
                    || sigs.adts.get(&id).is_some_and(|a| a.phantom) && holds_claim(sigs, id, seen)
            }
            _ => false,
        })
}

/// Goes through a type written in the declaration `of`.
struct Walk<'a> {
    sigs: &'a Sigs,
    table: &'a WayTable,
    answers: &'a mut Answers,
    of: Node,
    out: Ways,
}

impl Walk<'_> {
    fn end(&mut self, end: End, by: Passed) {
        if !self.out.contains(&(end, by)) {
            self.out.push((end, by));
        }
    }

    /// The ways out of `t`, on a way that has passed `by`. `hidden` says how
    /// many trait value types are around it, and `seen` has the associated
    /// types that are being looked up.
    fn lead(&mut self, store: &mut Interner, t: Ty, by: Passed, hidden: usize, seen: &mut Vec<Ty>) {
        match store.global_kind(t) {
            Kind::Param(i) => self.end(End::Param(i), by),
            Kind::Tuple(l) => {
                for t in store.global_list(l).to_vec() {
                    self.lead(store, t, by, hidden, seen);
                }
            }
            Kind::Array(e, _) | Kind::Slice(e) => self.lead(store, e, by, hidden, seen),
            Kind::Any(_, body) => self.lead(store, body, by, hidden + 1, seen),
            Kind::Adt(id, _) if self.sigs.claims.right(id).is_some() => {
                if size(store, t) > LIMIT || hidden > 0 && hides(store, t) {
                    self.end(End::Every, by.join(Passed::BOTH));
                    return;
                }
                let claim = match self.answers.of(self.of, t) {
                    None => return,
                    Some(Settled::Claim(None)) => return self.end(End::Open(t), by),
                    Some(Settled::Claim(Some(claim))) => claim,
                    _ => return self.end(End::Unknown, by),
                };
                let by = by.join(Passed {
                    shared: claim.shared,
                    opened: claim.opened,
                });
                match claim.names {
                    None => self.end(End::Every, by),
                    Some(Named::Projection(t)) => self.end(End::Open(t), by),
                    Some(Named::Defined(imp, member, t)) => {
                        self.end(End::Node(Node::Defined(imp, member)), by);
                        self.lead(store, t, by, hidden, seen);
                    }
                }
            }
            Kind::Adt(id, l) => {
                // a logical value is about others, and holds none
                let known = self.sigs.adts.get(&id);
                if !known.is_some_and(|a| !a.logical || a.phantom) {
                    return;
                }
                self.end(End::Node(Node::Data(id)), by);
                let args = store.global_list(l).to_vec();
                let table = self.table;
                for &(end, more) in table.get(&Node::Data(id)).into_iter().flatten() {
                    let t = match end {
                        End::Param(i) => args.get(i as usize).copied(),
                        End::Open(t) => Some(store.subst(t, &args)),
                        // the check goes on from the declaration itself
                        End::Node(_) | End::Every | End::Unknown => None,
                    };
                    if let Some(t) = t {
                        self.lead(store, t, by.join(more), hidden, seen);
                    }
                }
            }
            Kind::Associated(id, ..) if Some(id) == self.sigs.model_trait => {}
            Kind::Associated(id, member, ..) => {
                // One of a hidden type, and one that leads to itself with
                // arguments that grow, lead to whatever an implementation
                // defines for it.
                if hidden > 0 && hides(store, t) || size(store, t) > LIMIT || seen.len() > LIMIT {
                    let impls = self.sigs.impls_of_trait.get(&id);
                    let nodes = impls.into_iter().flat_map(|all| all.iter());
                    for imp in nodes.copied().collect::<Vec<_>>() {
                        self.end(End::Node(Node::Defined(imp, member)), by);
                    }
                    return;
                }
                let (imp, member, value) = match self.answers.of(self.of, t) {
                    None => return,
                    Some(Settled::Named(Named::Defined(imp, member, value))) => {
                        (imp, member, value)
                    }
                    Some(Settled::Unknown) => return self.end(End::Unknown, by),
                    _ => return self.end(End::Open(t), by),
                };
                self.end(End::Node(Node::Defined(imp, member)), by);
                if !seen.contains(&t) {
                    seen.push(t);
                    self.lead(store, value, by, hidden, seen);
                    seen.pop();
                }
            }
            // a pointer owns nothing, and neither does a function
            _ => {}
        }
    }
}

/// The declarations at hand and what they lead to.
#[derive(Default)]
struct Graph {
    nodes: Vec<Option<Node>>,
    index: HashMap<Option<Node>, usize>,
    edges: Vec<Vec<(usize, Passed)>>,
}

impl Graph {
    /// The number of a declaration, or of what a claim that says nothing
    /// leads to.
    fn number(&mut self, node: Option<Node>) -> usize {
        *self.index.entry(node).or_insert_with(|| {
            self.nodes.push(node);
            self.nodes.len() - 1
        })
    }

    /// The declarations `from` and all that they lead to.
    fn new(ways: &WayTable, from: &[Node]) -> Self {
        let mut g = Self::default();
        for &node in from {
            g.number(Some(node));
        }
        while let Some(&node) = g.nodes.get(g.edges.len()) {
            let mut own = Vec::new();
            match node {
                Some(node) => {
                    for &(end, by) in ways.get(&node).into_iter().flatten() {
                        match end {
                            End::Node(n) => own.push((g.number(Some(n)), by)),
                            End::Every => own.push((g.number(None), by)),
                            End::Param(_) | End::Open(_) | End::Unknown => {}
                        }
                    }
                }
                None => {
                    let mut all: Vec<_> = ways.keys().copied().collect();
                    all.sort_unstable();
                    let all = all.into_iter().chain(from.iter().copied());
                    own.extend(all.map(|n| (g.number(Some(n)), Passed::default())));
                }
            }
            g.edges.push(own);
        }
        g
    }

    /// The nodes that a way leads back to which passes a shared claim and an
    /// open one. It can go round more than once, so the two may lie anywhere
    /// among the nodes that lead to each other.
    fn circles(&self) -> Vec<bool> {
        let plain: Vec<Vec<usize>> = (self.edges.iter())
            .map(|own| own.iter().map(|(n, _)| *n).collect())
            .collect();
        let mut part = vec![0; plain.len()];
        let mut parts = 0;
        proverb_work::graph::components(&plain, |members| {
            for &n in members {
                part[n] = parts;
            }
            parts += 1;
        });
        let mut passed = vec![Passed::default(); parts];
        for (n, own) in self.edges.iter().enumerate() {
            for &(_, by) in own.iter().filter(|(to, _)| part[*to] == part[n]) {
                passed[part[n]] = passed[part[n]].join(by);
            }
        }
        part.iter().map(|&p| passed[p] == Passed::BOTH).collect()
    }

    /// The shortest such way from `start`, as its steps.
    fn way_back(&self, start: usize) -> Vec<(usize, Passed)> {
        let state = |n: usize, by: Passed| 4 * n + by.index();
        let mut from: Vec<Option<(usize, Passed, usize, Passed)>> =
            vec![None; 4 * self.nodes.len()];
        let mut queue = VecDeque::from([(start, Passed::default())]);
        while let Some((n, passed)) = queue.pop_front() {
            for &(to, by) in &self.edges[n] {
                let next = passed.join(by);
                if from[state(to, next)].is_some() {
                    continue;
                }
                from[state(to, next)] = Some((n, passed, to, by));
                if to == start && next == Passed::BOTH {
                    let mut steps = vec![];
                    let mut at = state(to, next);
                    while let Some((n, passed, to, by)) = from[at] {
                        steps.push((to, by));
                        if n == start && passed == Passed::default() {
                            break;
                        }
                        at = state(n, passed);
                    }
                    steps.reverse();
                    return steps;
                }
                queue.push_back((to, next));
            }
        }
        vec![]
    }
}

/// The declarations still to go through that lead somewhere.
fn pending(sigs: &Sigs) -> Vec<Node> {
    let mut own: Vec<Node> = sigs.owner_adts().into_iter().map(Node::Data).collect();
    for i in sigs.owner_impls() {
        if let Some((Def::Item(id), _)) = &sigs.impls.unrecorded()[i].interface {
            let members = sigs.traits.get(id).into_iter().flat_map(|t| &t.associated);
            own.extend(members.map(|m| Node::Defined(ImplId(i as u32), m.token)));
        }
    }
    own.retain(|n| sigs.ways.contains_key(n));
    own
}

/// Whether a report about `node` belongs to this check. The libraries are
/// checked on their own. Where they lead to something wrong only since a
/// program is there, the program's own declarations say so.
fn at_fault(reader: &Reader<'_>, sigs: &Sigs, node: Node) -> bool {
    let world = &reader.unrecorded().world;
    let file = match node {
        Node::Data(id) => world.item(id).file,
        Node::Defined(i, _) => sigs.impls.unrecorded()[i.0 as usize].file,
    };
    world.client_package().is_none() || !world.is_library(reader.package(file))
}

/// What a message calls `node`.
fn name(reader: &Reader<'_>, sigs: &Sigs, node: Node) -> String {
    let world = &reader.unrecorded().world;
    match node {
        Node::Data(id) => format!("`{}`", world.item(id).name),
        Node::Defined(i, member) => {
            let imp = &sigs.impls.unrecorded()[i.0 as usize];
            let shown = crate::show(reader, sigs, &imp.generics, imp.self_ty);
            let (tr, m) = member_of(sigs, imp.interface.as_ref(), member);
            let tr = tr.map_or("_", |id| world.item(id).name.as_str());
            format!("`<{shown} as {tr}>::{m}`")
        }
    }
}

/// Where a message about `node` points.
fn place(reader: &Reader<'_>, sigs: &Sigs, node: Node) -> (FileId, Span) {
    let world = &reader.unrecorded().world;
    match node {
        Node::Data(id) => {
            let item = world.item(id);
            let decl = reader.node(item.file, item.node);
            (
                item.file,
                decl.child(K::Ident).map_or(decl.span(), |n| n.span()),
            )
        }
        Node::Defined(i, member) => {
            let imp = &sigs.impls.unrecorded()[i.0 as usize];
            let (_, m) = member_of(sigs, imp.interface.as_ref(), member);
            let written = imp.associated.iter().find(|a| a.name == m);
            let at = written.map(|a| reader.node(imp.file, a.node));
            let at = at.and_then(|d| d.child(K::Ident));
            let header = || crate::founded::header(reader, imp.file, imp.node);
            (imp.file, at.map_or_else(header, |n| n.span()))
        }
    }
}

/// The errors for declarations whose ways the solver could not work out. It
/// also gives no answer where something else is wrong, so these are reported
/// only when nothing else is.
pub(crate) fn unanswered(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let unknown = |n: &Node| sigs.ways[n].iter().any(|(end, _)| *end == End::Unknown);
    let report = |n: Node| {
        let (file, at) = place(reader, sigs, n);
        let diagnostic = Diagnostic::new(
            codes::OWNER_CIRCLE,
            format!(
                "what a value of {} owns cannot be worked out",
                name(reader, sigs, n)
            ),
            at,
            "it has a claim to memory whose state or Corp uses what is not supported here yet",
        )
        .help("give the state and the Corp implementations without `Logical` or `Closed` bounds");
        (file, diagnostic)
    };
    pending(sigs)
        .into_iter()
        .filter(|n| unknown(n) && at_fault(reader, sigs, *n))
        .map(report)
        .collect()
}

/// The errors of `types.owner.circle` that a declaration still to go through
/// has a part in. What each leads to is known ([`lead_all`]).
pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let own = pending(sigs);
    let graph = Graph::new(&sigs.ways, &own);
    let circles = graph.circles();
    let name = |n: usize| match graph.nodes[n] {
        Some(node) => name(reader, sigs, node),
        None => "a value of any type, as far as its claim to memory says".to_string(),
    };
    let mut out = Vec::new();
    for (n, node) in own.iter().enumerate() {
        if !circles[n] || !at_fault(reader, sigs, *node) {
            continue;
        }
        let (file, at) = place(reader, sigs, *node);
        let way = graph.way_back(n);
        let mut note = name(n);
        // a claim that says nothing leads back at once
        let untold = way.iter().any(|(to, _)| graph.nodes[*to].is_none());
        for (i, (to, by)) in way.into_iter().enumerate() {
            note += if i == 0 { " owns " } else { ", which owns " };
            note += &name(to);
            if graph.nodes[to].is_none() {
                break;
            }
            note += match (by.shared, by.opened) {
                (true, true) => " together with others and where it can change",
                (true, false) => " together with others",
                (false, true) => " where it can change",
                (false, false) => "",
            };
        }
        let help = if untold {
            "hold a `Claim` whose state implements `Over`, which says the types that it owns"
        } else {
            "hold one of them by a `Weak`, which owns nothing, or give it one owner"
        };
        out.push((
            file,
            Diagnostic::new(
                codes::OWNER_CIRCLE,
                format!("a value of {} could own itself", name(n)),
                at,
                "values tied into a circle would never be cleaned up",
            )
            .note(note)
            .help(help),
        ));
    }
    out
}

fn member_of<'s>(
    sigs: &'s Sigs,
    interface: Option<&(Def, String)>,
    token: u32,
) -> (Option<ItemId>, &'s str) {
    let Some((Def::Item(id), _)) = interface else {
        return (None, "_");
    };
    let mut members = sigs.traits.get(id).into_iter().flat_map(|t| &t.associated);
    let member = members.find(|a| a.token == token);
    (Some(*id), member.map_or("_", |a| a.name.as_str()))
}
