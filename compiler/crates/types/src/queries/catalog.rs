//! The trait solver's declarations for a whole package. Each is written for
//! the solver once, when a query first reaches it, and checked once: what it
//! holds depends on the signatures alone, never on who asks.

use super::Builder;
use super::declarations;
use super::matching;
use super::model::*;
use crate::items::{Reader, Sigs};
use crate::record::{Dep, unrecorded};
use crate::ty::FastMap;
use proverb_resolve::ItemId;
use std::sync::{Arc, OnceLock};

type Result<T> = std::result::Result<T, String>;

/// The declarations by item. The signatures own it. It answers for them as
/// they are, so a copy of them, which can then be added to, starts anew.
#[derive(Default)]
pub(crate) struct Catalog {
    nodes: OnceLock<Box<[OnceLock<Box<Node>>]>>,
}

impl Clone for Catalog {
    fn clone(&self) -> Self {
        Self::default()
    }
}

/// A trait with its implementations, or a struct or enum.
pub(super) enum Declaration {
    Trait(Candidates),
    Data(DataDecl),
}

struct Node {
    /// or why the solver cannot represent it
    declaration: Result<Declaration>,
    /// the declarations it names
    needs: Vec<ItemId>,
    closure: OnceLock<Arc<Closure>>,
    /// that it is well formed, where all it needs is represented
    formed: OnceLock<Result<()>>,
    /// that a struct's or enum's fields are well formed too
    fields: OnceLock<Result<()>>,
}

/// The first declaration in error, if one is.
type Verdict = std::result::Result<(), (ItemId, String)>;

/// Every declaration a query that starts at one of them can come to. Those
/// that need each other share it.
struct Closure {
    /// that all of them are represented and well formed, but for what types
    /// hold and implementations define
    formed: Verdict,
    /// that this is well formed too
    verdict: Verdict,
    /// What the declarations and the verdict depend on, beside the
    /// declaration that the query starts at. The revision of a declaration
    /// covers those it names, and that of a trait's set of implementations
    /// covers each of them, so these are the traits with their sets.
    reads: Arc<[Dep]>,
}

/// A trait and all its implementations, found by the receiver.
pub(super) struct Candidates {
    pub declaration: TraitDecl,
    implementations: Vec<ImplDecl>,
    by_head: FastMap<Option<Head>, Vec<u32>>,
    /// that no two implementations apply to one type
    coherent: OnceLock<Result<()>>,
    /// that each implementation meets the trait
    checked: OnceLock<Result<()>>,
}

impl Candidates {
    pub fn new(declaration: TraitDecl, implementations: Vec<ImplDecl>) -> Self {
        let mut by_head: FastMap<Option<Head>, Vec<u32>> = FastMap::default();
        for (i, d) in implementations.iter().enumerate() {
            by_head
                .entry(d.application.receiver.head())
                .or_default()
                .push(i as u32);
        }
        Self {
            declaration,
            implementations,
            by_head,
            coherent: OnceLock::new(),
            checked: OnceLock::new(),
        }
    }
}

impl Node {
    fn new(declaration: Result<Declaration>, needs: Vec<ItemId>) -> Self {
        Self {
            declaration,
            needs,
            closure: OnceLock::new(),
            formed: OnceLock::new(),
            fields: OnceLock::new(),
        }
    }
}

impl Catalog {
    fn node(&self, reader: &Reader<'_>, sigs: &Sigs, id: ItemId) -> &Node {
        let items = reader.unrecorded().world.items.len();
        let nodes = self
            .nodes
            .get_or_init(|| (0..items).map(|_| OnceLock::new()).collect());
        nodes[id.0 as usize].get_or_init(|| {
            let mut builder = Builder::new(reader, sigs, &sigs.interner);
            let declaration = builder.declaration(id);
            Box::new(Node::new(declaration, builder.needs))
        })
    }

    /// A declaration that a query has required.
    fn declaration(&self, id: ItemId) -> Option<&Declaration> {
        let node = self.nodes.get()?.get(id.0 as usize)?.get()?;
        node.declaration.as_ref().ok()
    }
    pub fn interface(&self, id: ItemId) -> Option<&TraitDecl> {
        match self.declaration(id)? {
            Declaration::Trait(t) => Some(&t.declaration),
            Declaration::Data(_) => None,
        }
    }
    pub fn data(&self, id: ItemId) -> Option<&DataDecl> {
        match self.declaration(id)? {
            Declaration::Data(d) => Some(d),
            Declaration::Trait(_) => None,
        }
    }
    /// The implementations of the trait whose receiver could match.
    pub fn candidates(&self, a: &TraitApplication) -> impl Iterator<Item = &ImplDecl> {
        let found = match self.declaration(a.interface) {
            Some(Declaration::Trait(t)) => Some(t),
            _ => None,
        };
        let head = a.receiver.head();
        // A blanket competes with every concrete receiver. For an open
        // receiver the first bucket already includes all blankets.
        let open = head.and(found).map(|t| (t, None));
        found
            .map(|t| (t, head))
            .into_iter()
            .chain(open)
            .flat_map(|(t, head)| {
                t.by_head
                    .get(&head)
                    .into_iter()
                    .flatten()
                    .map(|&i| &t.implementations[i as usize])
            })
    }

    /// Make the declarations of `ids` ready to be asked about with all they
    /// need. An error says that one of those cannot be represented or is
    /// itself in error, so that no answer can be given.
    pub fn require(&self, reader: &Reader<'_>, sigs: &Sigs, ids: &[ItemId]) -> Result<()> {
        self.require_as(reader, sigs, ids, |closure| &closure.verdict)
    }

    /// [`Self::require`] without a check of what types hold and
    /// implementations define: for a query whose answer is an error of one of
    /// those.
    pub fn require_unchecked(
        &self,
        reader: &Reader<'_>,
        sigs: &Sigs,
        ids: &[ItemId],
    ) -> Result<()> {
        self.require_as(reader, sigs, ids, |closure| &closure.formed)
    }

    fn require_as(
        &self,
        reader: &Reader<'_>,
        sigs: &Sigs,
        ids: &[ItemId],
        verdict: fn(&Closure) -> &Verdict,
    ) -> Result<()> {
        for (i, &id) in ids.iter().enumerate() {
            if ids[..i].contains(&id) {
                continue;
            }
            // what is read here is read for the first that asks alone; every
            // one that asks depends on the closure's own list
            let closure = unrecorded(|| {
                let node = self.node(reader, sigs, id);
                match node.closure.get() {
                    Some(known) => known,
                    None => self.close(reader, sigs, id),
                }
            });
            crate::record::record(Dep::Item(id));
            crate::record::replay(&closure.reads);
            verdict(closure).clone().map_err(|(_, e)| e)?;
        }
        Ok(())
    }

    /// The closure of `root`. A trait needs each type that implements it, and
    /// most types need some trait, so most declarations of a package need
    /// each other, and a walk of its own for each would cost their square.
    /// Declarations that need each other have one closure: this finds these
    /// groups (Tarjan's algorithm), each after those that it needs.
    fn close(&self, reader: &Reader<'_>, sigs: &Sigs, root: ItemId) -> &Arc<Closure> {
        /// a declaration whose needs are being followed
        struct Visit<'a> {
            id: ItemId,
            node: &'a Node,
            next: usize,
            /// its place on `open`
            at: usize,
            /// the lowest place on `open` that it is known to come to
            low: usize,
        }
        let mut visits: Vec<Visit> = vec![];
        // the declarations reached whose group is not complete
        let mut open: Vec<(ItemId, &Node)> = vec![];
        let mut places: FastMap<ItemId, usize> = FastMap::default();
        let mut enter = Some(root);
        loop {
            if let Some(id) = enter.take() {
                let node = self.node(reader, sigs, id);
                let at = open.len();
                places.insert(id, at);
                open.push((id, node));
                visits.push(Visit {
                    id,
                    node,
                    next: 0,
                    at,
                    low: at,
                });
            }
            let visit = visits.last_mut().expect("the root is visited last");
            if let Some(&need) = visit.node.needs.get(visit.next) {
                visit.next += 1;
                if self.node(reader, sigs, need).closure.get().is_some() {
                    continue;
                }
                match places.get(&need) {
                    Some(&place) => visit.low = visit.low.min(place),
                    None => enter = Some(need),
                }
                continue;
            }
            let Visit {
                id, node, at, low, ..
            } = visits.pop().expect("just seen");
            if low == at {
                let mut group = open.split_off(at);
                group.sort_unstable_by_key(|(id, _)| *id);
                let closure = Arc::new(self.close_group(reader, sigs, &group));
                for (_, node) in group {
                    // another thread may have found the same
                    let _ = node.closure.set(closure.clone());
                }
            }
            match visits.last_mut() {
                Some(outer) => outer.low = outer.low.min(low),
                None => {
                    debug_assert_eq!(id, root);
                    return node.closure.get().expect("the root's group is complete");
                }
            }
        }
    }

    /// The closure of declarations that need each other, in order, where
    /// that of every other declaration they need is known.
    fn close_group(&self, reader: &Reader<'_>, sigs: &Sigs, group: &[(ItemId, &Node)]) -> Closure {
        let mut needed: Vec<&Arc<Closure>> = vec![];
        for need in group.iter().flat_map(|(_, node)| &node.needs) {
            // one of the group has none yet, unless another thread found it
            if let Some(known) = self.node(reader, sigs, *need).closure.get() {
                needed.push(known);
            }
        }
        needed.sort_unstable_by_key(|c| Arc::as_ptr(c));
        needed.dedup_by_key(|c| Arc::as_ptr(c));

        let own = group
            .iter()
            .filter_map(|(id, node)| Some((*id, node.declaration.as_ref().err()?.clone())));
        let ids: Vec<ItemId> = group.iter().map(|(id, _)| *id).collect();
        // of several errors always the same one, however the walk went
        let formed = needed.iter().filter_map(|c| c.formed.clone().err());
        let formed = match own.chain(formed).min() {
            Some(error) => Err(error),
            None => self.check(sigs, &ids).map_err(|e| (ids[0], e)),
        };
        let verdict = formed.clone().and_then(|()| {
            match needed.iter().filter_map(|c| c.verdict.clone().err()).min() {
                Some(error) => Err(error),
                None => self.check_definitions(&ids).map_err(|e| (ids[0], e)),
            }
        });

        let mut lists: Vec<&Arc<[Dep]>> = needed.iter().map(|c| &c.reads).collect();
        lists.sort_unstable_by_key(|l| l.as_ptr());
        lists.dedup_by_key(|l| l.as_ptr());
        let mut traits = group
            .iter()
            .map(|(id, _)| *id)
            .filter(|id| sigs.traits.contains_key(id))
            .peekable();
        if let ([one], None) = (&lists[..], traits.peek()) {
            let reads = Arc::clone(one);
            return Closure {
                formed,
                verdict,
                reads,
            };
        }
        // whether a struct's or enum's values can be dropped in part, and
        // the sets of traits in error
        let mut reads = Vec::from_iter(sigs.drop_trait.map(Dep::ImplsOfTrait));
        for id in traits {
            reads.extend([Dep::Item(id), Dep::Derived(0), Dep::Derived(1)]);
            // every type has a model, whatever implements the trait
            if Some(id) != sigs.model_trait {
                reads.push(Dep::ImplsOfTrait(id));
            }
        }
        reads.extend(lists.iter().flat_map(|l| l.iter().copied()));
        reads.sort_unstable();
        reads.dedup();
        Closure {
            verdict,
            formed,
            reads: reads.into(),
        }
    }

    /// The declarations of `ids` that are represented.
    fn represented(&self, ids: &[ItemId]) -> Vec<(&Node, &Declaration)> {
        ids.iter()
            .filter_map(|id| {
                let node = self.nodes.get()?[id.0 as usize].get()?;
                Some((&**node, node.declaration.as_ref().ok()?))
            })
            .collect()
    }

    /// Check declarations that are all represented, with all they need among
    /// them.
    fn check(&self, sigs: &Sigs, ids: &[ItemId]) -> Result<()> {
        let nodes = self.represented(ids);
        let traits = || {
            nodes.iter().filter_map(|(_, d)| match d {
                Declaration::Trait(t) => Some(t),
                Declaration::Data(_) => None,
            })
        };
        // no query runs over a trait that requires itself, or one whose
        // implementations define an associated type against the rule: each
        // is reported, and working it out might not end
        for t in traits() {
            if sigs.self_requiring_traits.contains(&t.declaration.id) {
                return Err("a trait requires itself".into());
            }
            if sigs.invalid_associated_traits.contains(&t.declaration.id) {
                return Err("an associated type defined against its rule".into());
            }
        }
        for t in traits() {
            t.coherent
                .get_or_init(|| matching::check_coherence(&t.declaration, &t.implementations))
                .clone()?;
        }
        for (node, declaration) in &nodes {
            node.formed
                .get_or_init(|| match declaration {
                    Declaration::Trait(t) => declarations::check_trait(self, &t.declaration),
                    Declaration::Data(d) => declarations::check_data(self, d),
                })
                .clone()?;
        }
        Ok(())
    }

    /// Check what the types among declarations hold and what the
    /// implementations of the traits define, where [`Self::check`] accepts
    /// the declarations.
    fn check_definitions(&self, ids: &[ItemId]) -> Result<()> {
        let nodes = self.represented(ids);
        for (node, declaration) in &nodes {
            if let Declaration::Data(d) = declaration {
                node.fields
                    .get_or_init(|| declarations::check_fields(self, d))
                    .clone()?;
            }
        }
        for (_, declaration) in &nodes {
            let Declaration::Trait(t) = declaration else {
                continue;
            };
            t.checked
                .get_or_init(|| {
                    t.implementations.iter().try_for_each(|d| {
                        declarations::check_implementation(self, &t.declaration, d)
                    })
                })
                .clone()?;
        }
        Ok(())
    }

    #[cfg(test)]
    pub fn of_trait(declaration: TraitDecl, implementations: Vec<ImplDecl>) -> Self {
        let id = declaration.id;
        let nodes: Box<[_]> = (0..=id.0).map(|_| OnceLock::new()).collect();
        let candidates = Candidates::new(declaration, implementations);
        let node = Node::new(Ok(Declaration::Trait(candidates)), vec![]);
        assert!(nodes[id.0 as usize].set(Box::new(node)).is_ok());
        Self {
            nodes: OnceLock::from(nodes),
        }
    }
}
