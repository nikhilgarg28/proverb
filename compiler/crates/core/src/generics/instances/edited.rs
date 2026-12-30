//! What an edit of the declarations reaches among the instances of the last
//! check. A declaration of a new name reaches nothing, which is what a new
//! struct is, or a new closure with the implementation it comes with.
use super::*;
use crate::layered::LayeredVec;

/// What has to be followed again.
#[derive(Default)]
pub(super) struct Reached {
    /// The functions whose bodies mention a type that the edit reaches.
    pub bodies: Vec<FnId>,
    /// Those whose bounds do. They start again at unknown types.
    pub starts: Vec<FnId>,
    /// The implementations whose inherited methods start again, by their
    /// positions in the program.
    pub implementations: Vec<usize>,
}

/// The types that an edit reaches, by their ids.
struct Hits(Vec<bool>);

impl Hits {
    fn new(types: &Types, heads: &FxSet<Head>) -> Self {
        let mut hits: Vec<bool> = Vec::with_capacity(types.nodes().len());
        // the parts of a type come before it
        for n in types.nodes() {
            let part = types.parts(n.parts).iter().any(|&t| hits[t as usize]);
            hits.push(part || heads.contains(&n.head));
        }
        Hits(hits)
    }

    fn ty(&self, t: Id) -> bool {
        self.0[t as usize]
    }

    fn list(&self, types: &Types, l: List) -> bool {
        types.parts(l).iter().any(|&t| self.ty(t))
    }

    fn bounds(&self, types: &Types, bounds: &[Bound]) -> bool {
        (bounds.iter()).any(|b| self.list(types, b.args) || b.fixed.iter().any(|f| self.ty(f.1)))
    }

    fn params(&self, types: &Types, params: &Params) -> bool {
        params.iter().any(|p| self.bounds(types, &p.bounds))
    }

    fn body(&self, types: &Types, body: &Body) -> bool {
        body.opened.iter().any(|o| self.ty(o.ty))
            || body.needs.iter().any(|need| match *need {
                Need::Function(_, l) | Need::Bytes(_, l) | Need::End(l) => self.list(types, l),
                Need::Member {
                    args, types: own, ..
                } => self.list(types, args) || self.list(types, own),
                Need::TraitValue { ty, types: hidden } => self.ty(ty) || self.list(types, hidden),
            })
    }

    fn r#trait(&self, types: &Types, t: &Trait) -> bool {
        self.bounds(types, &t.brings)
            || t.members.iter().any(|m| self.params(types, &m.params))
            || (t.assoc_bounds.iter()).any(|(_, b)| self.bounds(types, std::slice::from_ref(b)))
    }
}

/// The positions in each of two tables at which they differ. None if they do
/// not share a library.
fn changed<T: Clone + Eq>(
    old: &LayeredVec<T>,
    new: &LayeredVec<T>,
) -> Option<(Vec<usize>, Vec<usize>)> {
    if old.layers().0 != new.layers().0 {
        return None;
    }
    let at = old.changed_positions(new);
    let within = |len: usize| at.iter().copied().filter(|&i| i < len).collect();
    Some((within(old.len()), within(new.len())))
}

/// The names in one table that the other declares otherwise or not at all,
/// and the reverse.
fn differ<T: Clone + PartialEq>(
    (old, a): (&LayeredVec<T>, &[usize]),
    (new, b): (&LayeredVec<T>, &[usize]),
    name: impl Fn(&T) -> &str,
) -> (Vec<usize>, Vec<usize>) {
    let by_name = |rows: &LayeredVec<T>, at: &[usize]| -> FxMap<String, usize> {
        let named = at.iter().map(|&i| (name(&rows[i]).to_string(), i));
        named.collect()
    };
    let (before, after) = (by_name(old, a), by_name(new, b));
    let gone = a.iter().copied().filter(|&i| {
        let now = after.get(name(&old[i]));
        now.is_none_or(|&j| new[j] != old[i])
    });
    let come = b.iter().copied().filter(|&j| {
        let was = before.get(name(&new[j]));
        was.is_none_or(|&i| new[j] != old[i])
    });
    (gone.collect(), come.collect())
}

impl Follow<'_> {
    /// Bring the kept declarations up to date with the program's, and drop
    /// what was found with those that are others now. None if only a check
    /// from the start can tell what the edit reaches.
    pub(super) fn revise_declarations(&mut self) -> Option<Reached> {
        let p = self.p;
        let mut heads: FxSet<Head> = FxSet::default();
        self.revise_traits()?;
        let known = self.kept.types.sym_count();
        self.revise_types(&mut heads)?;
        let come = self.revise_implementations(known, &mut heads)?;
        let mut reached = Reached {
            implementations: come,
            ..Reached::default()
        };
        self.kept.structs = p.structs.clone();
        self.kept.enums = p.enums.clone();
        self.kept.traits = p.traits.clone();
        self.kept.impls = p.impls.clone();
        if !heads.is_empty() {
            let hits = self.spread(heads)?;
            self.drop_hit(&hits, &mut reached);
        }
        Some(reached)
    }

    /// Only traits of new names can be followed.
    fn revise_traits(&mut self) -> Option<()> {
        let p = self.p;
        if self.kept.traits == p.traits {
            return Some(());
        }
        let old = std::mem::take(&mut self.kept.traits);
        let (a, b) = changed(&old, &p.traits)?;
        let (gone, come) = differ((&old, &a), (&p.traits, &b), |t| &t.name);
        let known = come
            .iter()
            .any(|&i| self.kept.types.known(&p.traits[i].name));
        if !gone.is_empty() || known {
            return None;
        }
        for &i in &b {
            let s = self.kept.types.sym(&p.traits[i].name);
            self.kept.trait_ids.insert(s, i as u32);
        }
        Some(())
    }

    fn revise_types(&mut self, heads: &mut FxSet<Head>) -> Option<()> {
        let p = self.p;
        if self.kept.structs == p.structs && self.kept.enums == p.enums {
            return Some(());
        }
        let structs = std::mem::take(&mut self.kept.structs);
        let enums = std::mem::take(&mut self.kept.enums);
        let (a, b) = changed(&structs, &p.structs)?;
        let (c, d) = changed(&enums, &p.enums)?;
        let (gone, come) = differ((&structs, &a), (&p.structs, &b), |s| &s.name);
        let (gone_enums, come_enums) = differ((&enums, &c), (&p.enums, &d), |e| &e.name);
        let gone = (gone.iter().map(|&i| &*structs[i].name))
            .chain(gone_enums.iter().map(|&i| &*enums[i].name));
        // what was read of each that was declared, if anything was
        let mut before: FxMap<Sym, Option<Arc<Declared>>> = FxMap::default();
        for name in gone {
            let s = self.kept.types.sym(name);
            self.kept.declared_ids.remove(&s);
            before.insert(s, self.kept.declared_read.remove(&s));
        }
        // A type may have been looked for before it was declared.
        let come = (come.iter().map(|&i| &*p.structs[i].name))
            .chain(come_enums.iter().map(|&i| &*p.enums[i].name));
        for name in come {
            if self.kept.types.known(name) {
                let s = self.kept.types.sym(name);
                if !before.contains_key(&s) {
                    heads.insert(Head::Named(s));
                }
            }
        }
        for &i in &b {
            let s = self.kept.types.sym(&p.structs[i].name);
            self.kept.declared_ids.insert(s, (false, i as u32));
        }
        for &i in &d {
            let s = self.kept.types.sym(&p.enums[i].name);
            self.kept.declared_ids.insert(s, (true, i as u32));
        }
        for (s, old) in before {
            // Nothing was found with a declaration that was never read.
            let Some(old) = old else { continue };
            // Most fields say nothing that is read here. The function that
            // ends a value stands among those that are looked at only later.
            let same = |new: Arc<Declared>| *new == *old;
            if old.drop.is_some() || !self.declared_type(s).is_some_and(same) {
                self.kept.declared_read.remove(&s);
                heads.insert(Head::Named(s));
            }
        }
        Some(())
    }

    /// The positions of the implementations that are new or others now. The
    /// names numbered from `known` on are new.
    fn revise_implementations(
        &mut self,
        known: usize,
        heads: &mut FxSet<Head>,
    ) -> Option<Vec<usize>> {
        let p = self.p;
        if self.kept.impls == p.impls {
            return Some(vec![]);
        }
        let old = std::mem::take(&mut self.kept.impls);
        let (a, b) = changed(&old, &p.impls)?;
        let (gone, come) = differ((&old, &a), (&p.impls, &b), |i| &i.name);
        let gone: FxSet<u32> = gone.iter().map(|&i| self.kept.rows[i]).collect();
        if !gone.is_empty() {
            for (&(_, head), of) in &mut self.kept.by_head {
                let len = of.len();
                of.retain(|i| !gone.contains(i));
                if of.len() < len {
                    heads.insert(head);
                }
            }
            for &i in &gone {
                self.kept.implementations[i as usize] = None;
            }
        }
        let mut names: FxMap<&str, u32> = (a.iter())
            .map(|&i| (&*old[i].name, self.kept.rows[i]))
            .filter(|(_, i)| !gone.contains(i))
            .collect();
        // those past the end are among the positions that differ
        self.kept.rows.resize(p.impls.len(), 0);
        let mut asked: FxSet<(Sym, Head)> = FxSet::default();
        for &i in &b {
            let imp = &p.impls[i];
            if let Some(id) = names.remove(&*imp.name) {
                self.kept.rows[i] = id;
                self.kept.places[id as usize] = i as u32;
                continue;
            }
            let id = self.kept.implementations.len() as u32;
            self.kept.implementations.push(None);
            self.kept.places.push(i as u32);
            self.kept.rows[i] = id;
            let head = self.receiver(&imp.ty, imp);
            let r#trait = self.kept.types.sym(&imp.r#trait);
            let of = self.kept.by_head.entry((r#trait, head)).or_default();
            of.push(id);
            if !matches!(head, Head::Named(s) if s as usize >= known) {
                asked.insert((r#trait, head));
            }
        }
        // Implementations do not overlap, so a new one is another answer only
        // where there was none.
        if !asked.is_empty() {
            let types = &self.kept.types;
            for (&(r#trait, args, _), found) in &self.kept.chosen {
                let head = types.node(types.parts(args)[0]).head;
                if found.is_none() && asked.contains(&(r#trait, head)) {
                    heads.insert(head);
                }
            }
        }
        Some(come)
    }

    /// With the types of these heads, those that hold one or have one as an
    /// associated type.
    fn spread(&self, mut heads: FxSet<Head>) -> Option<Hits> {
        let kept = &self.kept;
        let types = &kept.types;
        loop {
            // a built-in type can be anywhere
            if !heads.iter().all(|h| matches!(h, Head::Named(_))) {
                return None;
            }
            let hits = Hits::new(types, &heads);
            let known = heads.len();
            for (&s, d) in &kept.declared_read {
                if d.fields.iter().any(|&t| hits.ty(t)) {
                    heads.insert(Head::Named(s));
                }
            }
            for imp in kept.implementations.iter().flatten() {
                if imp.assocs.iter().any(|a| hits.ty(a.1)) || hits.params(types, &imp.params) {
                    let receiver = types.parts(imp.head)[0];
                    heads.insert(types.node(receiver).head);
                }
            }
            if heads.len() == known {
                let traits = kept.traits_read.values();
                let mut hit = traits.filter(|t| hits.r#trait(types, t));
                return hit.next().is_none().then_some(hits);
            }
        }
    }

    /// Drop what was found for the types that the edit reaches. Whatever
    /// needs an instance at one mentions one itself, so it is followed again
    /// and asks for the instance again.
    fn drop_hit(&mut self, hits: &Hits, reached: &mut Reached) {
        let kept = &mut self.kept;
        let types = &kept.types;
        let scopes: Vec<bool> = (kept.scopes.iter())
            .map(|scope| scope.iter().any(|u| hits.bounds(types, &u.bounds)))
            .collect();
        let hit = |l: List, s: Scope| scopes[s as usize] || hits.list(types, l);
        kept.chosen.retain(|&(_, l, s), _| !hit(l, s));
        (kept.projected).retain(|&(_, _, l, s), t| !hit(l, s) && !hits.ty(*t));
        kept.narrowed.retain(|&(l, s), _| !hit(l, s));
        kept.tables.retain(|&(_, l, s)| !hit(l, s));
        (kept.ended).retain(|&(t, s)| !scopes[s as usize] && !hits.ty(t));
        let (functions, seen) = (&mut kept.functions, &mut kept.seen);
        kept.instances.retain(|i| {
            let hit = hit(i.types, i.scope);
            if hit {
                seen.remove(&(i.function, i.types, i.scope));
                functions[i.function as usize].count -= 1;
            }
            !hit
        });
        for (f, function) in functions.iter().enumerate() {
            let f = f as FnId;
            if (function.body.as_ref()).is_some_and(|body| hits.body(types, body)) {
                reached.bodies.push(f);
            }
            if (function.params.as_ref()).is_some_and(|params| hits.params(types, params)) {
                reached.starts.push(f);
            }
        }
        let (library, _) = self.p.impls.layers();
        for (i, &id) in kept.rows.iter().enumerate().skip(library.len()) {
            if (kept.implementations[id as usize].as_ref())
                .is_some_and(|imp| hits.list(types, imp.head) || hits.params(types, &imp.params))
            {
                reached.implementations.push(i);
            }
        }
    }
}
