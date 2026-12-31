//! The instances a program needs (`gen.recursion`): a program is rejected if
//! it needs a generic function at a type that nests more than 128 deep.
//!
//! It is also rejected if an instance hands out the bytes of a mem block that
//! has none, or whose alignment no block has (`mem.block.uninit`). What hands
//! them out proves that there are some, for blocks of every size.
//!
//! Every instance is followed, as `CoreSpec.Instances` does in the model:
//! from each runtime function at unknown types, and from each default method
//! for each implementation that inherits it. Types share their parts, so a
//! type that doubles its size with each step costs no more than any other.
//!
//! Core names the implementation that a call runs by its evidence, and the
//! model reads that. This check looks the implementation up by its types
//! instead: implementations do not overlap, so there is only one, and types
//! need no evidence of their own then.
//!
//! What a check finds is kept for the next one. An instance is followed again
//! only if what its function's body asks for has changed, or a declaration
//! that it reads.
mod circles;
mod declared;
mod edited;
mod types;

use crate::chapter13::error::{CoreError, Rule};
use crate::chapter13::{self as c, Program};
use crate::intern::{FxMap, FxSet};
pub(crate) use declared::{Ask, asks};
use declared::{
    Binders, Body, Bound, Callable, Declaration, Declared, FnId, Implementation, NEVER, Need,
    Params, STR, Trait,
};
pub use declared::{InstanceUse, instance_uses};
use std::sync::Arc;
use types::{Head, Id, List, NONE, Sym, Types, has};

#[cfg(test)]
mod tests;

/// How deep the type of an instance may nest.
pub const NESTING: u32 = 128;

/// How many instances of one function are followed before giving up.
const INSTANCES: u32 = 1_000_000;

/// Why a program is rejected.
#[derive(Debug)]
pub struct Rejected {
    /// The function whose need is refused.
    pub function: String,
    pub limit: Limit,
    pub detail: String,
    /// What asks for what, from that need back to where the program starts;
    /// for a mem block, back to the function that says which block it is.
    pub steps: Vec<Step>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Limit {
    /// A type nests more than [`NESTING`] deep.
    Nesting,
    /// A function is needed more often than any program needs one.
    Instances,
    /// The bytes of a mem block that no program may have are handed out.
    Block(BadBlock),
    /// A constant, a static or a type needs itself.
    Circle,
}

/// What is wrong with a mem block (`mem.block.uninit`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BadBlock {
    NoBytes,
    Alignment(u64),
}

/// One need on the way to the one that is refused.
#[derive(Debug)]
pub struct Step {
    pub function: String,
    /// The statement in the function's body that has the need.
    pub path: Vec<u32>,
    pub needs: Needs,
}

/// What a statement needs, its types as a message shows them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Needs {
    Function {
        name: String,
        types: Vec<String>,
    },
    /// The `drop` of a value of the type `name<types>` that ends.
    Drop {
        name: String,
        types: Vec<String>,
    },
    /// The bytes of a mem block of the type `name<types>`.
    Bytes {
        name: String,
        types: Vec<String>,
    },
    /// The members of a type that a trait value hides, or that is passed to
    /// a member of a hidden type.
    Members,
}

impl Rejected {
    pub fn error(self) -> CoreError {
        let rule = match self.limit {
            Limit::Nesting | Limit::Instances => Rule::GenRecursion,
            Limit::Block(_) => Rule::MemBlockUninit,
            Limit::Circle => Rule::CheckConstOrder,
        };
        let mut e = CoreError::new(rule, self.detail);
        e.decl = self.function;
        e
    }
}

/// The rules this check is of.
pub const RULES: [Rule; 3] = [
    Rule::GenRecursion,
    Rule::MemBlockUninit,
    Rule::CheckConstOrder,
];

/// The check of a whole program, its library included.
pub fn check(p: &Program) -> Option<Rejected> {
    Instances::default().check(p, Library::Follow).rejected
}

/// Whether to follow what the functions of the library need when nothing in
/// the program calls them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Library {
    Follow,
    /// The library, which is the program's frozen layer, was checked when it
    /// was made.
    Checked,
}

/// The instances found by earlier checks. One value may serve different
/// programs in turn, such as a package with and without its tests.
#[derive(Default)]
pub struct Instances(Option<Box<Kept>>);

pub struct Checked {
    pub rejected: Option<Rejected>,
    /// Whether results of an earlier check were used.
    pub kept: bool,
    /// How many instances were followed, and how many did not have to be.
    pub followed: usize,
    pub reused: usize,
}

impl Instances {
    /// Whether nothing is kept, so that the next check follows everything.
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// How many instances of each function are kept.
    pub fn counts(&self) -> std::collections::BTreeMap<String, u32> {
        let kept = self.0.iter();
        kept.flat_map(|k| k.functions.iter().map(|f| (k.types.name(f.name), f.count)))
            .filter(|(_, n)| *n > 0)
            .map(|(name, n)| (name.to_string(), n))
            .collect()
    }

    pub fn check(&mut self, p: &Program, library: Library) -> Checked {
        if let Some(circle) = circles::check(p, library) {
            return Checked {
                rejected: Some(circle),
                kept: false,
                followed: 0,
                reused: 0,
            };
        }
        if let Some(kept) = self.0.take().filter(|k| k.serves(p, library)) {
            let mut follow = Follow::new(p, *kept, NESTING, INSTANCES);
            // What is kept may be more than the program needs. Only a check
            // from the start may refuse it, and say why.
            if follow.revise() && follow.run_all().is_ok() {
                let followed = follow.followed;
                if !follow.kept.stale() {
                    let reused = follow.kept.instances.len() - followed;
                    self.0 = Some(Box::new(follow.kept));
                    return Checked {
                        rejected: None,
                        kept: true,
                        followed,
                        reused,
                    };
                }
            }
        }
        let mut follow = Follow::start(p, library, NESTING, INSTANCES);
        let rejected = follow.run().err();
        let followed = follow.followed;
        if rejected.is_none() {
            follow.kept.fresh = follow.kept.instances.len();
            self.0 = Some(Box::new(follow.kept));
        }
        Checked {
            rejected,
            kept: false,
            followed,
            reused: 0,
        }
    }
}

type Scope = u32;

const EMPTY: Scope = 0;

/// An unknown type with the bounds that say what is known of it, those that
/// they bring included.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Unknown {
    ty: Id,
    bounds: Arc<[Bound]>,
    linear: bool,
    copy: bool,
}

struct Function {
    name: Sym,
    /// Positions in `Program::fns` and `Program::bodies`.
    at: Option<(u32, Option<u32>)>,
    callable: Option<Kind>,
    params: Option<Params>,
    body: Option<Arc<Body>>,
    /// Its instances so far.
    count: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Runs,
    Drop,
    /// A step that hands out the bytes of a mem block.
    Lends,
}

#[derive(Clone, Copy)]
struct Instance {
    function: FnId,
    types: List,
    scope: Scope,
    /// The instance that needs it, and which of its needs that is.
    by: Option<(u32, u32)>,
}

/// What does not depend on the program's function bodies, and what following
/// them found.
struct Kept {
    // The declarations it was found with.
    structs: crate::layered::LayeredVec<c::StructDecl>,
    enums: crate::layered::LayeredVec<c::EnumDecl>,
    traits: crate::layered::LayeredVec<c::TraitDecl>,
    impls: crate::layered::LayeredVec<c::Impl>,
    const_values: crate::layered::LayeredVec<c::ConstValue>,
    library: Library,
    library_fns: c::Signatures,
    library_bodies: c::Bodies,
    /// The program's functions, if its tables are shared: the next program's
    /// differ in few rows then, which can be told.
    last: Option<(c::Signatures, c::Bodies)>,
    /// Where each function of the program stands, and its body.
    index: FxMap<Sym, Place>,

    types: Types,
    /// The binders of a trait value type by its head's symbol.
    forms: FxMap<Sym, Arc<Binders>>,
    functions: Vec<Function>,
    function_ids: FxMap<Sym, FnId>,
    trait_ids: FxMap<Sym, u32>,
    traits_read: FxMap<Sym, Arc<Trait>>,
    declared_ids: FxMap<Sym, (bool, u32)>,
    declared_read: FxMap<Sym, Arc<Declared>>,
    /// Those of the program and the built-in ones, by the numbers that they
    /// got when they were first seen.
    implementations: Vec<Option<Arc<Implementation>>>,
    /// The number of each row of `Program::impls`, and the row of each
    /// number.
    rows: Vec<u32>,
    places: Vec<u32>,
    by_head: FxMap<(Sym, Head), Vec<u32>>,
    scope_trait: Option<Sym>,
    drop_trait: Option<Sym>,
    /// The implementation of it that a type which is `Discard` has, once one
    /// is asked for.
    drop_of_discard: Option<u32>,

    scopes: Vec<Arc<[Unknown]>>,
    scope_ids: FxMap<Arc<[Unknown]>, Scope>,
    /// The values of constants at their arguments.
    values: FxMap<(Sym, List), Id>,
    chosen: FxMap<(Sym, List, Scope), Option<(u32, List)>>,
    projected: FxMap<(Sym, Sym, List, Scope), Id>,
    narrowed: FxMap<(List, Scope), Scope>,
    ended: FxSet<(Id, Scope)>,
    tables: FxSet<(Sym, List, Scope)>,

    instances: Vec<Instance>,
    seen: FxSet<(FnId, List, Scope)>,
    /// How many instances the last check from the start found.
    fresh: usize,
}

/// Positions in `Program::fns` and `Program::bodies`.
#[derive(Default, Clone, Copy)]
struct Place {
    sig: Option<u32>,
    body: Option<u32>,
}

impl Place {
    fn at(self) -> Option<(u32, Option<u32>)> {
        Some((self.sig?, self.body))
    }
}

/// The program's tables of functions, if a later check can compare its own
/// with them.
fn shared(p: &Program) -> Option<(c::Signatures, c::Bodies)> {
    let shared = p.fns.shared_clients() && p.bodies.shared_clients();
    shared.then(|| (p.fns.clone(), p.bodies.clone()))
}

impl Kept {
    fn serves(&self, p: &Program, library: Library) -> bool {
        self.library == library
            && self.const_values == p.const_values
            && self.library_fns.same_library(&p.fns)
            && self.library_bodies.same_library(&p.bodies)
            && self.scope_trait.map(|s| self.types.name(s)) == p.scope_trait.as_deref()
    }

    fn place_sig(&mut self, name: &str, at: usize) -> Sym {
        let s = self.types.sym(name);
        self.index
            .entry(s)
            .or_default()
            .sig
            .get_or_insert(at as u32);
        s
    }

    fn place_body(&mut self, name: &str, at: usize) -> Sym {
        let s = self.types.sym(name);
        self.index
            .entry(s)
            .or_default()
            .body
            .get_or_insert(at as u32);
        s
    }

    /// Bring `index` up to date with the program's tables. The functions that
    /// may differ, in the order of the program.
    fn place_changed(&mut self, p: &Program) -> Vec<Sym> {
        let last = std::mem::replace(&mut self.last, shared(p));
        let changes = last.as_ref().and_then(|(fns, bodies)| {
            Some((
                fns.client_changes(&p.fns)?,
                bodies.client_changes(&p.bodies)?,
            ))
        });
        let mut touched = vec![];
        let (sigs, bodies) = match (&last, changes) {
            (Some((fns, old)), Some((sigs, bodies))) => {
                for &i in sigs.iter().filter(|&&i| i < fns.len()) {
                    let s = self.types.sym(fns.name(i));
                    let place = self.index.entry(s).or_default();
                    place.sig = place.sig.filter(|&at| at as usize != i);
                    touched.push(s);
                }
                for &i in bodies.iter().filter(|&&i| i < old.len()) {
                    let s = self.types.sym(old.name(i));
                    let place = self.index.entry(s).or_default();
                    place.body = place.body.filter(|&at| at as usize != i);
                    touched.push(s);
                }
                (sigs, bodies)
            }
            _ => {
                let (fns, bodies) = (p.fns.library_len(), p.bodies.library_len());
                let later = |at: Option<u32>, n: usize| at.is_some_and(|at| at as usize >= n);
                for (&s, place) in &mut self.index {
                    if later(place.sig, fns) || later(place.body, bodies) {
                        place.sig = place.sig.filter(|&at| (at as usize) < fns);
                        place.body = place.body.filter(|&at| (at as usize) < bodies);
                        touched.push(s);
                    }
                }
                let to = |from: usize, len: usize| (from..len).collect();
                (to(fns, p.fns.len()), to(bodies, p.bodies.len()))
            }
        };
        for i in sigs.into_iter().filter(|&i| i < p.fns.len()) {
            touched.push(self.place_sig(p.fns.name(i), i));
        }
        for i in bodies.into_iter().filter(|&i| i < p.bodies.len()) {
            touched.push(self.place_body(p.bodies.name(i), i));
        }
        touched.sort_unstable_by_key(|s| (self.index[s].sig, *s));
        touched.dedup();
        for s in &touched {
            if self.index[s].sig.is_none() && self.index[s].body.is_none() {
                self.index.remove(s);
            }
        }
        touched
    }

    /// Most of what is kept may be for functions that have changed since.
    fn stale(&self) -> bool {
        self.instances.len() > 2 * self.fresh + 10_000
    }
}

/// One check of a program.
struct Follow<'p> {
    p: &'p Program,
    kept: Kept,
    depth: u32,
    many: u32,
    followed: usize,
    /// Instances to follow, the next one last.
    todo: Vec<Instance>,
    /// What the instance being followed needs.
    asked: Vec<(FnId, List, Scope, u32)>,
    /// The first of its needs that passes the members of a type that nests
    /// too deep.
    passed: Option<u32>,
    need: u32,
    /// The associated types of unknown types that are being replaced by the
    /// types that bounds say they are: a bound that leads back to one of them
    /// leaves it as it is.
    within: Vec<Id>,
    /// Whether what exists only in proofs is read too: the types that logical
    /// ones name, and erased functions.
    logical: bool,
}

/// What a check found first.
struct Refused {
    by: Option<(u32, u32)>,
    function: FnId,
    limit: Limit,
    detail: String,
    needs: Option<(FnId, List)>,
}

impl<'p> Follow<'p> {
    fn new(p: &'p Program, kept: Kept, depth: u32, many: u32) -> Self {
        Follow {
            p,
            kept,
            depth,
            many,
            followed: 0,
            todo: vec![],
            asked: vec![],
            passed: None,
            need: 0,
            within: vec![],
            logical: false,
        }
    }

    /// A check that follows what every program needs.
    fn start(p: &'p Program, library: Library, depth: u32, many: u32) -> Self {
        let mut follow = Self::empty(p, library, depth, many);
        follow.roots();
        follow
    }

    /// A check that has nothing to follow yet.
    fn empty(p: &'p Program, library: Library, depth: u32, many: u32) -> Self {
        let mut types = Types::default();
        let scope_trait = p.scope_trait.as_deref().map(|t| types.sym(t));
        let drop_trait = c::kernel::drop_trait(p).map(|t| types.sym(&t.name));
        let none: Arc<[Unknown]> = Arc::new([]);
        let mut kept = Kept {
            structs: p.structs.clone(),
            enums: p.enums.clone(),
            traits: p.traits.clone(),
            impls: p.impls.clone(),
            const_values: p.const_values.clone(),
            library,
            library_fns: p.fns.library(),
            library_bodies: p.bodies.library(),
            last: shared(p),
            index: FxMap::default(),
            types,
            forms: FxMap::default(),
            functions: vec![],
            function_ids: FxMap::default(),
            trait_ids: FxMap::default(),
            traits_read: FxMap::default(),
            declared_ids: FxMap::default(),
            declared_read: FxMap::default(),
            implementations: vec![None; p.impls.len()],
            rows: (0..p.impls.len() as u32).collect(),
            places: (0..p.impls.len() as u32).collect(),
            by_head: FxMap::default(),
            scope_trait,
            drop_trait,
            drop_of_discard: None,
            scopes: vec![none.clone()],
            scope_ids: [(none, EMPTY)].into_iter().collect(),
            values: FxMap::default(),
            chosen: FxMap::default(),
            projected: FxMap::default(),
            narrowed: FxMap::default(),
            ended: FxSet::default(),
            tables: FxSet::default(),
            instances: vec![],
            seen: FxSet::default(),
            fresh: 0,
        };
        for i in 0..p.fns.len() {
            kept.place_sig(p.fns.name(i), i);
        }
        for i in 0..p.bodies.len() {
            kept.place_body(p.bodies.name(i), i);
        }
        for (i, t) in p.traits.iter().enumerate() {
            let s = kept.types.sym(&t.name);
            kept.trait_ids.entry(s).or_insert(i as u32);
        }
        for (i, d) in p.structs.iter().enumerate() {
            let s = kept.types.sym(&d.name);
            kept.declared_ids.entry(s).or_insert((false, i as u32));
        }
        for (i, d) in p.enums.iter().enumerate() {
            let s = kept.types.sym(&d.name);
            kept.declared_ids.entry(s).or_insert((true, i as u32));
        }
        let mut follow = Follow::new(p, kept, depth, many);
        for v in p.const_values.iter() {
            follow.know(v);
        }
        for (i, imp) in p.impls.iter().enumerate() {
            let head = follow.receiver(&imp.ty, imp);
            let r#trait = follow.kept.types.sym(&imp.r#trait);
            let list = follow.kept.by_head.entry((r#trait, head)).or_default();
            list.push(i as u32);
        }
        follow
    }

    /// The instances every program needs, used or not: each function at an
    /// unknown type for each type parameter, and each default method for each
    /// implementation that inherits it.
    fn roots(&mut self) {
        let skip = |len: usize| match self.kept.library {
            Library::Follow => 0,
            Library::Checked => len,
        };
        let fns = skip(self.p.fns.library_len());
        let impls = skip(self.p.impls.layers().0.len());
        for i in fns..self.p.fns.len() {
            let (name, sig) = &self.p.fns[i];
            if self.kind(sig) == Some(Kind::Runs) {
                self.at_unknown(name);
            }
        }
        for i in impls..self.p.impls.len() {
            self.inherited(i);
        }
        self.start_with_asked();
    }

    /// The first asked for is followed first.
    fn start_with_asked(&mut self) {
        let asked = std::mem::take(&mut self.asked);
        let roots = asked
            .into_iter()
            .map(|(function, types, scope, _)| Instance {
                function,
                types,
                scope,
                by: None,
            });
        self.todo.extend(roots.rev());
    }

    /// Bring what is kept up to date with the program. False if it can't be:
    /// a trait is another one now, or a function has other type parameters,
    /// or none runs under its name any more.
    fn revise(&mut self) -> bool {
        let Some(reached) = self.revise_declarations() else {
            return false;
        };
        let touched = self.kept.place_changed(self.p);
        let mut changed: FxSet<FnId> = FxSet::default();
        for s in touched {
            let known = self.kept.function_ids.get(&s).copied();
            let place = self.kept.index.get(&s).and_then(|place| place.at());
            if let Some(f) = known {
                self.kept.functions[f as usize].at = place;
            }
            let Some(place) = place else { continue };
            let (name, sig) = &self.p.fns[place.0 as usize];
            let Some(f) = known else {
                if Callable::runs(sig) {
                    self.at_unknown(name);
                }
                continue;
            };
            let old = &self.kept.functions[f as usize];
            if old.callable != kind(sig) {
                return false;
            }
            let (params, body) = (old.params.clone(), old.body.clone());
            if params.is_some_and(|old| old != self.function_params(sig)) {
                return false;
            }
            if let Some(old) = body {
                let new = self.read_body(f);
                if *old != *new {
                    self.kept.functions[f as usize].body = Some(new);
                    changed.insert(f);
                }
            } else if Callable::runs(sig) {
                // it was only named until now
                self.at_unknown(name);
            }
        }
        let lives = |f: &Self, g: FnId| f.kept.functions[g as usize].at.is_some();
        for f in reached.starts {
            let runs = self.kept.functions[f as usize].callable == Some(Kind::Runs);
            if runs && lives(self, f) {
                let name = self.name(f).to_string();
                self.at_unknown(&name);
            }
        }
        for i in reached.implementations {
            self.inherited(i);
        }
        changed.extend(reached.bodies.into_iter().filter(|&f| lives(self, f)));
        self.start_with_asked();
        if !changed.is_empty() {
            for i in 0..self.kept.instances.len() {
                let follow = changed.contains(&self.kept.instances[i].function);
                // a refusal is reported by a check from the start
                if follow && self.follow(i as u32).is_err() {
                    return false;
                }
            }
        }
        true
    }

    fn run(&mut self) -> Result<(), Rejected> {
        self.run_all().map_err(|refused| self.explain(refused))
    }

    fn run_all(&mut self) -> Result<(), Refused> {
        while let Some(i) = self.todo.pop() {
            if i.by.is_none() && self.too_deep(i.types) {
                let name = self.name(i.function);
                return Err(Refused {
                    by: None,
                    function: i.function,
                    limit: Limit::Nesting,
                    detail: format!(
                        "{name} is needed at a type that nests more than {} deep",
                        self.depth
                    ),
                    needs: None,
                });
            }
            if !self.kept.seen.insert((i.function, i.types, i.scope)) {
                continue;
            }
            let f = &mut self.kept.functions[i.function as usize];
            f.count += 1;
            if f.count > self.many {
                let name = self.name(i.function);
                return Err(Refused {
                    by: i.by,
                    function: i.function,
                    limit: Limit::Instances,
                    detail: format!("{name} is needed at more than {} lists of types", self.many),
                    needs: Some((i.function, i.types)),
                });
            }
            self.kept.instances.push(i);
            self.follow(self.kept.instances.len() as u32 - 1)?;
        }
        Ok(())
    }

    /// Find what an instance needs, and leave it to be followed.
    fn follow(&mut self, at: u32) -> Result<(), Refused> {
        self.followed += 1;
        let i = self.kept.instances[at as usize];
        let body = self.body_of(i.function);
        let (env, scope) = self.environment(&body, i.types, i.scope);
        let lent = self.ask_all(&body, &env, scope);
        let passed = self.passed.take();
        let asked = std::mem::take(&mut self.asked);
        let deep = |f: &Self, function, n, needs, what: String| Refused {
            by: Some((at, n)),
            function,
            limit: Limit::Nesting,
            detail: format!(
                "{} {what} a type that nests more than {} deep",
                f.name(function),
                f.depth
            ),
            needs,
        };
        if let Some(&(g, types, _, n)) = asked.iter().find(|a| self.too_deep(a.1)) {
            let what = format!("needs {} at", self.name(g));
            return Err(deep(self, i.function, n, Some((g, types)), what));
        }
        if let Some(n) = passed {
            let what = "passes the members of".to_string();
            return Err(deep(self, i.function, n, None, what));
        }
        if let Some((n, g, types, bad)) = lent {
            let what = match bad {
                BadBlock::NoBytes => "that has no bytes",
                BadBlock::Alignment(_) => "whose alignment is not a power of two of at most 2^28",
            };
            let (f, g_name) = (self.name(i.function), self.name(g));
            return Err(Refused {
                by: Some((at, n)),
                function: i.function,
                limit: Limit::Block(bad),
                detail: format!("{f} calls {g_name} on a mem block {what}"),
                needs: Some((g, types)),
            });
        }
        for &(function, types, scope, n) in asked.iter().rev() {
            if !self.kept.seen.contains(&(function, types, scope)) {
                self.todo.push(Instance {
                    function,
                    types,
                    scope,
                    by: Some((at, n)),
                });
            }
        }
        // keep the allocation
        self.asked = asked;
        self.asked.clear();
        Ok(())
    }

    /// The types that a body is written over at its function's `types`: those,
    /// and the unknown ones that it opens, with the scope that says what is
    /// known of them.
    fn environment(&mut self, body: &Body, types: List, scope: Scope) -> (Vec<Id>, Scope) {
        let mut env: Vec<Id> = self.kept.types.parts(types).to_vec();
        let mut scope = scope;
        for o in &body.opened {
            let ty = self.close(o.ty, &env, scope);
            scope = self.open(ty, &o.unknown, scope);
            env.extend(&o.unknown);
        }
        (env, scope)
    }

    /// Ask for what the body needs there. The first of its needs that hands
    /// out the bytes of a mem block no program may have, if one does.
    fn ask_all(
        &mut self,
        body: &Body,
        env: &[Id],
        scope: Scope,
    ) -> Option<(u32, FnId, List, BadBlock)> {
        let mut lent = None;
        for (n, need) in body.needs.iter().enumerate() {
            self.need = n as u32;
            match *need {
                Need::Function(g, types) => {
                    let types = self.close_list(types, env, scope);
                    self.ask(g, types, scope);
                }
                Need::Member {
                    r#trait,
                    args,
                    name,
                    types,
                } => {
                    let args = self.close_list(args, env, scope);
                    let types = self.close_list(types, env, scope);
                    self.member(r#trait, args, name, types, scope);
                }
                Need::Bytes(g, types) => {
                    let types = self.close_list(types, env, scope);
                    if lent.is_none()
                        && let Some(bad) = self.bad_block(types)
                    {
                        lent = Some((n as u32, g, types, bad));
                    }
                }
                Need::End(types) => {
                    let types = self.close_list(types, env, scope);
                    for t in self.kept.types.parts(types).clone().iter() {
                        self.ends(*t, scope, 0);
                    }
                }
                Need::TraitValue { ty, types } => {
                    let ty = self.close(ty, env, scope);
                    let types = self.close_list(types, env, scope);
                    let types = self.kept.types.parts(types).clone();
                    for (t, bounds) in types.iter().zip(self.bounds_of(ty, &types)) {
                        self.pass(*t, bounds.0, scope);
                    }
                }
            }
        }
        lent
    }

    /// What is wrong with a mem block of the size and alignment `types`, as
    /// far as they are known.
    fn bad_block(&self, types: List) -> Option<BadBlock> {
        let known = |t: &Id| match self.kept.types.node(*t).head {
            Head::Const(n) => Some(n),
            _ => None,
        };
        let [size, align] = &self.kept.types.parts(types)[..] else {
            return None;
        };
        if known(size) == Some(0) {
            return Some(BadBlock::NoBytes);
        }
        known(align)
            .filter(|&n| proverb_target::alignment(n).is_none())
            .map(BadBlock::Alignment)
    }

    /// Whether `function` hands out the bytes of a mem block it may not have,
    /// whatever its own type parameters are.
    fn lends_bad_block(&self, function: &str) -> bool {
        let mut alone = Follow::empty(self.p, self.kept.library, self.depth, self.many);
        alone.at_unknown(function);
        alone.start_with_asked();
        let refused = alone.run_all().err();
        refused.is_some_and(|r| matches!(r.limit, Limit::Block(_)))
    }

    fn too_deep(&self, types: List) -> bool {
        let parts = self.kept.types.parts(types);
        parts.iter().any(|&t| self.nests_too_deep(t))
    }

    fn nests_too_deep(&self, t: Id) -> bool {
        self.kept.types.node(t).depth > self.depth
    }

    fn name(&self, f: FnId) -> &str {
        self.kept.types.name(self.kept.functions[f as usize].name)
    }

    fn explain(&mut self, r: Refused) -> Rejected {
        /// Enough of the way back to tell what repeats.
        const STEPS: usize = 1000;
        let mut steps = vec![];
        let (mut by, mut needs) = (r.by, r.needs);
        while let Some((at, n)) = by
            && steps.len() < STEPS
        {
            let i = self.kept.instances[at as usize];
            let function = self.name(i.function).to_string();
            let path = self.path_of(i.function, n as usize);
            let needed = match needs {
                Some((g, types)) => self.needs(g, types),
                None => Needs::Members,
            };
            steps.push(Step {
                function,
                path,
                needs: needed,
            });
            (by, needs) = (i.by, Some((i.function, i.types)));
        }
        if let Limit::Block(_) = r.limit {
            let says = steps.iter().position(|s| self.lends_bad_block(&s.function));
            steps.truncate(says.map_or(steps.len(), |i| i + 1));
        }
        Rejected {
            function: self.name(r.function).to_string(),
            limit: r.limit,
            detail: r.detail,
            steps,
        }
    }

    fn needs(&self, g: FnId, types: List) -> Needs {
        let types = self.kept.types.parts(types).iter();
        let types: Vec<_> = types.map(|&t| self.kept.types.show(t, 4)).collect();
        let function = &self.kept.functions[g as usize];
        if let Some((at, _)) = function.at
            && let sig = &self.p.fns[at as usize].1
            && let Some((_, (_, first))) = sig.params.first()
        {
            // a block is given by its place or by a pointer to it
            let first = match first {
                c::Ty::Ptr { target } if function.callable == Some(Kind::Lends) => target,
                ty => ty,
            };
            if let c::Ty::Named { name, .. } = first {
                let name = name.to_string();
                if function.callable == Some(Kind::Lends) {
                    return Needs::Bytes { name, types };
                }
                // the `drop` of an implementation has the type's own parameters
                if sig.drop_def {
                    return Needs::Drop { name, types };
                }
            }
        }
        Needs::Function {
            name: self.name(g).to_string(),
            types,
        }
    }

    // -----------------------------------------------------------------------
    // Declarations

    fn kind(&self, sig: &c::FnSig) -> Option<Kind> {
        let followed = match sig.intrinsic {
            None => sig.erased,
            // a constant may not lead to it
            Some(intrinsic) => intrinsic == c::Intrinsic::Abort,
        };
        if self.logical && followed {
            return Some(Kind::Runs);
        }
        kind(sig)
    }

    fn callable(&mut self, name: &str) -> Option<Callable> {
        let s = self.kept.types.sym(name);
        let f = match self.kept.function_ids.get(&s) {
            Some(&f) => f,
            None => {
                let at = self.kept.index.get(&s).and_then(|place| place.at());
                let callable = at.and_then(|(sig, _)| self.kind(&self.p.fns[sig as usize].1));
                self.add_function(s, at, callable)
            }
        };
        Some(match self.kept.functions[f as usize].callable? {
            Kind::Runs => Callable::Function(f),
            Kind::Drop => Callable::Drop,
            Kind::Lends => Callable::Lends(f),
        })
    }

    /// The signature of a function that the program declares.
    fn signature_of(&mut self, name: &str) -> Option<&'p c::FnSig> {
        let s = self.kept.types.sym(name);
        let (sig, _) = self.kept.index.get(&s)?.at()?;
        Some(&self.p.fns[sig as usize].1)
    }

    fn add_function(
        &mut self,
        name: Sym,
        at: Option<(u32, Option<u32>)>,
        callable: Option<Kind>,
    ) -> FnId {
        let f = self.kept.functions.len() as FnId;
        self.kept.functions.push(Function {
            name,
            at,
            callable,
            params: None,
            body: None,
            count: 0,
        });
        self.kept.function_ids.insert(name, f);
        f
    }

    /// A function that the language provides, with what it needs.
    fn built_in(&mut self, name: Sym, params: Params, body: Body) -> FnId {
        let f = self.add_function(name, None, Some(Kind::Runs));
        let function = &mut self.kept.functions[f as usize];
        function.params = Some(params);
        function.body = Some(Arc::new(body));
        f
    }

    fn params_of(&mut self, f: FnId) -> Params {
        let function = &self.kept.functions[f as usize];
        if let Some(params) = &function.params {
            return params.clone();
        }
        let p = self.p;
        let params = match function.at {
            Some((sig, _)) => self.function_params(&p.fns[sig as usize].1),
            None => Arc::new([]),
        };
        self.kept.functions[f as usize].params = Some(params.clone());
        params
    }

    fn body_of(&mut self, f: FnId) -> Arc<Body> {
        if let Some(body) = &self.kept.functions[f as usize].body {
            return body.clone();
        }
        let body = self.read_body(f);
        self.kept.functions[f as usize].body = Some(body.clone());
        body
    }

    fn read_body(&mut self, f: FnId) -> Arc<Body> {
        let p = self.p;
        let Some((sig, Some(body))) = self.kept.functions[f as usize].at else {
            return Arc::default();
        };
        let (name, sig) = &p.fns[sig as usize];
        Arc::new(self.body(name, &sig.type_params, body as usize))
    }

    /// The statement of `f` that has its need number `n`.
    fn path_of(&mut self, f: FnId, n: usize) -> Vec<u32> {
        let p = self.p;
        let Some((sig, Some(body))) = self.kept.functions[f as usize].at else {
            return vec![];
        };
        let sig = &p.fns[sig as usize].1;
        let body = p.bodies.read(body as usize);
        self.place_of(&sig.type_params, &body, n)
            .unwrap_or_default()
    }

    fn trait_named(&self, name: Sym) -> Option<&'p c::TraitDecl> {
        let p = self.p;
        let at = *self.kept.trait_ids.get(&name)?;
        Some(&p.traits[at as usize])
    }

    fn declared_trait(&mut self, name: Sym) -> Option<Arc<Trait>> {
        if let Some(t) = self.kept.traits_read.get(&name) {
            return Some(t.clone());
        }
        let t = self.trait_named(name)?;
        let t = Arc::new(self.read_trait(t));
        self.kept.traits_read.insert(name, t.clone());
        Some(t)
    }

    fn declared_type(&mut self, name: Sym) -> Option<Arc<Declared>> {
        if let Some(d) = self.kept.declared_read.get(&name) {
            return Some(d.clone());
        }
        let p = self.p;
        let d = match *self.kept.declared_ids.get(&name)? {
            (false, i) => Declaration::Struct(&p.structs[i as usize]),
            (true, i) => Declaration::Enum(&p.enums[i as usize]),
        };
        let d = Arc::new(self.read_declared(d));
        self.kept.declared_read.insert(name, d.clone());
        Some(d)
    }

    fn implementation_at(&mut self, i: u32) -> Arc<Implementation> {
        if let Some(imp) = &self.kept.implementations[i as usize] {
            return imp.clone();
        }
        let p = self.p;
        let row = self.kept.places[i as usize];
        let imp = Arc::new(self.read_implementation(&p.impls[row as usize]));
        self.kept.implementations[i as usize] = Some(imp.clone());
        imp
    }

    // -----------------------------------------------------------------------
    // Types at an instance

    fn intern_scope(&mut self, scope: Vec<Unknown>) -> Scope {
        let scope: Arc<[Unknown]> = scope.into();
        if let Some(&s) = self.kept.scope_ids.get(&scope) {
            return s;
        }
        let s = self.kept.scopes.len() as Scope;
        self.kept.scopes.push(scope.clone());
        self.kept.scope_ids.insert(scope, s);
        s
    }

    /// The scope, if any of the types is not known.
    fn scope_for(&self, types: List, scope: Scope) -> Scope {
        if scope != EMPTY && self.kept.types.list_has(types, has::UNKNOWN) {
            scope
        } else {
            EMPTY
        }
    }

    /// The type with its type parameters replaced and each associated type
    /// replaced by its definition, where it has one.
    fn close(&mut self, t: Id, env: &[Id], scope: Scope) -> Id {
        let n = self.kept.types.node(t);
        if n.has & (has::PARAM | has::ASSOC) == 0 {
            return t;
        }
        if let Head::Param(i) = n.head {
            return env.get(i as usize).copied().unwrap_or(t);
        }
        let parts = self.close_list(n.parts, env, scope);
        match n.head {
            Head::Assoc(i, name) => self.project(i, name, parts, scope),
            Head::Constant(k) if let Some(&value) = self.kept.values.get(&(k, parts)) => value,
            head => self.kept.types.make(head, parts),
        }
    }

    fn close_list(&mut self, ts: List, env: &[Id], scope: Scope) -> List {
        if !self.kept.types.list_has(ts, has::PARAM | has::ASSOC) {
            return ts;
        }
        let len = self.kept.types.parts(ts).len();
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            let t = self.kept.types.parts(ts)[i];
            out.push(self.close(t, env, scope));
        }
        self.kept.types.list(&out)
    }

    /// The type with only its type parameters replaced.
    fn replace(&mut self, t: Id, env: &[Id]) -> Id {
        let n = self.kept.types.node(t);
        if n.has & has::PARAM == 0 {
            return t;
        }
        if let Head::Param(i) = n.head {
            return env.get(i as usize).copied().unwrap_or(t);
        }
        let parts = self.replace_list(n.parts, env);
        self.kept.types.make(n.head, parts)
    }

    fn replace_list(&mut self, ts: List, env: &[Id]) -> List {
        let ts = self.kept.types.parts(ts).clone();
        let out: Vec<Id> = ts.iter().map(|&t| self.replace(t, env)).collect();
        self.kept.types.list(&out)
    }

    fn replace_bound(&mut self, b: &Bound, env: &[Id]) -> Bound {
        let fixed = b.fixed.iter().map(|&(n, t)| (n, self.replace(t, env)));
        let fixed = fixed.collect();
        Bound {
            r#trait: b.r#trait,
            args: self.replace_list(b.args, env),
            fixed,
        }
    }

    fn close_bound(&mut self, b: &Bound, env: &[Id], scope: Scope) -> Bound {
        let fixed = b.fixed.iter().map(|&(n, t)| (n, self.close(t, env, scope)));
        let fixed = fixed.collect();
        Bound {
            r#trait: b.r#trait,
            args: self.close_list(b.args, env, scope),
            fixed,
        }
    }

    /// The associated type `name` of the closed types `args`, receiver first.
    fn project(&mut self, i: Sym, name: Sym, args: List, scope: Scope) -> Id {
        let recv = self.kept.types.parts(args).first().copied();
        let head = recv.map(|t| self.kept.types.node(t).head);
        match head {
            Some(Head::Unknown(..)) => {
                let same = self.kept.types.make(Head::Assoc(i, name), args);
                if self.within.contains(&same) {
                    return same;
                }
                self.within.push(same);
                let fixed = self.fixed(i, name, args, scope);
                let fixed = fixed.map(|t| self.close(t, &[], scope));
                self.within.pop();
                fixed.unwrap_or(same)
            }
            None
            | Some(Head::Undefined(_) | Head::Assoc(..) | Head::Binder(..) | Head::Param(_)) => {
                self.kept.types.make(Head::Assoc(i, name), args)
            }
            Some(_) => {
                let key = (i, name, args, self.scope_for(args, scope));
                let plain = self.within.is_empty();
                if plain && let Some(&t) = self.kept.projected.get(&key) {
                    return t;
                }
                let found = self.implementation(i, args, scope).and_then(|(imp, env)| {
                    let imp = self.implementation_at(imp);
                    let t = imp.assocs.iter().find(|a| a.0 == name)?.1;
                    let env = self.kept.types.parts(env).clone();
                    Some(self.close(t, &env, scope))
                });
                let t = match found {
                    Some(t) => t,
                    None => self.kept.types.make(Head::Assoc(i, name), args),
                };
                if plain {
                    self.kept.projected.insert(key, t);
                }
                t
            }
        }
    }

    /// The type that a bound of the unknown receiver says the associated type
    /// is.
    fn fixed(&mut self, i: Sym, name: Sym, args: List, scope: Scope) -> Option<Id> {
        let args = self.kept.types.parts(args).clone();
        let entries = self.kept.scopes[scope as usize].clone();
        let unknown = entries.iter().find(|u| u.ty == args[0])?;
        unknown.bounds.iter().find_map(|b| {
            let fixed = b.fixed.iter().find(|f| f.0 == name)?.1;
            (b.r#trait == i && self.same(b.args, &args[1..], scope)).then_some(fixed)
        })
    }

    /// Whether the arguments of a bound in scope are the closed types `args`.
    fn same(&mut self, bound: List, args: &[Id], scope: Scope) -> bool {
        let bound = self.close_list(bound, &[], scope);
        **self.kept.types.parts(bound) == *args
    }

    /// The implementation of a trait for the closed types `args`, receiver
    /// first, and the types of its type parameters. None for an unknown
    /// receiver, of which only a bound says that there is one.
    fn implementation(&mut self, i: Sym, args: List, scope: Scope) -> Option<(u32, List)> {
        let recv = *self.kept.types.parts(args).first()?;
        let head = outer(self.kept.types.node(recv).head)?;
        let key = (i, args, self.scope_for(args, scope));
        if let Some(&found) = self.kept.chosen.get(&key) {
            return found;
        }
        // A `Discard` tuple meets `Drop` through the built-in implementation,
        // as the type checker supplies it (`values.drop.discard`), not
        // through the generated implementation for tuples.
        if Some(i) == self.kept.drop_trait && head == Head::Tuple && self.discard(recv, scope, FUEL)
        {
            let c = self.kept.drop_of_discard.unwrap_or_else(|| {
                let imp = Arc::new(self.drop_of_discard(i));
                self.kept.implementations.push(Some(imp));
                // built in, so it has no row in the program
                self.kept.places.push(u32::MAX);
                self.kept.implementations.len() as u32 - 1
            });
            self.kept.drop_of_discard = Some(c);
            let found = self.applies(c, args, scope).map(|env| (c, env));
            self.kept.chosen.insert(key, found);
            return found;
        }
        let candidates = self.kept.by_head.get(&(i, head)).cloned();
        let mut found = candidates
            .into_iter()
            .flatten()
            .find_map(|c| Some((c, self.applies(c, args, scope)?)));
        if found.is_none() && head == Head::Tuple && Some(i) == self.kept.scope_trait {
            let n = self
                .kept
                .types
                .parts(self.kept.types.node(recv).parts)
                .len();
            if n >= 2 {
                let imp = Arc::new(self.scope_of_tuples(i, n));
                let c = self.kept.implementations.len() as u32;
                self.kept.implementations.push(Some(imp));
                self.kept.places.push(u32::MAX);
                self.kept.by_head.entry((i, head)).or_default().push(c);
                found = self.applies(c, args, scope).map(|env| (c, env));
            }
        }
        // a checked program asks for the `drop` of a type without one only
        // where the type is `Discard`
        if found.is_none() && Some(i) == self.kept.drop_trait {
            let c = self.kept.drop_of_discard.unwrap_or_else(|| {
                let imp = Arc::new(self.drop_of_discard(i));
                self.kept.implementations.push(Some(imp));
                // built in, so it has no row in the program
                self.kept.places.push(u32::MAX);
                self.kept.implementations.len() as u32 - 1
            });
            self.kept.drop_of_discard = Some(c);
            self.kept.by_head.entry((i, head)).or_default().push(c);
            found = self.applies(c, args, scope).map(|env| (c, env));
        }
        self.kept.chosen.insert(key, found);
        found
    }

    /// The types of an implementation's type parameters at `args`, if it is
    /// for those.
    fn applies(&mut self, i: u32, args: List, scope: Scope) -> Option<List> {
        let imp = self.implementation_at(i);
        let head = self.kept.types.parts(imp.head).clone();
        let args = self.kept.types.parts(args).clone();
        if head.len() != args.len() {
            return None;
        }
        let mut env = vec![None; imp.params.len()];
        for (&formal, &t) in head.iter().zip(args.iter()) {
            if !self.kept.types.matches(formal, t, &mut env) {
                return None;
            }
        }
        // each type parameter occurs in the receiver or an argument
        let env: Option<Vec<Id>> = env.into_iter().collect();
        let env = env?;
        for (&formal, &t) in head.iter().zip(args.iter()) {
            if self.kept.types.has(formal, has::ASSOC) {
                let formal = self.close(formal, &env, scope);
                if self.settle(formal) != self.settle(t) {
                    return None;
                }
            }
        }
        Some(self.kept.types.list(&env))
    }

    /// The type as other instances see it: every associated type that has no
    /// definition is the same unknown type.
    fn settle(&mut self, t: Id) -> Id {
        let n = self.kept.types.node(t);
        if n.has & has::ASSOC == 0 {
            return t;
        }
        if let Head::Assoc(..) = n.head {
            let hidden = self.kept.types.hidden(t);
            return self.kept.types.leaf(Head::Undefined(hidden));
        }
        let parts = self.settle_list(n.parts);
        self.kept.types.make(n.head, parts)
    }

    fn settle_list(&mut self, ts: List) -> List {
        if !self.kept.types.list_has(ts, has::ASSOC) {
            return ts;
        }
        let ts = self.kept.types.parts(ts).clone();
        let out: Vec<Id> = ts.iter().map(|&t| self.settle(t)).collect();
        self.kept.types.list(&out)
    }

    // -----------------------------------------------------------------------
    // Unknown types

    /// The scope with the unknown types `types` for the parameters `params`,
    /// bounded as those are at `env`.
    fn unknown(&mut self, params: &Params, types: &[Id], env: &[Id], scope: Scope) -> Scope {
        if params.is_empty() {
            return scope;
        }
        let new = params
            .iter()
            .zip(types)
            .map(|(p, &ty)| {
                let bounds = p.bounds.iter().map(|b| self.close_bound(b, env, scope));
                let bounds = bounds.collect();
                Unknown {
                    ty,
                    bounds: self.brought(ty, bounds, scope),
                    linear: p.linear,
                    copy: p.copy,
                }
            })
            .collect();
        self.enter(new, scope)
    }

    fn enter(&mut self, new: Vec<Unknown>, scope: Scope) -> Scope {
        let old = self.kept.scopes[scope as usize].clone();
        let mut entries: Vec<Unknown> = old
            .iter()
            .filter(|u| new.iter().all(|n| n.ty != u.ty))
            .cloned()
            .collect();
        entries.extend(new);
        self.intern_scope(entries)
    }

    /// The closed bounds of `t` with those that they bring.
    fn brought(&mut self, t: Id, bounds: Vec<Bound>, scope: Scope) -> Arc<[Bound]> {
        let mut out: Vec<Bound> = vec![];
        for b in bounds {
            let Some(d) = self.declared_trait(b.r#trait) else {
                continue;
            };
            let args = self.kept.types.parts(b.args).clone();
            let env: Vec<Id> = std::iter::once(t).chain(args.iter().copied()).collect();
            out.push(b);
            // the first is the trait itself
            for s in &d.brings[1..] {
                let s = self.close_bound(s, &env, scope);
                if !out.contains(&s) {
                    out.push(s);
                }
            }
        }
        out.into()
    }

    /// The bounds of each binder of the closed trait value type `ty`, with
    /// `by` in place of the binders.
    fn bounds_of(&mut self, ty: Id, by: &[Id]) -> Vec<(Vec<Bound>, bool)> {
        let n = self.kept.types.node(ty);
        let Head::Any(form) = n.head else {
            return vec![];
        };
        let form = self.kept.forms[&form].clone();
        let parts = self.kept.types.parts(n.parts).clone();
        let mut parts = parts.iter();
        let mut bounds = |f: &mut Self, all: &[(Sym, usize, Vec<Sym>)]| -> Vec<Bound> {
            all.iter()
                .map(|&(r#trait, len, ref names)| {
                    let args = parts.by_ref().take(len);
                    let args: Vec<Id> = args.map(|&t| f.kept.types.unbind(t, 0, by)).collect();
                    Bound {
                        r#trait,
                        args: f.kept.types.list(&args),
                        fixed: names
                            .iter()
                            .zip(parts.by_ref())
                            .map(|(&n, &t)| (n, f.kept.types.unbind(t, 0, by)))
                            .collect(),
                    }
                })
                .collect()
        };
        form.0
            .iter()
            .map(|(all, marks)| (bounds(self, all), marks.maybe_linear))
            .collect()
    }

    /// The scope with the unknown types `by` for what a trait value of the
    /// closed type `ty` hides.
    fn open(&mut self, ty: Id, by: &[Id], scope: Scope) -> Scope {
        let bounds = self.bounds_of(ty, by);
        let new = by
            .iter()
            .zip(bounds)
            .map(|(&t, (bounds, linear))| Unknown {
                ty: t,
                bounds: self.brought(t, bounds, scope),
                linear,
                copy: false,
            })
            .collect();
        self.enter(new, scope)
    }

    /// What of the scope says something of the types.
    fn narrow(&mut self, types: List, scope: Scope) -> Scope {
        if scope == EMPTY || !self.kept.types.list_has(types, has::UNKNOWN) {
            return EMPTY;
        }
        if let Some(&s) = self.kept.narrowed.get(&(types, scope)) {
            return s;
        }
        let entries = self.kept.scopes[scope as usize].clone();
        let mut kept: Vec<Option<Unknown>> = vec![None; entries.len()];
        let mut todo = vec![];
        self.kept.types.mentions(types, &mut todo);
        while let Some(t) = todo.pop() {
            let Some(at) = entries.iter().position(|u| u.ty == t) else {
                continue;
            };
            if kept[at].is_some() {
                continue;
            }
            let entry = &entries[at];
            let bounds: Arc<[Bound]> = entry
                .bounds
                .iter()
                .map(|b| {
                    let b = self.close_bound(b, &[], scope);
                    Bound {
                        r#trait: b.r#trait,
                        args: self.settle_list(b.args),
                        fixed: b.fixed.iter().map(|&(n, t)| (n, self.settle(t))).collect(),
                    }
                })
                .collect();
            for b in bounds.iter() {
                self.kept.types.mentions(b.args, &mut todo);
                let fixed: Vec<Id> = b.fixed.iter().map(|f| f.1).collect();
                let fixed = self.kept.types.list(&fixed);
                self.kept.types.mentions(fixed, &mut todo);
            }
            kept[at] = Some(Unknown {
                bounds,
                ..entry.clone()
            });
        }
        let s = self.intern_scope(kept.into_iter().flatten().collect());
        self.kept.narrowed.insert((types, scope), s);
        s
    }

    // -----------------------------------------------------------------------
    // What an instance needs

    fn ask(&mut self, f: FnId, types: List, scope: Scope) {
        let types = self.settle_list(types);
        let scope = self.narrow(types, scope);
        self.asked.push((f, types, scope, self.need));
    }

    /// A call of the member `name` at the closed `args`, receiver first. Of an
    /// unknown receiver a bound only says that there is an implementation, so
    /// the call needs nothing here; but through a trait value it passes the
    /// member's own types, of which the member table behind it knows nothing.
    fn member(&mut self, i: Sym, args: List, name: Sym, types: List, scope: Scope) {
        let all = |f: &mut Self, first: List| -> List {
            let first = f.kept.types.parts(first).iter();
            let all: Vec<Id> = first
                .chain(f.kept.types.parts(types).iter())
                .copied()
                .collect();
            f.kept.types.list(&all)
        };
        if let Some((imp, env)) = self.implementation(i, args, scope) {
            if Some(imp) == self.kept.drop_of_discard {
                // the primitive `drop`, which ends the value
                let recv = self.kept.types.parts(args)[0];
                return self.ends(recv, scope, 0);
            }
            let imp = self.implementation_at(imp);
            let (g, types) = match imp.members.iter().find(|m| m.0 == name) {
                Some(&(_, g)) => (g, all(self, env)),
                None => {
                    let Some(d) = self.declared_trait(i) else {
                        return;
                    };
                    let g = d.defaults.iter().find(|m| m.0 == name);
                    (g.and_then(|m| m.1), all(self, args))
                }
            };
            if let Some(g) = g {
                self.ask(g, types, scope);
            }
            return;
        }
        let recv = self.kept.types.parts(args).first().copied();
        if types == NONE || !recv.is_some_and(|t| self.kept.types.hidden(t)) {
            return;
        }
        let Some(d) = self.declared_trait(i) else {
            return;
        };
        let Some(m) = d.members.iter().find(|m| m.name == name) else {
            return;
        };
        let env = all(self, args);
        let env = self.kept.types.parts(env).clone();
        for (p, &t) in m.params.iter().zip(&env[1 + d.params..]) {
            let bounds = p.bounds.iter().map(|b| self.close_bound(b, &env, scope));
            let bounds = bounds.collect();
            self.pass(t, bounds, scope);
        }
    }

    /// What passing the closed type `t` through a member table takes: its
    /// type record, and the member table of each of its bounds.
    fn pass(&mut self, t: Id, bounds: Vec<Bound>, scope: Scope) {
        if self.nests_too_deep(t) {
            self.passed.get_or_insert(self.need);
        }
        self.ends(t, scope, 0);
        for b in self.brought(t, bounds, scope).iter() {
            self.table(t, b, scope);
        }
    }

    /// What the member table of a bound at a type leads to: each member that
    /// runs, one body for all of the member's own types, and the end of each
    /// associated type.
    fn table(&mut self, t: Id, b: &Bound, scope: Scope) {
        let args: Vec<Id> = std::iter::once(t)
            .chain(self.kept.types.parts(b.args).iter().copied())
            .collect();
        let list = self.kept.types.list(&args);
        if self.implementation(b.r#trait, list, scope).is_none() {
            return;
        }
        let key = (b.r#trait, list, self.scope_for(list, scope));
        if !self.kept.tables.insert(key) {
            return;
        }
        if self.too_deep(list) {
            self.passed.get_or_insert(self.need);
        }
        let Some(d) = self.declared_trait(b.r#trait) else {
            return;
        };
        for m in d.members.iter().filter(|m| m.runs) {
            self.member_at_unknown(b.r#trait, &args, m, scope);
        }
        for &a in &d.assocs {
            let t = self.project(b.r#trait, a, list, scope);
            self.ends(t, scope, 0);
        }
    }

    /// The member `m` of a trait at the closed `args`, receiver first, at an
    /// unknown type for each type parameter of its own.
    fn member_at_unknown(&mut self, i: Sym, args: &[Id], m: &declared::Member, scope: Scope) {
        let types: Vec<Id> = m
            .params
            .iter()
            .map(|p| {
                let types = &mut self.kept.types;
                let of = (types.name(i), types.name(m.name), types.name(p.name));
                let s = types.sym(&format!("{}::{}'{}", of.0, of.1, of.2));
                types.leaf(Head::Unknown(s, false))
            })
            .collect();
        let env: Vec<Id> = args.iter().chain(&types).copied().collect();
        let scope = self.unknown(&m.params, &types, &env, scope);
        let types = self.kept.types.list(&types);
        let args = self.kept.types.list(args);
        self.member(i, args, m.name, types, scope);
    }

    /// Ending a value of the closed type `t` runs the `drop` of every type
    /// that has one among all that the value can hold.
    fn ends(&mut self, t: Id, scope: Scope, opened: u32) {
        let n = self.kept.types.node(t);
        if !matches!(
            n.head,
            Head::Named(_) | Head::Tuple | Head::Array | Head::Any(_)
        ) {
            return;
        }
        let key = if n.has & has::UNKNOWN == 0 {
            EMPTY
        } else {
            scope
        };
        if !self.kept.ended.insert((t, key)) {
            return;
        }
        let parts = self.kept.types.parts(n.parts).clone();
        match n.head {
            Head::Named(name) => {
                let Some(d) = self.declared_type(name) else {
                    return;
                };
                if let Some(f) = d.drop
                    && !d.derived_drop
                    && self.drops_freely(&d, n.parts, scope, FUEL)
                {
                    self.ask(f, n.parts, scope);
                }
                for &field in &d.fields {
                    let field = self.close(field, &parts, scope);
                    self.ends(field, scope, opened);
                }
            }
            Head::Any(form) => {
                let count = self.kept.forms[&form].0.len();
                let hidden: Vec<Id> = (0..count)
                    .map(|i| {
                        let s = self.kept.types.sym(&c::any_binder(opened as usize, i));
                        self.kept.types.leaf(Head::Unknown(s, true))
                    })
                    .collect();
                let scope = self.open(t, &hidden, scope);
                let body = *parts.last().expect("a trait value type has a body");
                let body = self.kept.types.unbind(body, 0, &hidden);
                let body = self.close(body, &[], scope);
                self.ends(body, scope, opened + 1);
            }
            _ => parts.iter().for_each(|&t| self.ends(t, scope, opened)),
        }
    }

    // -----------------------------------------------------------------------
    // Where a program starts

    fn unknown_named(&mut self, owner: &str, params: &Params) -> Vec<Id> {
        params
            .iter()
            .map(|p| {
                let types = &mut self.kept.types;
                let s = types.sym(&format!("{owner}'{}", types.name(p.name)));
                types.leaf(Head::Unknown(s, false))
            })
            .collect()
    }

    /// A function that is followed, at an unknown type for each type
    /// parameter.
    fn at_unknown(&mut self, name: &str) {
        let Some(Callable::Function(f)) = self.callable(name) else {
            return;
        };
        let params = self.params_of(f);
        let types = self.unknown_named(name, &params);
        let scope = self.unknown(&params, &types, &types, EMPTY);
        let types = self.kept.types.list(&types);
        self.ask(f, types, scope);
    }

    /// The default methods that the implementation in row `i` inherits, if it
    /// meets the bounds that they have beyond the trait's.
    fn inherited(&mut self, i: usize) {
        let p = self.p;
        let imp = &p.impls[i];
        let name = self.kept.types.sym(&imp.r#trait);
        let Some(d) = self.trait_named(name) else {
            return;
        };
        for (m, g) in &d.defaults {
            if imp.members.iter().any(|(n, _)| n == m) {
                continue;
            }
            let Some(Callable::Function(f)) = self.callable(g) else {
                continue;
            };
            if let Some((types, scope)) = self.inherits(i, imp, f) {
                let types = self.kept.types.list(&types);
                self.ask(f, types, scope);
            }
        }
    }

    /// The types of the default method `f` at an implementation: the
    /// implementation's type parameters are unknown, and so are the method's
    /// own, except for one that stands for an associated type of an earlier
    /// one, which is that type (`gen.trait.where`).
    fn inherits(&mut self, i: usize, imp: &c::Impl, f: FnId) -> Option<(Vec<Id>, Scope)> {
        let read = self.implementation_at(self.kept.rows[i]);
        let own = self.unknown_named(&imp.name, &read.params);
        let mut scope = self.unknown(&read.params, &own, &own, EMPTY);
        let lead = self.close_list(read.head, &own, scope);
        let lead = self.kept.types.parts(lead).clone();
        let params = self.params_of(f);
        let owner = format!("{}::{}", imp.name, self.name(f));
        let mut types: Vec<Id> = vec![];
        for (j, p) in params.iter().enumerate() {
            let param = self.kept.types.leaf(Head::Param(j as u32));
            let known = match lead.get(j) {
                Some(&t) => Some(t),
                None => self.fixed_by_earlier(&params[..j], param, &types, scope),
            };
            let Some(t) = known else {
                let s = format!("{owner}'{}", self.kept.types.name(p.name));
                let s = self.kept.types.sym(&s);
                let t = self.kept.types.leaf(Head::Unknown(s, false));
                types.push(t);
                let one: Params = Arc::new([p.clone()]);
                scope = self.unknown(&one, &[t], &types, scope);
                continue;
            };
            types.push(t);
            for b in p.bounds.iter() {
                // a bound that fixes an associated type to a parameter not
                // reached yet says what that one is
                let later = |t: Id| matches!(self.kept.types.node(t).head, Head::Param(k) if k as usize >= j);
                let fixed = b.fixed.iter().filter(|f| !later(f.1)).copied().collect();
                let b = Bound { fixed, ..b.clone() };
                let b = self.close_bound(&b, &types, scope);
                if !self.meets(t, &b, scope) {
                    return None;
                }
            }
            if !(p.linear || self.discard(t, scope, FUEL)) || p.copy && !self.copy(t, scope, FUEL) {
                return None;
            }
        }
        (params.len() >= lead.len()).then_some((types, scope))
    }

    fn fixed_by_earlier(
        &mut self,
        earlier: &[declared::Param],
        param: Id,
        types: &[Id],
        scope: Scope,
    ) -> Option<Id> {
        for (q, &t) in earlier.iter().zip(types) {
            for b in q.bounds.iter() {
                if let Some(&(name, _)) = b.fixed.iter().find(|f| f.1 == param) {
                    let args = self.close_list(b.args, types, scope);
                    let args: Vec<Id> = std::iter::once(t)
                        .chain(self.kept.types.parts(args).iter().copied())
                        .collect();
                    let args = self.kept.types.list(&args);
                    return Some(self.project(b.r#trait, name, args, scope));
                }
            }
        }
        None
    }

    /// Whether the closed type `t` meets the closed bound `b`, by the bounds
    /// in scope or by an implementation whose own requirements are met the
    /// same way.
    fn meets(&mut self, t: Id, b: &Bound, scope: Scope) -> bool {
        let args = self.kept.types.parts(b.args).clone();
        let list: Vec<Id> = std::iter::once(t).chain(args.iter().copied()).collect();
        let list = self.kept.types.list(&list);
        let n = self.kept.types.node(t);
        let found = match n.head {
            Head::Unknown(..) => {
                let entries = self.kept.scopes[scope as usize].clone();
                let bounds = entries.iter().find(|u| u.ty == t).map(|u| u.bounds.clone());
                bounds.is_some_and(|bs| {
                    bs.iter()
                        .any(|c| c.r#trait == b.r#trait && self.same(c.args, &args, scope))
                })
            }
            Head::Assoc(i, name) => {
                // by a bound that the trait declares on it
                let own = self.kept.types.parts(n.parts).clone();
                let unknown = matches!(self.kept.types.node(own[0]).head, Head::Unknown(..));
                let bounds: Vec<Bound> = match self.declared_trait(i) {
                    Some(d) if unknown => d
                        .assoc_bounds
                        .iter()
                        .filter(|(n, _)| *n == name)
                        .map(|(_, c)| self.close_bound(c, &own, scope))
                        .collect(),
                    _ => vec![],
                };
                self.brought(t, bounds, scope)
                    .iter()
                    .any(|c| c.r#trait == b.r#trait && self.same(c.args, &args, scope))
            }
            _ => match self.implementation(b.r#trait, list, scope) {
                None => false,
                Some((imp, env)) => {
                    let imp = self.implementation_at(imp);
                    let env = self.kept.types.parts(env).clone();
                    imp.params.iter().zip(env.iter()).all(|(p, &t)| {
                        p.bounds.iter().all(|r| {
                            let r = self.close_bound(r, &env, scope);
                            self.meets(t, &r, scope)
                        })
                    })
                }
            },
        };
        found
            && b.fixed
                .iter()
                .all(|&(n, u)| self.project(b.r#trait, n, list, scope) == u)
    }

    /// `types.class.discard`, as the model's `isDiscardF`.
    fn discard(&mut self, t: Id, scope: Scope, fuel: u32) -> bool {
        self.class(t, scope, fuel, Class::Discard)
    }

    /// The type's own `drop` borrows no permission and gives none at `args`
    /// (`values.drop.discard`), as the model's `isDiscardByDrop`; a bound that
    /// only the `drop` has was checked with the type.
    fn drops_freely(&mut self, d: &Declared, args: List, scope: Scope, fuel: u32) -> bool {
        let args = self.kept.types.parts(args).clone();
        d.drop_asks.iter().all(|&t| {
            let t = self.close(t, &args, scope);
            self.partless(t, scope, fuel)
        })
    }

    /// A normalized type of permissions with none in it, as the model's
    /// `isPartless`: a type that is `Discard` asks for none, known or not.
    fn partless(&mut self, t: Id, scope: Scope, fuel: u32) -> bool {
        let n = self.kept.types.node(t);
        let parts = self.kept.types.parts(n.parts).clone();
        match n.head {
            Head::Tuple => parts.iter().all(|&t| self.partless(t, scope, fuel)),
            Head::Named(s) => {
                self.declared_type(s).is_some_and(|d| d.merged)
                    && parts.iter().all(|&t| self.partless(t, scope, fuel))
            }
            Head::Assoc(i, _) => {
                Some(i) == self.kept.drop_trait && self.discard(parts[0], scope, fuel)
            }
            _ => false,
        }
    }

    /// `types.class.copy`, as the model's `isCopyF`.
    fn copy(&mut self, t: Id, scope: Scope, fuel: u32) -> bool {
        self.class(t, scope, fuel, Class::Copy)
    }

    fn class(&mut self, t: Id, scope: Scope, budget: u32, class: Class) -> bool {
        let Some(fuel) = budget.checked_sub(1) else {
            return false;
        };
        let n = self.kept.types.node(t);
        let parts = self.kept.types.parts(n.parts).clone();
        match n.head {
            Head::Logical => true,
            Head::Leaf(s) => match self.kept.types.name(s) {
                STR => class == Class::Discard,
                NEVER => class != Class::Copy,
                _ => true,
            },
            Head::Ptr | Head::Static | Head::Fn(_) => true,
            Head::Slice => class == Class::Discard,
            Head::Array => self.class(parts[0], scope, budget, class),
            Head::Const(_) | Head::Constant(_) => true,
            Head::Tuple => parts.iter().all(|&t| self.class(t, scope, budget, class)),
            Head::Any(form) => {
                let count = self.kept.forms[&form].0.len();
                let hidden: Vec<Id> = (0..count)
                    .map(|i| {
                        let s = self.kept.types.sym(&format!("{t}'{i}"));
                        self.kept.types.leaf(Head::Unknown(s, true))
                    })
                    .collect();
                let scope = self.open(t, &hidden, scope);
                let body = *parts.last().expect("a trait value type has a body");
                let body = self.kept.types.unbind(body, 0, &hidden);
                self.class(body, scope, fuel, class)
            }
            Head::Unknown(..) => {
                let entries = self.kept.scopes[scope as usize].clone();
                let entry = entries.iter().find(|u| u.ty == t);
                entry.is_some_and(|u| match class {
                    Class::Discard => !u.linear,
                    Class::Copy | Class::Plain => u.copy,
                })
            }
            Head::Assoc(i, name) => {
                let d = self.declared_trait(i);
                d.is_some_and(|d| match class {
                    Class::Discard => d.assocs.contains(&name) && !d.linear_assocs.contains(&name),
                    Class::Copy | Class::Plain => d.copy_assocs.contains(&name),
                })
            }
            Head::Named(s) => {
                let Some(d) = self.declared_type(s) else {
                    return false;
                };
                let (holds, fields) = match class {
                    Class::Discard if d.linear => return false,
                    Class::Discard if d.union => (d.plain, Class::Plain),
                    Class::Discard if d.drop.is_some() => {
                        return self.drops_freely(&d, n.parts, scope, fuel);
                    }
                    Class::Discard => (true, Class::Discard),
                    Class::Copy => (d.copy, Class::Copy),
                    Class::Plain => (d.plain, Class::Plain),
                };
                holds
                    && d.fields.iter().all(|&f| {
                        let f = self.close(f, &parts, scope);
                        self.class(f, scope, fuel, fields)
                    })
            }
            Head::Param(_) | Head::Binder(..) | Head::Undefined(_) => false,
        }
    }

    /// The head by which the implementations for a receiver are found.
    fn receiver(&mut self, t: &'p c::Ty, imp: &'p c::Impl) -> Head {
        let head = match t {
            c::Ty::Named { name, .. } => Head::Named(self.kept.types.sym(name)),
            t => {
                let t = self.over(t, &imp.type_params);
                self.kept.types.node(t).head
            }
        };
        outer(head).unwrap_or(head)
    }
}

/// How deep the classes of a type are read: it only bounds a malformed
/// program, as in the model.
const FUEL: u32 = 64;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Class {
    Discard,
    Copy,
    Plain,
}

fn kind(sig: &c::FnSig) -> Option<Kind> {
    if Callable::runs(sig) {
        Some(Kind::Runs)
    } else if Callable::ends(sig) {
        Some(Kind::Drop)
    } else if Callable::lends(sig) {
        Some(Kind::Lends)
    } else {
        None
    }
}

/// A receiver's head; none if it has no implementation of its own.
fn outer(head: Head) -> Option<Head> {
    match head {
        Head::Unknown(..)
        | Head::Undefined(_)
        | Head::Assoc(..)
        | Head::Param(_)
        | Head::Binder(..) => None,
        head => Some(head),
    }
}
