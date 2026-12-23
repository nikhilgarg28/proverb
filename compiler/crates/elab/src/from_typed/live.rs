//! Retain raw per-declaration products. Linking trait members, admitting
//! definitions, solving signature holes and checking bodies all happen
//! after this point, including on a hit.
use super::{Bindings, Elaborated, Env, R, c, elaborate_with_reads, t};
use proverb_core::intern::FxMap;
use proverb_store::terms::{Layer, Store};
use proverb_types::{identity::Identities, replay::BodyInputs, typed_out::SignatureEnd};
use std::sync::{Arc, Mutex, OnceLock};

#[derive(Default)]
pub struct ElaborationCache {
    previous: Option<Snapshot>,
    sparse: bool,
    counts: (usize, usize),
    streamed: usize,
    early: usize,
    environment_reused: bool,
    functions: Places,
    bodies: Places,
    statics: Places,
    origins: Places,
}

/// Where a session keeps each function. Later stages name a function by its
/// position, so one that stays keeps its place when others are added or
/// removed, whatever their order in the source. A new function takes the
/// first free place. The first revision is in source order, as every program
/// is without a session.
#[derive(Default)]
struct Places(FxMap<String, usize>);

impl Places {
    /// The place of each name, in the order given.
    fn assign(&mut self, names: &[&str]) -> Vec<usize> {
        let mut taken = vec![false; names.len()];
        let kept: Vec<_> = names
            .iter()
            .map(|&name| {
                let place = *self.0.get(name)?;
                let free = taken.get_mut(place)?;
                (!std::mem::replace(free, true)).then_some(place)
            })
            .collect();
        let mut free = (0..names.len()).filter(|&place| !taken[place]);
        let places: Vec<_> = kept
            .into_iter()
            .zip(names)
            .map(|(place, &name)| {
                place.unwrap_or_else(|| {
                    let place = free.next().expect("as many places as names");
                    self.0.insert(name.to_owned(), place);
                    place
                })
            })
            .collect();
        if self.0.len() > names.len() {
            let live: std::collections::HashSet<_> = names.iter().copied().collect();
            self.0.retain(|name, _| live.contains(name.as_str()));
        }
        places
    }

    /// Let `name` take the place of `old`.
    fn rename(&mut self, old: &str, name: &str) {
        if let Some(place) = self.0.remove(old) {
            self.0.insert(name.to_owned(), place);
        }
    }
}

impl ElaborationCache {
    /// Order a program's own functions and statics as this session keeps
    /// them, and what is known of each function in the same way.
    pub fn place(
        &mut self,
        library: &c::Program,
        program: &mut c::Program,
        origins: &mut [super::FnOrigins],
    ) {
        use proverb_core::layered::place;
        let own = program.fns.clients_mut();
        let names: Vec<_> = own.iter().map(|(name, _)| name.as_str()).collect();
        let places = self.functions.assign(&names);
        place(own, places);
        let names = program.bodies.names().skip(library.bodies.len());
        let places = self.bodies.assign(&names.collect::<Vec<_>>());
        program.bodies.place_clients(places);
        let own = &mut program.statics.suffix_mut()[..];
        let names: Vec<_> = own.iter().map(|s| s.name.as_str()).collect();
        let places = self.statics.assign(&names);
        place(own, places);
        let names: Vec<_> = origins.iter().map(|o| o.name.as_str()).collect();
        let places = self.origins.assign(&names);
        place(origins, places);
    }

    /// Client declarations reused and elaborated on the last successful pass.
    pub fn counts(&self) -> (usize, usize) {
        self.counts
    }

    /// Reused products prepared by type workers and accepted by the reducer.
    pub fn streamed(&self) -> usize {
        self.streamed
    }

    /// Fresh bodies elaborated during typed export and accepted after validation.
    pub fn early(&self) -> usize {
        self.early
    }

    /// The ordered client headers matched the saved environment.
    pub fn environment_reused(&self) -> bool {
        self.environment_reused
    }

    /// Compare exported declarations with the last revision on their producing
    /// workers. No provisional result escapes the checked input that supplied it.
    pub fn export(
        &self,
        requests: proverb_types::ExportRequests<'_>,
        prefix: &proverb_types::TypesPrefix,
        resolved: &proverb_resolve::Resolved,
        threads: usize,
        target: proverb_target::Target,
        cache: Option<(&dyn proverb_types::replay::SourceCache, bool)>,
    ) -> (Exported, proverb_types::SourceReuse) {
        let old = self
            .previous
            .as_ref()
            .filter(|old| old.env.pointer_width == target.pointer_width.bits());
        let slots = OnceLock::new();
        let (checked, reuse) = proverb_types::ExportRequests {
            ready: &|slot, tree| {
                let (capacity, index) = (slot.capacity, slot.index);
                let output = prepare_export(old, requests, slot, tree);
                let outputs = slots
                    .get_or_init(|| (0..capacity).map(|_| OnceLock::new()).collect::<Vec<_>>());
                assert!(
                    outputs[index].set(output).is_ok(),
                    "export job published twice"
                );
            },
            ..requests
        }
        .check(prefix, resolved, threads, target, cache);
        let staged = slots.into_inner().map(|slots| {
            let mut unchanged = true;
            let (slots, signatures) = slots
                .into_iter()
                .filter_map(OnceLock::into_inner)
                .enumerate()
                .map(|(i, ((job, prior), signature))| {
                    unchanged &= prior == Some(i);
                    (job, signature)
                })
                .unzip();
            Staged {
                snapshot: old.map(|old| old.tag.clone()),
                slots,
                signatures,
                unchanged,
            }
        });
        (Exported { checked, staged }, reuse)
    }
}

/// Let the scheduler see resolved calls before the producing worker
/// starts local elaboration or allocates publication slots. This callback
/// cannot admit a body or read another worker's provisional result.
fn prepare_export(
    old: Option<&Snapshot>,
    requests: proverb_types::ExportRequests<'_>,
    slot: proverb_types::ExportSlot<'_>,
    tree: &t::TypedDecl,
) -> ((Prepared, Option<usize>), Header) {
    let key = slot.key;
    let header = Header {
        end: slot.signature,
        inputs: slot.inputs.clone(),
    };
    (requests.ready)(slot, tree);
    (Prepared::new(old, key, tree, &header), header)
}

/// Immutable until consumed by the elaborator. In particular, the trees
/// compared on workers cannot be substituted between export and delivery.
pub struct Exported {
    checked: proverb_types::Checked,
    staged: Option<Staged>,
}

impl From<proverb_types::Checked> for Exported {
    fn from(checked: proverb_types::Checked) -> Self {
        Self {
            checked,
            staged: None,
        }
    }
}

impl std::ops::Deref for Exported {
    type Target = proverb_types::Checked;
    fn deref(&self) -> &Self::Target {
        &self.checked
    }
}

impl Exported {
    pub(crate) fn consume(
        self,
        cache: Option<&mut ElaborationCache>,
    ) -> (proverb_types::Checked, Option<Replay<'_>>) {
        (
            self.checked,
            cache.map(|cache| Replay {
                cache,
                staged: self.staged,
                client: None,
            }),
        )
    }
}

pub(crate) struct Replay<'a> {
    cache: &'a mut ElaborationCache,
    staged: Option<Staged>,
    client: Option<(Box<Env>, Arc<Env>)>,
}

impl<'a> From<&'a mut ElaborationCache> for Replay<'a> {
    fn from(cache: &'a mut ElaborationCache) -> Self {
        Self {
            cache,
            staged: None,
            client: None,
        }
    }
}

impl Replay<'_> {
    /// Only a complete, ordered export compared against this very snapshot
    /// can certify the environment. Other callers may supply arbitrary Env
    /// values to deliver, so their snapshots have no client prefix.
    pub(crate) fn environment(
        &mut self,
        st: &mut Store,
        base: &Env,
        decls: &[impl std::borrow::Borrow<t::TypedDecl> + Sync],
    ) -> Arc<Env> {
        let (prefix, env) = if let Some(old) = &mut self.cache.previous
            && let Some(stage) = &self.staged
            && stage.unchanged
            && stage.slots.len() == decls.len()
            && old.items.len() == decls.len()
            && stage.matches(old)
            && old.base.as_deref() == Some(base)
            && old.same_store(st)
        {
            (old.base.take().unwrap(), old.env.clone())
        } else {
            (
                Box::new(base.clone()),
                Arc::new(base.clone().source(decls).with_inputs(st, decls)),
            )
        };
        self.client = Some((prefix, env.clone()));
        env
    }
}

// Products travel in this export's order, including brand new functions.
// A hit is provisional until its snapshot, key and environment agree.
// Fresh bindings have no dependency on the previous revision.
enum Prepared {
    Hit(Box<([u8; 32], Elaborated)>),
    Lowered(Box<([u8; 32], Lowering)>),
    Fresh(Box<Mutex<Option<Bindings>>>),
    Miss,
}

type Lowering = (Store, Elaborated, Dependencies);

enum Ready {
    Retained(Box<Entry>, Option<Box<([u8; 32], Elaborated)>>),
    Lowered(Box<([u8; 32], Lowering)>),
}

// Both worker paths produce the same local product. Only the reducer may
// import its terms into the revision's store.
fn lower(
    base: &Arc<Store>,
    env: &Env,
    tree: &t::TypedDecl,
    bindings: Option<Bindings>,
    tracking: bool,
) -> R<Lowering> {
    let mut own = Store::over_sealed(base.clone());
    let reads = Reads::default();
    let item = elaborate_with_reads(&mut own, env, tree, tracking.then_some(&reads), bindings)
        .map_err(|e| e.in_file(tree.file))?;
    Ok((own, item, reads.into_inner()))
}

impl Prepared {
    fn new(
        old: Option<&Snapshot>,
        key: [u8; 32],
        tree: &t::TypedDecl,
        header: &Header,
    ) -> (Self, Option<usize>) {
        let entry = old.and_then(|o| o.items.get(&key));
        if let Some(entry) = entry
            && entry.matches(tree)
        {
            return (
                Self::Hit(Box::new((key, entry.output.clone()))),
                Some(entry.position),
            );
        }
        if let t::DeclKind::Fn(f) = &tree.kind {
            let previous = entry.and_then(|e| old?.signatures.get(e.position));
            let prior = entry
                .filter(|e| {
                    previous.and_then(|h| h.end) == header.end
                        && same_runtime_header(&e.input, tree, header.end)
                })
                .map(|e| e.position);
            let bindings = Bindings::new(tree, f);
            // Only speculate across calls already present in the old
            // namespace with the same recorded type inputs. The reducer
            // still requires the complete current elaboration environment.
            let compatible = || {
                let a = previous?.inputs.as_ref()?;
                let b = header.inputs.as_ref()?;
                let input = &entry?.input;
                Some(a.matches(b) && input.paths == tree.paths && input.tys == tree.tys)
            };
            if prior.is_some()
                && f.body.is_some()
                && (tree.paths.len() == 1 || compatible() == Some(true))
                && let Some(old) = old
                && let Some(base) = &old.terms
            {
                return match lower(base, &old.env, tree, Some(bindings), true) {
                    Ok(product) => (Self::Lowered(Box::new((key, product))), prior),
                    Err(_) => (Self::Miss, prior),
                };
            }
            (Self::Fresh(Box::new(Mutex::new(Some(bindings)))), prior)
        } else {
            (Self::Miss, None)
        }
    }
}

// Env::source and Env::with consume contracts and the explicit unfolding
// requests even for runtime functions. Compare the tables through the
// end of signature emission. Language items and openings can name paths
// added later by the body, so compare those paths too. Unwritten locals
// are used only for diagnostics produced by the fresh body job.
fn same_runtime_header(
    a: &t::TypedDecl,
    b: &t::TypedDecl,
    signature: Option<SignatureEnd>,
) -> bool {
    fn prefix<T: PartialEq>(a: &[T], b: &[T], n: Option<usize>) -> bool {
        match n {
            Some(n) => a.get(..n).is_some_and(|head| Some(head) == b.get(..n)),
            None => a == b,
        }
    }
    macro_rules! compare {
        ($($field:ident),+ ; $($param:ident),+ $(,)?) => {{
            let t::TypedDecl { kind, paths, tys, terms, $($field),+ } = a;
            let (t::DeclKind::Fn(f), t::DeclKind::Fn(g)) = (kind, &b.kind) else {
                return false;
            };
            let t::FnDecl { body, locals, unwritten: _, $($param),+ } = f;
            !f.attrs.erased
                && body.is_some() == g.body.is_some()
                $(&& $field == &b.$field)+
                $(&& $param == &g.$param)+
                && prefix(paths,&b.paths,signature.map(|s|s.paths))
                && prefix(tys,&b.tys,signature.map(|s|s.tys))
                && prefix(terms,&b.terms,signature.map(|s|s.terms))
                && prefix(locals,&g.locals,signature.map(|s|s.locals))
                && a.opened_bodies.iter().chain(a.langs.iter().map(|(p,_)|p))
                    .all(|&p| a.path_of(p) == b.path_of(p))
        }};
    }
    compare!(
        path, file, module, node, lang, langs, opened_bodies;
        type_params, wheres, generic, params, needs, ret, ret_mode, ret_places,
        result, result_parts, logical_results, gives, decreases, attrs,
    )
}

struct Header {
    end: Option<SignatureEnd>,
    inputs: Option<BodyInputs>,
}

struct Staged {
    snapshot: Option<Arc<()>>,
    slots: Vec<Prepared>,
    signatures: Vec<Header>,
    unchanged: bool,
}

impl Staged {
    fn matches(&self, old: &Snapshot) -> bool {
        self.snapshot
            .as_ref()
            .is_some_and(|tag| Arc::ptr_eq(tag, &old.tag))
    }
}

struct Snapshot {
    assembly: Option<Assembly>,
    signatures: Vec<Header>,
    tag: Arc<()>,
    lineage: Vec<Layer>,
    // The immutable layer containing every term referenced by this env.
    // It is already an ancestor of the live store.
    terms: Option<Arc<Store>>,
    env: Arc<Env>,
    base: Option<Box<Env>>,
    // Keep the tree and raw product stationary as the entry moves
    // from snapshot to ordered publication and into the next snapshot.
    items: FxMap<[u8; 32], Box<Entry>>,
}

/// Read projections independently. In particular an ordinary runtime call
/// binds results by count and need not inspect the callee's proof patterns.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Read {
    Definition(String),
    Gives(String),
    Proofs(String),
}

type Dependencies = std::collections::BTreeSet<Read>;
pub(super) type Reads = std::cell::RefCell<Dependencies>;

struct Entry {
    position: usize,
    input: Arc<t::TypedDecl>,
    output: Elaborated,
    dependencies: Dependencies,
}

// The parallel frontend already owns a shared tree. Other clients
// supply flat slices and need a copy only on insertion into a cache.
pub(crate) trait Tree: std::borrow::Borrow<t::TypedDecl> + Sync {
    fn shared(&self) -> Option<&Arc<t::TypedDecl>>;
}

impl Tree for t::TypedDecl {
    fn shared(&self) -> Option<&Arc<t::TypedDecl>> {
        None
    }
}

impl Tree for Arc<t::TypedDecl> {
    fn shared(&self) -> Option<&Arc<t::TypedDecl>> {
        Some(self)
    }
}

impl Entry {
    fn matches(&self, tree: &t::TypedDecl) -> bool {
        std::ptr::eq(self.input.as_ref(), tree) || *self.input == *tree
    }
}

/// Unfilled assembly only. Admission is allowed to modify its own copy.
/// The typed parent and the store lineage are independent requirements.
struct Assembly {
    version: proverb_types::ExportVersion,
    library: c::Program,
    program: c::Program,
    origins: proverb_core::layered::LayeredVec<super::FnOrigins>,
    /// where each export that is a function with a body stands
    slots: Vec<Option<Slot>>,
    /// how many functions call each primitive operation
    prims: FxMap<String, u32>,
}

/// A function's place among the program's bodies and among the origins.
#[derive(Clone, Copy)]
struct Slot {
    body: usize,
    origin: usize,
}

/// What a function adds to the program besides its body and its row among
/// the signatures.
struct Shared<'a> {
    prims: FxMap<&'a str, i64>,
    /// the text places that go, and those that come instead
    strings: (Vec<&'a str>, Vec<(&'a str, &'a str)>),
}

impl<'a> Shared<'a> {
    /// What changes when each function becomes the other.
    fn between(edits: impl Iterator<Item = (&'a super::ElabFn, &'a super::ElabFn)>) -> Self {
        let mut all = Shared {
            prims: FxMap::default(),
            strings: (Vec::new(), Vec::new()),
        };
        for (old, new) in edits {
            for name in old.prims.keys().filter(|p| !new.prims.contains_key(*p)) {
                *all.prims.entry(name).or_default() -= 1;
            }
            for name in new.prims.keys().filter(|p| !old.prims.contains_key(*p)) {
                *all.prims.entry(name).or_default() += 1;
            }
            // A text's name says its function and its value.
            let gone = old.strings.keys().filter(|s| !new.strings.contains_key(*s));
            all.strings.0.extend(gone.map(String::as_str));
            let come = (new.strings.iter()).filter(|(s, _)| !old.strings.contains_key(*s));
            (all.strings.1).extend(come.map(|(name, value)| (name.as_str(), value.as_str())));
        }
        all
    }
}

impl ElaborationCache {
    pub fn sparse(&self) -> bool {
        self.sparse
    }

    /// Keep an assembled program, so that the next revision can replace
    /// single functions in it.
    pub(crate) fn retain_assembly(
        &mut self,
        version: proverb_types::ExportVersion,
        library: &c::Program,
        program: &mut c::Program,
        origins: &mut proverb_core::layered::LayeredVec<super::FnOrigins>,
    ) {
        let Some(old) = &mut self.previous else {
            return;
        };
        // Without a header per export, no edit can tell what it leaves alone.
        if old.items.len() != old.signatures.len() {
            return;
        }
        let bodies: FxMap<_, _> = (program.bodies.names().enumerate())
            .skip(library.bodies.len())
            .map(|(i, name)| (name, i))
            .collect();
        let mut slots = vec![None; old.signatures.len()];
        for (origin, o) in origins.iter().enumerate() {
            if let Some(entry) = o.identity.and_then(|id| old.items.get(&id))
                && let Elaborated::Fn(f) = &entry.output
                && let Some(&body) = bodies.get(f.name.as_str())
            {
                slots[entry.position] = Some(Slot { body, origin });
            }
        }
        let mut prims = FxMap::default();
        for entry in old.items.values() {
            let Elaborated::Fn(f) = &entry.output else {
                continue;
            };
            for name in f.prims.keys() {
                match prims.get_mut(name) {
                    Some(calls) => *calls += 1,
                    None => {
                        prims.insert(name.clone(), 1);
                    }
                }
            }
        }
        program.share_clients();
        origins.share_clients();
        old.assembly = Some(Assembly {
            version,
            library: library.clone(),
            program: program.clone(),
            origins: origins.clone(),
            slots,
            prims,
        });
    }

    /// The program with other bodies for the functions that changed, when
    /// nothing else of it does. None leaves the revision to the ordinary
    /// reducer. An error is the reducer's first one, since every function
    /// before it elaborates as before.
    pub(crate) fn replace(
        &mut self,
        st: &mut Store,
        base: &Env,
        library: &c::Program,
        checked: &proverb_types::Checked,
    ) -> Option<
        R<(
            c::Program,
            proverb_core::layered::LayeredVec<super::FnOrigins>,
        )>,
    > {
        let old = self.previous.as_mut()?;
        let assembly = old.assembly.as_ref()?;
        let changes = checked.replacements(&assembly.version)?;
        if !old.same_store(st) || old.base.as_deref() != Some(base) || &assembly.library != library
        {
            return None;
        }
        let mut prepared = Vec::new();
        for change in changes {
            let i = change.index;
            let slot = assembly.slots[i]?;
            let key = assembly.origins.get(slot.origin)?.identity?;
            let entry = old.items.get(&key)?;
            let end = Some(change.end);
            if old.signatures[i].end != end || !same_runtime_header(&entry.input, &change.tree, end)
            {
                return None;
            }
            let (own, mut item, deps) =
                match lower(old.terms.as_ref()?, &old.env, &change.tree, None, true) {
                    Ok(product) => product,
                    Err(e) => return Some(Err(e)),
                };
            item.ids(&mut c::ids::Moved::new(&own, st));
            let (Elaborated::Fn(a), Elaborated::Fn(b)) = (&entry.output, &item) else {
                return None;
            };
            // The proofs that a signature leaves to the search are found
            // once, and the forwarding body of a restated contract reads
            // the signature alone.
            let forwards = |f: &super::ElabFn| {
                (f.adapter.as_ref()).map(|pair| (pair.sig.clone(), pair.body.clone()))
            };
            if a.name != b.name
                || a.sig != b.sig
                || a.sig_holes != b.sig_holes
                || forwards(a) != forwards(b)
                || a.body.is_none()
                || b.body.is_none()
            {
                return None;
            }
            prepared.push((slot, key, change, item, deps));
        }
        let shared = Shared::between(prepared.iter().map(|(_, key, _, item, _)| {
            match (&old.items[key].output, item) {
                (Elaborated::Fn(a), Elaborated::Fn(b)) => (&**a, &**b),
                _ => unreachable!("only functions were prepared"),
            }
        }));
        // Every primitive operation of the program stands in its table, and
        // no other: one that comes or goes changes the table.
        let calls = |name: &str| i64::from(assembly.prims.get(name).copied().unwrap_or(0));
        if (shared.prims.iter()).any(|(&name, by)| (calls(name) == 0) != (calls(name) + by == 0)) {
            return None;
        }
        // A new text takes the place of an old one, as it does when the
        // program is assembled again.
        let (gone, come) = &shared.strings;
        let mut texts = Vec::new();
        if !gone.is_empty() {
            let own = assembly.program.statics.iter().enumerate();
            let places = own.filter(|(_, s)| gone.contains(&s.name.as_str()));
            let rows = places.zip(come);
            texts.extend(
                rows.map(|((i, _), (name, value))| (i, name.to_string(), value.to_string())),
            );
        }
        if gone.len() != come.len() || gone.len() != texts.len() {
            return None;
        }
        let prims: Vec<_> = (shared.prims.iter())
            .filter(|(_, by)| **by != 0)
            .map(|(name, by)| (name.to_string(), *by))
            .collect();
        // All replacements have passed the guards. No partial update can
        // become a parent of the next request.
        let assembly = old.assembly.as_mut()?;
        for (name, by) in prims {
            let calls = assembly.prims.get_mut(&name).expect("a counted primitive");
            *calls = u32::try_from(i64::from(*calls) + by).expect("calls counted before");
        }
        for (i, name, value) in texts {
            let text = &mut assembly.program.statics[i];
            self.statics.rename(&text.name, &name);
            text.name = name;
            text.init = c::Const::Str { value };
        }
        let fresh = prepared.len();
        for (slot, key, change, item, dependencies) in prepared {
            let i = change.index;
            let Elaborated::Fn(f) = &item else {
                unreachable!()
            };
            assembly.program.bodies[slot.body].1 = f.body.clone().unwrap();
            let origins = &mut assembly.origins[slot.origin];
            origins.origins = f.origins.clone();
            origins.unwritten = f.unwritten.clone();
            origins.contract = (f.adapter.as_ref()).map(|pair| Box::new(pair.origins.clone()));
            old.signatures[i] = Header {
                end: Some(change.end),
                inputs: Some(change.inputs.clone()),
            };
            old.items.insert(
                key,
                Box::new(Entry {
                    position: i,
                    input: change.tree.clone(),
                    output: item,
                    dependencies,
                }),
            );
        }
        old.tag = Arc::new(());
        old.lineage = st.lineage();
        assembly.version = checked.export_version();
        self.streamed = 0;
        self.early = 0;
        self.environment_reused = true;
        self.sparse = true;
        self.counts = (old.items.len() - fresh, fresh);
        // Core fills its own copy. Point updates detach only the relevant pages.
        Some(Ok((assembly.program.clone(), assembly.origins.clone())))
    }
}

impl Snapshot {
    fn same_store(&self, st: &Store) -> bool {
        // Numeric term IDs may repeat in a sibling layer.
        st.lineage()
            .iter()
            .map(|l| l.serial)
            .take(self.lineage.len())
            .eq(self.lineage.iter().map(|l| l.serial))
    }

    fn validate(mut self, st: &Store, env: &Env) -> Option<Self> {
        if !self.same_store(st) {
            return None;
        }
        if std::ptr::eq(self.env.as_ref(), env) || *self.env == *env {
            return Some(self);
        }

        // Compare the complete environment after separating the
        // individually tracked inputs. New fields automatically participate
        // in this comparison. The old snapshot is consumed on failure.
        let old = Arc::make_mut(&mut self.env);
        let defs = std::mem::replace(&mut old.logic_fns, env.logic_fns.clone());
        let source = std::mem::replace(&mut old.source_logic, env.source_logic.clone());
        let gives = std::mem::replace(&mut old.gives, env.gives.clone());
        let proofs = std::mem::replace(&mut old.fn_proofs, env.fn_proofs.clone());
        if old != env {
            return None;
        }
        // Ordinary calls to built-in logical items can inline an elided
        // prelude constant. Keep that projection in the global guard.
        if !defs.same_where(&env.logic_fns, |d| d.elided) {
            return None;
        }
        self.items.retain(|_, entry| {
            entry.dependencies.iter().all(|read| match read {
                Read::Definition(name) => {
                    defs.get(name) == env.logic_fns.get(name)
                        && source.get(name) == env.source_logic.get(name)
                }
                Read::Gives(name) => gives.get(name) == env.gives.get(name),
                Read::Proofs(name) => proofs.get(name) == env.fn_proofs.get(name),
            })
        });
        Some(self)
    }
}

/// Schedule only missing inputs. The same ordered reducer sees fresh and
/// retained declarations in source order, including the first error.
pub(super) fn deliver(
    st: &mut Store,
    env: &Env,
    decls: &[impl Tree],
    schedule: proverb_work::Schedule<'_>,
    ids: Option<&Identities>,
    replay: Option<Replay<'_>>,
    mut publish: impl FnMut(usize, Elaborated) -> R<()>,
) -> R<()> {
    let resolve = |i: usize| {
        let d = decls[i].borrow();
        ids.and_then(|ids| ids.of(proverb_resolve::FileId(d.file), d.node.0))
            .unwrap_or_else(|| *blake3::hash(d.path_of(d.path).as_bytes()).as_bytes())
    };
    let (mut cache, staged, client) = match replay {
        Some(replay) => (Some(replay.cache), replay.staged, replay.client),
        None => (None, None, None),
    };
    let mut previous = cache
        .as_deref_mut()
        .and_then(|cache| cache.previous.take())
        .and_then(|old| old.validate(st, env));
    let mut streamed = 0;
    let mut early = 0;
    let environment_reused = previous
        .as_ref()
        .is_some_and(|old| std::ptr::eq(old.env.as_ref(), env));
    let mut terms = previous
        .as_ref()
        .filter(|_| environment_reused)
        .and_then(|old| old.terms.clone());
    let mut ready = Vec::with_capacity(if previous.is_some() { decls.len() } else { 0 });
    let mut missing = Vec::new();
    // Cache the forward keys while building the reverse mapping. Only
    // missing jobs receive dispatch positions. The reducer reuses these
    // keys for both retained and fresh entries.
    let mut keys = Vec::new();
    let mut positions = proverb_core::intern::JobPositions::default();
    let mut slots = staged.filter(|s| s.slots.len() == decls.len());
    if let Some(old) = &mut previous {
        let same_snapshot = slots.as_ref().is_some_and(|s| s.matches(old));
        for (i, d) in decls.iter().enumerate() {
            let d = d.borrow();
            // The key only locates a candidate. Equality includes all
            // types, paths, evidence, syntax node IDs and file identity.
            let identity = resolve(i);
            if schedule.requests.is_some() {
                keys.push(identity);
            }
            let hit = old.items.remove(&identity).and_then(|entry| {
                if same_snapshot && let Some(staged) = &mut slots {
                    let slot = &mut staged.slots[i];
                    match std::mem::replace(slot, Prepared::Miss) {
                        Prepared::Hit(item) if item.0 == identity => {
                            streamed += 1;
                            return Some(Ready::Retained(entry, Some(item)));
                        }
                        Prepared::Lowered(item)
                            if item.0 == identity
                                && environment_reused
                                && staged.unchanged
                                && entry.position == i =>
                        {
                            early += 1;
                            return Some(Ready::Lowered(item));
                        }
                        other => *slot = other,
                    }
                }
                entry.matches(d).then_some(Ready::Retained(entry, None))
            });
            if hit.is_none() {
                if schedule.requests.is_some() {
                    positions.insert(identity, missing.len());
                }
                missing.push(i);
            }
            ready.push(hit);
        }
    } else if schedule.requests.is_some() {
        positions.reserve(decls.len());
        keys.reserve(decls.len());
        for i in 0..decls.len() {
            let identity = resolve(i);
            keys.push(identity);
            positions.insert(identity, i);
        }
    }
    let key = |i: usize| keys.get(i).copied().unwrap_or_else(|| resolve(i));
    let count = if previous.is_some() {
        missing.len()
    } else {
        decls.len()
    };
    let index = |j: usize| if previous.is_some() { missing[j] } else { j };
    let mut next = FxMap::default();
    if cache.is_some() {
        next.reserve(decls.len());
    }
    let mut cursor = 0;
    let tracking = cache.is_some();
    let mut advance = |st: &mut Store, mut fresh: Option<Lowering>, end: usize| -> R<()> {
        while cursor < end {
            let (own, mut item, dependencies) = if let Some(job) = fresh.take() {
                job
            } else {
                match ready[cursor]
                    .take()
                    .expect("a ready slot between two misses")
                {
                    Ready::Lowered(product) => product.1,
                    Ready::Retained(mut entry, output) => {
                        publish(
                            cursor,
                            output.map_or_else(|| entry.output.clone(), |item| item.1),
                        )
                        .map_err(|e| e.in_file(decls[cursor].borrow().file))?;
                        // A structurally equal fresh export can become the
                        // typer’s retained tree for the next revision.
                        if let Some(current) = decls[cursor].shared()
                            && !Arc::ptr_eq(&entry.input, current)
                        {
                            entry.input = current.clone();
                        }
                        entry.position = cursor;
                        next.insert(key(cursor), entry);
                        cursor += 1;
                        continue;
                    }
                }
            };
            item.ids(&mut c::ids::Moved::new(&own, st));
            if tracking {
                next.insert(
                    key(cursor),
                    Box::new(Entry {
                        position: cursor,
                        input: decls[cursor]
                            .shared()
                            .cloned()
                            .unwrap_or_else(|| Arc::new(decls[cursor].borrow().clone())),
                        output: item.clone(),
                        dependencies,
                    }),
                );
            }
            publish(cursor, item).map_err(|e| e.in_file(decls[cursor].borrow().file))?;
            cursor += 1;
        }
        Ok(())
    };
    advance(st, None, if count == 0 { decls.len() } else { index(0) })?;
    if count != 0 {
        // Deferred jobs need the same immutable terms as early jobs.
        // Retained products already published into st are not inputs.
        let shared = terms.clone().unwrap_or_else(|| {
            let base = Arc::new(std::mem::take(st));
            *st = Store::over_sealed(base.clone());
            base
        });
        if client.is_some() {
            terms = Some(shared.clone());
        }
        let locate = |identity: &[u8; 32], offset| positions.get(identity, offset);
        schedule.ordered_indexed(
            count,
            |j| key(index(j)),
            Some(&locate),
            |j| {
                let bindings = match slots.as_ref().map(|s| &s.slots[index(j)]) {
                    Some(Prepared::Fresh(cell)) => cell.lock().unwrap().take(),
                    _ => None,
                };
                lower(&shared, env, decls[index(j)].borrow(), bindings, tracking)
            },
            |j, result| {
                let end = if j + 1 < count {
                    index(j + 1)
                } else {
                    decls.len()
                };
                advance(st, Some(result?), end)
            },
        )?;
    }
    if let Some(cache) = cache {
        cache.streamed = streamed;
        cache.early = early;
        cache.counts = (decls.len() - count - early, count + early);
        cache.environment_reused = environment_reused;
        let (base, env) = match client {
            Some((base, env)) => (Some(base), env),
            None => (
                None,
                previous.map_or_else(|| Arc::new(env.clone()), |old| old.env),
            ),
        };
        cache.sparse = false;
        cache.previous = Some(Snapshot {
            assembly: None,
            signatures: slots.map(|s| s.signatures).unwrap_or_default(),
            tag: Arc::new(()),
            lineage: st.lineage(),
            terms,
            env,
            base,
            items: next,
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::elaborate;
    use super::*;
    use crate::from_source::chapter13_program_parallel;
    use proverb_resolve::{PackageSource, StdPrefix, parse_all, resolve_beside};
    use proverb_types::{ExportRequests, TypesPrefix, check_for_export};

    #[test]
    fn functions_keep_their_place_in_a_session() {
        let mut places = Places::default();
        for (names, expected) in [
            // the first revision is in source order
            ("a b c d", vec![0, 1, 2, 3]),
            // a new function stands last, wherever it is in the source
            ("a new b c d", vec![0, 4, 1, 2, 3]),
            // the last one fills the gap that a removed one leaves
            ("a new c d", vec![0, 1, 2, 3]),
            ("d c new a", vec![3, 2, 1, 0]),
            // a new name can take the place of an old one
            ("a other c d", vec![0, 1, 2, 3]),
            ("c", vec![0]),
            ("", vec![]),
            // names that went are forgotten
            ("d c b a", vec![0, 1, 2, 3]),
            // a name given twice is an error for a later stage to report
            ("d c c a", vec![0, 1, 2, 3]),
        ] {
            let names: Vec<_> = names.split_whitespace().collect();
            assert_eq!(places.assign(&names), expected, "{names:?}");
        }
        // A static that holds a text is named after it, so another text
        // under the same place is another name there.
        places.rename("c", "text");
        assert_eq!(places.assign(&["a", "text", "b", "d"]), [3, 2, 1, 0]);
        places.rename("unknown", "e");
        assert_eq!(places.assign(&["d", "b", "text", "a"]), [0, 1, 2, 3]);
    }

    #[test]
    fn live_entries_follow_the_current_shared_export() {
        let target = proverb_target::Target::host();
        let std = StdPrefix::new(target, 1);
        let prefix = TypesPrefix::new(&std, 1);
        let sources = PackageSource::from_example("fn leaf() -> u32 { 7u32 }");
        let parsed = parse_all(&sources, 1);
        let resolved = resolve_beside(&std, sources, parsed, 1);
        let (checked, _) = check_for_export(&prefix, &resolved, 1, target, None);
        let mut trees = proverb_types::typed_out::into_shared(&resolved, checked);
        assert_eq!(trees.len(), 1);
        let first = trees.pop().unwrap().1.unwrap();
        let independent = Arc::new((*first).clone());
        let mut cache = ElaborationCache::default();
        let mut st = c::new_store();
        let env = Env::empty(target.pointer_width.bits());
        for (tree, hits) in [(&first, 0), (&first, 1), (&independent, 1)] {
            deliver(
                &mut st,
                &env,
                std::slice::from_ref(tree),
                1.into(),
                None,
                Some((&mut cache).into()),
                |_, _| Ok(()),
            )
            .unwrap();
            assert_eq!(cache.counts(), (hits, 1 - hits));
            let item = cache
                .previous
                .as_ref()
                .unwrap()
                .items
                .values()
                .next()
                .unwrap();
            assert!(Arc::ptr_eq(tree, &item.input));
        }
        assert_eq!(Arc::strong_count(&first), 1);
    }

    #[test]
    fn building_the_environment_does_not_elaborate_runtime_functions() {
        let target = proverb_target::Target::host();
        let std = StdPrefix::new(target, 1);
        let prefix = TypesPrefix::new(&std, 1);
        let source =
            "fn value(x: u32, h: @(x < 10)) -> (r: u32) gives(@(r === 12345)) { 12345u32 }";
        let sources = PackageSource::from_example(source);
        let parsed = parse_all(&sources, 1);
        let resolved = resolve_beside(&std, sources, parsed, 1);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let (checked, _) = check_for_export(&prefix, &resolved, 1, target, None);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let decls: Vec<_> = proverb_types::typed_out::into_trees(&resolved, checked)
            .into_iter()
            .map(|(_, d)| d.unwrap())
            .collect();
        let original = &decls[0];
        assert!(same_runtime_header(original, original, None));
        let mut changed = original.clone();
        changed.opened_bodies.push(original.path);
        assert!(!same_runtime_header(original, &changed, None));
        // Equal body-local path indices need not denote the same
        // unfolding request (or the same language item).
        let t::DeclKind::Fn(f) = &original.kind else {
            unreachable!()
        };
        let end = Some(SignatureEnd {
            paths: original.paths.len(),
            tys: original.tys.len(),
            terms: original.terms.len(),
            locals: f.locals.len(),
        });
        let suffix = t::PathId(original.paths.len() as u32);
        let mut left = original.clone();
        left.paths.push("example::one".into());
        let mut right = original.clone();
        right.paths.push("example::two".into());
        assert!(same_runtime_header(&left, &right, end));
        left.opened_bodies.push(suffix);
        right.opened_bodies.push(suffix);
        assert!(!same_runtime_header(&left, &right, end));
        left.opened_bodies.clear();
        right.opened_bodies.clear();
        left.langs.push((suffix, "sample".into()));
        right.langs.push((suffix, "sample".into()));
        assert!(!same_runtime_header(&left, &right, end));
        let mut erased = original.clone();
        let t::DeclKind::Fn(f) = &mut erased.kind else {
            unreachable!()
        };
        f.attrs.erased = true;
        assert!(!same_runtime_header(&erased, &erased, None));
        let mut st = c::new_store();
        // The header needs the number of results in the contract. The
        // equation itself only belongs to the function's own elaboration.
        let initial = st.len();
        let env = Env::of(&mut st, 64, &decls);
        let header = st.len();
        assert_eq!(env.gives["example::value"].immediate, 1);
        let (_, patterns) = &env.fn_proofs["example::value"];
        assert_eq!(patterns.len(), 1);
        let Elaborated::Fn(item) = elaborate(&mut st, &env, &decls[0]).unwrap() else {
            unreachable!();
        };
        let c::LogicalTy::Ty { r#type } = &item.sig.needs[0].ty else {
            unreachable!();
        };
        assert_eq!(patterns[0], c::tree::tree(&st, *r#type));
        assert_eq!(header, initial);
        assert!(st.len() > initial);
    }

    #[test]
    fn provisional_worker_hits_require_the_same_snapshot_environment_and_store() {
        let target = proverb_target::Target::host();
        let std = StdPrefix::new(target, 1);
        let prefix = TypesPrefix::new(&std, 1);
        let resolve = |value| {
            let text = format!(
                "struct Boxed {{ n: u32 }}\nfn a(x: u32) -> u32 {{ x }}\nfn b(y: u32) -> u32 {{ let v{value} = y; v{value} }}"
            );
            let sources = PackageSource::from_example(&text);
            let parsed = parse_all(&sources, 1);
            let resolved = resolve_beside(&std, sources, parsed, 1);
            assert_eq!(resolved.errors(), 0);
            resolved
        };
        let original = resolve(2);
        let edited = resolve(3);
        let requests = proverb_work::Requests::default();
        let prepare = |cache: &ElaborationCache, resolved, expected| {
            let (exported, _) = cache.export(
                ExportRequests {
                    priorities: Some(&requests),
                    indexed: None,
                    ready: &|_, _| {},
                },
                &prefix,
                resolved,
                3,
                target,
                None,
            );
            assert_eq!(exported.errors(), 0);
            // Read the worker slots before computing the new environment.
            let hits = exported
                .staged
                .iter()
                .flat_map(|s| &s.slots)
                .filter(|s| matches!(s, Prepared::Hit(_)))
                .count();
            assert_eq!(hits, expected);
            exported
        };
        let mut cache = ElaborationCache::default();
        let mut st = c::new_store();
        let check = |cache: &mut ElaborationCache,
                     st: &mut Store,
                     resolved,
                     exported: Exported,
                     width,
                     hits,
                     streamed| {
            let env = Env::empty(width);
            let actual = chapter13_program_parallel(
                st,
                resolved,
                exported,
                &env,
                c::prelude(),
                3.into(),
                Some(cache),
            )
            .unwrap();
            assert_eq!(cache.counts(), (hits, 3 - hits));
            assert_eq!(cache.streamed(), streamed);
            let (fresh, _) = check_for_export(&prefix, resolved, 1, target, None);
            let control =
                chapter13_program_parallel(st, resolved, fresh, &env, c::prelude(), 1.into(), None)
                    .unwrap();
            assert_eq!(actual, control);
        };
        let cold = prepare(&cache, &original, 0);
        let slots = &cold.staged.as_ref().unwrap().slots;
        assert!(matches!(
            slots.as_slice(),
            [Prepared::Miss, Prepared::Fresh(_), Prepared::Fresh(_)]
        ));
        check(&mut cache, &mut st, &original, cold, 64, 0, 0);
        assert!(!cache.environment_reused());
        let warm = prepare(&cache, &original, 3);
        check(&mut cache, &mut st, &original, warm, 64, 3, 3);
        assert!(cache.environment_reused());
        // Even a candidate in the correct position needs the right identity.
        let mut mismatched = prepare(&cache, &original, 3);
        let slots = &mut mismatched.staged.as_mut().unwrap().slots;
        slots.swap(1, 2);
        check(&mut cache, &mut st, &original, mismatched, 64, 3, 1);
        let delayed = prepare(&cache, &original, 3);
        let change = prepare(&cache, &edited, 2);
        let slots = &change.staged.as_ref().unwrap().slots;
        assert!(matches!(slots[2], Prepared::Lowered(_)));
        check(&mut cache, &mut st, &edited, change, 64, 2, 2);
        assert_eq!(cache.early(), 1);
        // Renaming a body local requires fresh bindings, not a new environment.
        assert!(cache.environment_reused());
        // The slots of the two snapshots have the same numbers. Only
        // unchanged declarations are still reusable by comparison.
        check(&mut cache, &mut st, &original, delayed, 64, 2, 0);
        assert!(!cache.environment_reused());
        // Even successful early work is provisional until the caller
        // supplies its current prefix and store.
        let mut sibling = c::new_store();
        let unrelated = prepare(&cache, &edited, 2);
        assert!(matches!(
            unrelated.staged.as_ref().unwrap().slots[2],
            Prepared::Lowered(_)
        ));
        check(&mut cache, &mut sibling, &edited, unrelated, 64, 0, 0);
        assert_eq!(cache.early(), 0);
        let retargeted = prepare(&cache, &original, 2);
        assert!(matches!(
            retargeted.staged.as_ref().unwrap().slots[2],
            Prepared::Lowered(_)
        ));
        check(&mut cache, &mut sibling, &original, retargeted, 32, 0, 0);
        assert_eq!(cache.early(), 0);
        assert!(!cache.environment_reused());
        let unrelated = prepare(&cache, &original, 0);
        check(
            &mut cache,
            &mut c::new_store(),
            &original,
            unrelated,
            32,
            0,
            0,
        );
        assert!(!cache.environment_reused());
    }

    #[test]
    fn edited_caller_pulls_its_callee_and_lowers_before_unrelated_export() {
        use proverb_types::replay::{ResidentBodies, SourceCache};
        use proverb_work::{Priority, Requests};
        #[derive(Default)]
        struct Resident(ResidentBodies);
        type Key = [u8; 32];
        impl SourceCache for Resident {
            fn resident(&self) -> Option<&ResidentBodies> {
                Some(&self.0)
            }
            fn read(&self, _: &'static str, _: Key, _: Key, _: Key) -> Option<Vec<u8>> {
                None
            }
            fn write(&self, _: &'static str, _: Key, _: Key, _: Key, _: Vec<u8>) {}
        }
        let target = proverb_target::Target::host();
        let std = StdPrefix::new(target, 1);
        let prefix = TypesPrefix::new(&std, 1);
        let resolve = |value| {
            let text = format!(
                "fn caller() -> u32 {{ callee({value}u32) }}
                 fn unrelated() -> u32 {{ 0u32 }}
                 fn callee(n: u32) -> u32 {{ n }}"
            );
            let sources = PackageSource::from_example(&text);
            let parsed = parse_all(&sources, 1);
            resolve_beside(&std, sources, parsed, 1)
        };
        let original = resolve(1);
        let mut resident = Resident::default();
        let mut cache = ElaborationCache::default();
        let mut st = c::new_store();
        let (exported, reuse) = cache.export(
            ExportRequests {
                priorities: None,
                indexed: None,
                ready: &|_, _| {},
            },
            &prefix,
            &original,
            1,
            target,
            Some((&resident, false)),
        );
        resident.0 = reuse.resident.unwrap();
        chapter13_program_parallel(
            &mut st,
            &original,
            exported,
            &Env::empty(target.pointer_width.bits()),
            c::prelude(),
            1.into(),
            Some(&mut cache),
        )
        .unwrap();

        // One worker gives a deterministic order. A stage barrier here
        // would leave caller untouched until after unrelated was ready.
        let edited = resolve(2);
        let queue = Requests::default();
        let events = Mutex::new(Vec::new());
        let subscriber = ExportRequests {
            priorities: Some(&queue),
            indexed: None,
            ready: &|slot, tree| {
                let path = tree.path_of(tree.path);
                events.lock().unwrap().push(path.to_string());
                if path == "example::caller" {
                    queue.add(slot.callees().next().unwrap(), Priority::Launch);
                }
            },
        };
        let (checked, _) = ExportRequests {
            ready: &|slot, tree| {
                let ((job, _), _) = prepare_export(cache.previous.as_ref(), subscriber, slot, tree);
                if tree.path_of(tree.path) == "example::caller" {
                    assert!(matches!(job, Prepared::Lowered(_)));
                    events.lock().unwrap().push("lowered".into());
                }
            },
            ..subscriber
        }
        .check(&prefix, &edited, 1, target, Some((&resident, false)));
        assert_eq!(checked.errors(), 0, "{}", checked.render(&edited));
        assert_eq!(
            events.into_inner().unwrap(),
            [
                "example::caller",
                "lowered",
                "example::callee",
                "example::unrelated"
            ]
        );
    }

    #[test]
    fn fresh_leaf_jobs_and_deferred_calls_publish_in_source_order() {
        let target = proverb_target::Target::host();
        let std = StdPrefix::new(target, 1);
        let prefix = TypesPrefix::new(&std, 1);
        let env = Env::empty(target.pointer_width.bits());
        let mut st = c::new_store();
        let mut cache = ElaborationCache::default();
        for (value, callee, workers) in [(1, "a", 1), (2, "b", 1), (3, "a", 4)] {
            let text = format!(
                "fn a() -> u32 {{ {value}u32 }}
                 fn pick() -> u32 {{ let v{value} = {callee}(); v{value} }}
                 fn b() -> u32 {{ {value}0u32 }}"
            );
            let sources = PackageSource::from_example(&text);
            let parsed = parse_all(&sources, 1);
            let resolved = resolve_beside(&std, sources, parsed, 1);
            let (exported, _) = cache.export(
                ExportRequests {
                    priorities: None,
                    indexed: None,
                    ready: &|_, _| {},
                },
                &prefix,
                &resolved,
                workers,
                target,
                None,
            );
            assert_eq!(exported.errors(), 0, "{}", exported.render(&resolved));
            if value > 1 {
                let slots = &exported.staged.as_ref().unwrap().slots;
                let [
                    Prepared::Lowered(_),
                    Prepared::Fresh(cell),
                    Prepared::Lowered(_),
                ] = slots.as_slice()
                else {
                    panic!("the call must wait and both leaves must be ready");
                };
                assert_eq!(
                    cell.lock().unwrap().as_ref().unwrap().names,
                    [format!("v{value}")]
                );
            }
            let depth = st.lineage().len();
            let actual = chapter13_program_parallel(
                &mut st,
                &resolved,
                exported,
                &env,
                c::prelude(),
                workers.into(),
                Some(&mut cache),
            )
            .unwrap();
            assert_eq!(st.lineage().len(), depth + usize::from(value == 1));
            assert_eq!(cache.early(), if value == 1 { 0 } else { 2 });
            assert_eq!(cache.counts(), (0, 3));
            let (fresh, _) = check_for_export(&prefix, &resolved, 1, target, None);
            let control = chapter13_program_parallel(
                &mut st,
                &resolved,
                fresh,
                &env,
                c::prelude(),
                1.into(),
                None,
            )
            .unwrap();
            assert_eq!(actual, control);
        }
    }

    #[test]
    fn only_runtime_blocks_can_change_under_a_retained_environment() {
        let target = proverb_target::Target::host();
        let std = StdPrefix::new(target, 1);
        let prefix = TypesPrefix::new(&std, 1);
        let requests = proverb_work::Requests::default();
        let mut cache = ElaborationCache::default();
        let mut st = c::new_store();
        let env = Env::empty(64);
        for (value, bound, reverse, extra, reused) in [
            (1, 3, false, false, false),
            (2, 3, false, false, true),
            // The same first body finishes early, but a later contract
            // changes. Reject the early product and lower under the new env.
            (3, 4, false, false, false),
            (4, 4, false, false, true),
            (2, 4, true, false, false),
            (2, 4, true, true, false),
            (2, 4, true, true, true),
            (2, 4, true, false, false),
        ] {
            let a = format!("fn a() -> u32 {{ {value}u32 }}");
            let b = format!("fn b(x: u32) needs(@(x < {bound})) {{}}");
            let mut text = if reverse {
                format!("{b}\n{a}")
            } else {
                format!("{a}\n{b}")
            };
            if extra {
                text.push_str("\nfn c() {}");
            }
            let sources = PackageSource::from_example(&text);
            let parsed = parse_all(&sources, 1);
            let resolved = resolve_beside(&std, sources, parsed, 1);
            assert_eq!(resolved.errors(), 0);
            let (exported, _) = cache.export(
                ExportRequests {
                    priorities: Some(&requests),
                    indexed: None,
                    ready: &|_, _| {},
                },
                &prefix,
                &resolved,
                3,
                target,
                None,
            );
            assert_eq!(exported.errors(), 0, "{}", exported.render(&resolved));
            if !reverse && value != 1 {
                assert!(matches!(
                    exported.staged.as_ref().unwrap().slots[0],
                    Prepared::Lowered(_)
                ));
            }
            let actual = chapter13_program_parallel(
                &mut st,
                &resolved,
                exported,
                &env,
                c::prelude(),
                3.into(),
                Some(&mut cache),
            )
            .unwrap();
            assert_eq!(cache.environment_reused(), reused, "{text}");
            assert_eq!(cache.early(), usize::from(reused && !reverse), "{text}");
            if reused && !extra {
                assert_eq!(cache.counts(), (1, 1));
            }
            let (fresh, _) = check_for_export(&prefix, &resolved, 1, target, None);
            let (mut program, mut origins) = chapter13_program_parallel(
                &mut st,
                &resolved,
                fresh,
                &env,
                c::prelude(),
                1.into(),
                None,
            )
            .unwrap();
            // The session keeps `a` before `b` when the source swaps them.
            cache.place(c::prelude(), &mut program, &mut origins);
            assert_eq!(actual, (program, origins));
        }
    }
}
