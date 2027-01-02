//! Retain raw per-declaration products. Linking trait members, admitting
//! definitions, solving signature holes and checking bodies all happen
//! after this point, including on a hit.
use super::{Bindings, Elaborated, Env, MODEL, R, c, elaborate_with_reads, t};
use proverb_core::intern::FxMap;
use proverb_store::terms::{Layer, Store};
use proverb_types::{identity::Identities, replay::BodyInputs, typed_out::SignatureEnd};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, OnceLock};

mod admission;
mod assembly;
mod names;
use assembly::{Assembly, Tables};

#[derive(Default)]
pub struct ElaborationCache {
    pub(crate) made: crate::made::Cache,
    previous: Option<Snapshot>,
    sparse: bool,
    counts: (usize, usize),
    streamed: usize,
    early: usize,
    environment_reused: bool,
    tables: Tables,
}

impl ElaborationCache {
    /// Client declarations reused and elaborated on the last successful pass.
    pub fn counts(&self) -> (usize, usize) {
        self.counts
    }

    /// How many static initializers actually ran in this revision.
    pub fn static_runs(&self) -> usize {
        self.made.evaluations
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
        prefix: &proverb_types::TypesPrefix,
        resolved: &proverb_resolve::Resolved,
        threads: usize,
        target: proverb_target::Target,
        cache: Option<(&dyn proverb_types::replay::SourceCache, bool)>,
    ) -> (Exported, proverb_types::SourceReuse) {
        let old = self.previous.as_ref().filter(|old| {
            old.env.pointer_width == target.pointer_width.bits()
                && old.env.scalar_align == target.scalar_align
        });
        let slots = OnceLock::new();
        let ready = |slot: proverb_types::ExportSlot, tree: &t::TypedDecl| {
            let (capacity, index) = (slot.capacity, slot.index);
            let outputs =
                slots.get_or_init(|| (0..capacity).map(|_| OnceLock::new()).collect::<Vec<_>>());
            assert!(
                outputs[index].set(prepare_export(old, slot, tree)).is_ok(),
                "export job published twice"
            );
        };
        let (checked, reuse) =
            proverb_types::check_and_stream(prefix, resolved, threads, target, cache, &ready);
        let staged = slots.into_inner().map(|slots| {
            let mut unchanged = true;
            let (slots, signatures) = slots
                .into_iter()
                .filter_map(OnceLock::into_inner)
                .enumerate()
                .map(|(i, ((job, prior), signature))| {
                    unchanged &= prior.is_some_and(|entry| entry.stands_at(i));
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

/// Compare a tree with the last revision's, or begin to lower it, on the
/// worker that made it.
fn prepare_export<'a>(
    old: Option<&'a Snapshot>,
    slot: proverb_types::ExportSlot,
    tree: &t::TypedDecl,
) -> ((Prepared, Option<&'a Entry>), Header) {
    let header = Header {
        end: slot.signature,
        inputs: slot.inputs,
    };
    (Prepared::new(old, slot.key, tree, &header), header)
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
        let checked = self.checked;
        let replay = cache.map(|cache| {
            let headers = match &self.staged {
                Some(_) => None,
                None => cache
                    .previous
                    .as_ref()
                    .and_then(|old| old.headers(&checked)),
            };
            Replay {
                cache,
                staged: self.staged,
                headers,
                client: None,
            }
        });
        (checked, replay)
    }
}

pub(crate) struct Replay<'a> {
    cache: &'a mut ElaborationCache,
    staged: Option<Staged>,
    /// the header of each declaration, where no worker staged it
    headers: Option<Headers>,
    client: Option<(Box<Env>, Arc<Env>)>,
}

impl<'a> From<&'a mut ElaborationCache> for Replay<'a> {
    fn from(cache: &'a mut ElaborationCache) -> Self {
        Self {
            cache,
            staged: None,
            headers: None,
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
        threads: usize,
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
                Arc::new(base.clone().source(decls).with_inputs(st, decls, threads)),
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
    /// With what the snapshot has of a declaration of the same header.
    fn new<'a>(
        old: Option<&'a Snapshot>,
        key: [u8; 32],
        tree: &t::TypedDecl,
        header: &Header,
    ) -> (Self, Option<&'a Entry>) {
        let entry = old.and_then(|o| o.items.get(&key)).map(|entry| &**entry);
        if let Some(entry) = entry
            && entry.matches(tree)
        {
            return (
                Self::Hit(Box::new((key, entry.output.clone()))),
                Some(entry),
            );
        }
        if let t::DeclKind::Fn(f) = &tree.kind {
            let prior = entry.filter(|e| {
                e.header.end == header.end && same_runtime_header(&e.input, tree, header.end)
            });
            let bindings = Bindings::new(tree, f);
            // Only speculate across calls already present in the old
            // namespace with the same recorded type inputs. The reducer
            // still requires the complete current elaboration environment.
            let compatible = || {
                let Entry {
                    header: old, input, ..
                } = entry?;
                let (a, b) = (old.inputs.as_ref()?, header.inputs.as_ref()?);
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
            let t::TypedDecl { kind, paths, tys, terms, type_impls, strategies, drops: _, undropped: _, $($field),+ } = a;
            let (t::DeclKind::Fn(f), t::DeclKind::Fn(g)) = (kind, &b.kind) else {
                return false;
            };
            let t::FnDecl { body, locals, opaque: _, unwritten: _, passed_on: _, $($param),+ } = f;
            !f.attrs.erased
                && body.is_some() == g.body.is_some()
                $(&& $field == &b.$field)+
                $(&& $param == &g.$param)+
                && prefix(paths,&b.paths,signature.map(|s|s.paths))
                && prefix(tys,&b.tys,signature.map(|s|s.tys))
                && prefix(terms,&b.terms,signature.map(|s|s.terms))
                && prefix(strategies,&b.strategies,signature.map(|s|s.strategies))
                && prefix(locals,&g.locals,signature.map(|s|s.locals))
                && prefix(type_impls,&b.type_impls,signature.map(|s|s.type_impls))
                && a.opened_bodies.iter().chain(&a.sized).chain(a.langs.iter().map(|(p,_)|p))
                    .all(|&p| a.path_of(p) == b.path_of(p))
        }};
    }
    compare!(
        path, file, module, node, lang, langs, opened_bodies, sized;
        type_params, wheres, generic, params, needs, ret, ret_mode, ret_places,
        result, result_parts, logical_results, gives, decreases, decidable, attrs,
    )
}

#[derive(Default, Clone)]
struct Header {
    end: Option<SignatureEnd>,
    inputs: Option<BodyInputs>,
}

impl Header {
    fn of(change: &proverb_types::Replacement) -> Self {
        Self {
            end: change.end,
            inputs: change.inputs.clone(),
        }
    }
}

type Headers = FxMap<[u8; 32], Header>;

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
    /// whether the header of each entry is known
    headed: bool,
    /// the export that this is of, once its program is assembled
    version: Option<proverb_types::ExportVersion>,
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
    Static(String),
}

type Dependencies = std::collections::BTreeSet<Read>;
pub(super) type Reads = std::cell::RefCell<Dependencies>;

struct Entry {
    position: usize,
    header: Header,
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
    /// Whether the environment can be the same with this at another place.
    /// It finds a run-time function by name alone.
    fn stands_at(&self, position: usize) -> bool {
        matches!(self.input.kind, t::DeclKind::Fn(_)) || self.position == position
    }

    fn matches(&self, tree: &t::TypedDecl) -> bool {
        std::ptr::eq(self.input.as_ref(), tree) || *self.input == *tree
    }
}

impl ElaborationCache {
    pub fn sparse(&self) -> bool {
        self.sparse
    }
}

impl Snapshot {
    /// The headers of an export that edits the one that this is of.
    fn headers(&self, checked: &proverb_types::Checked) -> Option<Headers> {
        let edits = checked.edits_since(self.version.as_ref()?)?;
        let kept = self.items.iter();
        let mut headers: Headers = kept
            .map(|(&key, entry)| (key, entry.header.clone()))
            .collect();
        headers.extend(edits.changed.iter().map(|c| (c.key, Header::of(c))));
        Some(headers)
    }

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
        if std::ptr::eq(self.env.as_ref(), env) || c::exactly(|| *self.env == *env) {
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
        let statics = std::mem::replace(&mut old.statics, env.statics.clone());
        if c::exactly(|| old != env) {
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
                Read::Static(name) => statics.get(name) == env.statics.get(name),
            })
        });
        Some(self)
    }
}

/// How many functions may be elaborated before the logic of their program is
/// admitted. Each keeps its terms in a store of its own until then.
const AHEAD: usize = 1 << 16;

/// Publishes what [`deliver`] left to its body, once: another call finds
/// nothing left.
pub(super) type Rest<'a, S> = &'a mut dyn FnMut(&mut Store, &mut S) -> R<()>;

/// Schedule only missing inputs. The same ordered reducer sees fresh and
/// retained declarations in the order of `decls`.
///
/// The error reported is the first in the order of the source, types first.
/// A session keeps `decls` in an order of its own, where one that an edit
/// added again is at the end, so after a failure the declarations that are
/// written before the failing one but come after it are elaborated too.
///
/// Nothing logical depends on a function, so in a program without a last
/// revision `sink` first gets all other declarations. Then `body` runs while
/// workers elaborate the functions, which it gets from its `Rest`, in that
/// order too. An error of any declaration goes before one of the body.
#[allow(clippy::too_many_arguments)]
pub(super) fn deliver<S, T>(
    st: &mut Store,
    sink: &mut S,
    env: &Env,
    decls: &[impl Tree],
    threads: usize,
    ids: Option<&Identities>,
    replay: Option<Replay<'_>>,
    mut publish: impl FnMut(&mut S, usize, Elaborated) -> R<()>,
    body: impl FnOnce(&mut Store, &mut S, Rest<'_, S>) -> R<T>,
) -> R<T> {
    let resolve = |i: usize| {
        let d = decls[i].borrow();
        ids.and_then(|ids| ids.of(proverb_resolve::FileId(d.file), d.node.0))
            .unwrap_or_else(|| *blake3::hash(d.path_of(d.path).as_bytes()).as_bytes())
    };
    let (mut cache, staged, mut known, client) = match replay {
        Some(replay) => (
            Some(replay.cache),
            replay.staged,
            replay.headers,
            replay.client,
        ),
        None => (None, None, None, None),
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
    let mut slots = staged.filter(|s| s.slots.len() == decls.len());
    if let Some(old) = &mut previous {
        let same_snapshot = slots.as_ref().is_some_and(|s| s.matches(old));
        for (i, d) in decls.iter().enumerate() {
            let d = d.borrow();
            // The key only locates a candidate. Equality includes all
            // types, paths, evidence, syntax node IDs and file identity.
            let identity = resolve(i);
            let hit = old.items.remove(&identity).and_then(|entry| {
                if same_snapshot && let Some(staged) = &mut slots {
                    let slot = &mut staged.slots[i];
                    match std::mem::replace(slot, Prepared::Miss) {
                        Prepared::Hit(item) if item.0 == identity => {
                            streamed += 1;
                            return Some(Ready::Retained(entry, Some(item)));
                        }
                        Prepared::Lowered(item)
                            if item.0 == identity && environment_reused && staged.unchanged =>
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
                missing.push(i);
            }
            ready.push(hit);
        }
    }
    let retained = previous.is_some();
    let mut late = Vec::new();
    if !retained {
        let function = |&i: &usize| matches!(decls[i].borrow().kind, t::DeclKind::Fn(_));
        (late, missing) = (0..decls.len()).partition(function);
    }
    let count = missing.len() + late.len();
    let mut body = Some(body);
    let mut next = FxMap::default();
    if cache.is_some() {
        next.reserve(decls.len());
    }
    let mut headers = slots.as_mut().map(|s| std::mem::take(&mut s.signatures));
    let headed = headers.is_some() || known.is_some();
    let staged = slots.as_ref();
    let mut header = |i: usize| match (&mut headers, &mut known) {
        (Some(headers), _) => std::mem::take(&mut headers[i]),
        (None, Some(headers)) => headers.remove(&resolve(i)).unwrap_or_default(),
        (None, None) => Header::default(),
    };
    let tracking = cache.is_some();
    // Publish the declaration at `cursor`, elaborated as `fresh` or retained.
    let mut settle =
        |st: &mut Store, sink: &mut S, cursor: usize, fresh: Option<Lowering>| -> R<()> {
            let (own, mut item, dependencies) = if let Some(job) = fresh {
                job
            } else {
                match ready[cursor]
                    .take()
                    .expect("a ready slot between two misses")
                {
                    Ready::Lowered(product) => product.1,
                    Ready::Retained(mut entry, output) => {
                        publish(
                            sink,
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
                        entry.header = header(cursor);
                        next.insert(resolve(cursor), entry);
                        return Ok(());
                    }
                }
            };
            item.ids(&mut c::ids::Moved::new(&own, st));
            if tracking {
                next.insert(
                    resolve(cursor),
                    Box::new(Entry {
                        position: cursor,
                        header: header(cursor),
                        input: decls[cursor]
                            .shared()
                            .cloned()
                            .unwrap_or_else(|| Arc::new(decls[cursor].borrow().clone())),
                        output: item.clone(),
                        dependencies,
                    }),
                );
            }
            publish(sink, cursor, item).map_err(|e| e.in_file(decls[cursor].borrow().file))
        };
    if retained {
        for i in 0..missing.first().copied().unwrap_or(decls.len()) {
            settle(st, sink, i, None)?;
        }
    }
    // Deferred jobs need the same immutable terms as early jobs, and so does
    // an edit of this revision, also when every declaration was known.
    // Retained products already published into st are not inputs.
    if terms.is_none() && (count != 0 || client.is_some()) {
        let base = std::mem::take(st).seal();
        *st = Store::over_sealed(base.clone());
        terms = Some(base);
    }
    let mut made = None;
    if let Some(shared) = terms.clone().filter(|_| count != 0) {
        let lower = |i: usize| {
            let bindings = match staged.map(|s| &s.slots[i]) {
                Some(Prepared::Fresh(cell)) => cell.lock().unwrap().take(),
                _ => None,
            };
            lower(&shared, env, decls[i].borrow(), bindings, tracking)
        };
        // `error` is that of `at`, the first in `decls` to fail: give the
        // first in the source
        macro_rules! first_written {
            ($error:expr, $at:expr) => {{
                let written = |i: usize| {
                    let d = decls[i].borrow();
                    (matches!(d.kind, t::DeclKind::Fn(_)), d.file, d.node.0)
                };
                let at = written($at);
                let mut before: Vec<usize> = (missing.iter().chain(&late).copied())
                    .filter(|&i| i > $at && written(i) < at)
                    .collect();
                before.sort_unstable_by_key(|&i| written(i));
                proverb_work::ordered(
                    before.len(),
                    threads,
                    |k| lower(before[k]),
                    |k, result| settle(st, sink, before[k], Some(result?)),
                )
                .err()
                .unwrap_or($error)
            }};
        }
        let mut at = 0;
        let first = proverb_work::ordered(
            missing.len(),
            threads,
            |j| lower(missing[j]),
            |j, result| {
                at = missing[j];
                settle(st, sink, at, Some(result?))?;
                if retained {
                    for i in at + 1..missing.get(j + 1).copied().unwrap_or(decls.len()) {
                        at = i;
                        settle(st, sink, i, None)?;
                    }
                }
                Ok(())
            },
        );
        if let Err(error) = first {
            // a function before it can have an error too
            let before = late.partition_point(|&i| i < at);
            let mut earlier = at;
            let found = proverb_work::ordered(
                before,
                threads,
                |j| lower(late[j]),
                |j, result| {
                    earlier = late[j];
                    settle(st, sink, late[j], Some(result?))
                },
            );
            return Err(match found {
                Err(error) => first_written!(error, earlier),
                Ok(()) => first_written!(error, at),
            });
        }
        let mut failed = None;
        let out = proverb_work::beside(
            late.len(),
            threads,
            AHEAD,
            |j| lower(late[j]),
            |results| {
                let mut results = Some(results);
                let mut rest = |st: &mut Store, sink: &mut S| {
                    for (j, result) in results.take().into_iter().flatten() {
                        let settled = result.and_then(|r| settle(st, sink, late[j], Some(r)));
                        settled.inspect_err(|_| failed = Some(late[j]))?;
                    }
                    Ok(())
                };
                let made = (body.take().unwrap())(st, sink, &mut rest);
                rest(st, sink).map(|()| made)
            },
        );
        made = Some(match (out, failed) {
            (Err(error), Some(at)) | (Ok(Err(error)), Some(at)) => Err(first_written!(error, at)),
            (out, _) => out?,
        });
    }
    let made = made.unwrap_or_else(|| (body.take().unwrap())(st, sink, &mut |_, _| Ok(())));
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
            headed,
            version: None,
            tag: Arc::new(()),
            lineage: st.lineage(),
            terms: terms.filter(|_| base.is_some()),
            env,
            base,
            items: next,
        });
    }
    made
}

#[cfg(test)]
mod tests {
    use super::super::elaborate;
    use super::*;
    use crate::from_source::chapter13_program_parallel;
    use proverb_resolve::{PackageSource, StdPrefix, parse_all, resolve_beside};
    use proverb_types::{TypesPrefix, check_for_export};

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
        let env = Env::on(target);
        for (tree, hits) in [(&first, 0), (&first, 1), (&independent, 1)] {
            deliver(
                &mut st,
                &mut (),
                &env,
                std::slice::from_ref(tree),
                1,
                None,
                Some((&mut cache).into()),
                |_, _, _| Ok(()),
                |st, sink, rest| rest(st, sink),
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
    fn the_first_error_in_source_order_is_reported() {
        let target = proverb_target::Target::host();
        let std = StdPrefix::new(target, 1);
        let prefix = TypesPrefix::new(&std, 1);
        let source = "fn a() -> u32 { 1u32 }\nstruct S { n: u32 }\n\
            fn b() -> u32 { 2u32 }\nstruct T { n: u32 }";
        let sources = PackageSource::from_example(source);
        let parsed = parse_all(&sources, 1);
        let resolved = resolve_beside(&std, sources, parsed, 1);
        let (checked, _) = check_for_export(&prefix, &resolved, 1, target, None);
        let trees = proverb_types::typed_out::into_trees(&resolved, checked);
        let decls: Vec<_> = trees.into_iter().map(|(_, d)| d.unwrap()).collect();
        assert_eq!(decls.len(), 4);
        let functions: Vec<bool> = decls
            .iter()
            .map(|d| matches!(d.kind, t::DeclKind::Fn(_)))
            .collect();
        let failed = |what: &'static str| super::super::unsupported::<()>(t::NodeId(0), what);
        // the same declarations as a session can keep them after edits
        let reversed: Vec<_> = decls.iter().rev().cloned().collect();
        // which declarations fail, and whether the body does
        for (bad, threads, back) in (0..32).flat_map(|bad| {
            [
                (bad, 1, false),
                (bad, 3, false),
                (bad, 1, true),
                (bad, 3, true),
            ]
        }) {
            let decls = if back { &reversed } else { &decls };
            let at = |i: usize| if back { 3 - i } else { i };
            let mut st = c::new_store();
            let env = Env::of(&mut st, 64, decls);
            let mut seen = vec![];
            let got = deliver(
                &mut st,
                &mut seen,
                &env,
                decls,
                threads,
                None,
                None,
                |seen: &mut Vec<usize>, i, _| {
                    seen.push(at(i));
                    match bad >> at(i) & 1 {
                        0 => Ok(()),
                        _ => failed(["0", "1", "2", "3"][at(i)]),
                    }
                },
                |st, seen, rest| {
                    // what is not a function is here already
                    assert!(seen.iter().all(|&i| !functions[i]));
                    if bad >> 4 == 1 {
                        return failed("body");
                    }
                    rest(st, seen)
                },
            );
            let first = (0..4).find(|i| bad >> i & 1 == 1).map(|i| i.to_string());
            let first = first.or((bad >> 4 == 1).then(|| "body".into()));
            assert_eq!(got.err().map(|e| e.construct.to_string()), first);
            if bad == 0 {
                seen.sort();
                assert_eq!(seen, [0, 1, 2, 3]);
            }
        }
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
            type_impls: original.type_impls.len(),
            strategies: original.strategies.len(),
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
        let prepare = |cache: &ElaborationCache, resolved, expected| {
            let (exported, _) = cache.export(&prefix, resolved, 3, target, None);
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
                3,
                Some(cache),
            )
            .unwrap();
            assert_eq!(cache.counts(), (hits, 3 - hits));
            assert_eq!(cache.streamed(), streamed);
            let (fresh, _) = check_for_export(&prefix, resolved, 1, target, None);
            let control =
                chapter13_program_parallel(st, resolved, fresh, &env, c::prelude(), 1, None)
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
    fn an_edited_function_is_lowered_before_the_next_one_is_checked() {
        use proverb_types::replay::{ResidentBodies, SourceCache};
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
        let (exported, reuse) =
            cache.export(&prefix, &original, 1, target, Some((&resident, false)));
        resident.0 = reuse.resident.unwrap();
        chapter13_program_parallel(
            &mut st,
            &original,
            exported,
            &Env::on(target),
            c::prelude(),
            1,
            Some(&mut cache),
        )
        .unwrap();

        // One worker gives a deterministic order. A stage barrier here
        // would leave caller untouched until after unrelated was ready.
        let edited = resolve(2);
        let events = Mutex::new(Vec::new());
        let ready = |slot: proverb_types::ExportSlot, tree: &t::TypedDecl| {
            let path = tree.path_of(tree.path);
            events.lock().unwrap().push(path.to_string());
            let ((job, _), _) = prepare_export(cache.previous.as_ref(), slot, tree);
            if path == "example::caller" {
                assert!(matches!(job, Prepared::Lowered(_)));
                events.lock().unwrap().push("lowered".into());
            }
        };
        let cached: Option<(&dyn SourceCache, bool)> = Some((&resident, false));
        let (checked, _) =
            proverb_types::check_and_stream(&prefix, &edited, 1, target, cached, &ready);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&edited));
        assert_eq!(
            events.into_inner().unwrap(),
            [
                "example::caller",
                "lowered",
                "example::unrelated",
                "example::callee"
            ]
        );
    }

    #[test]
    fn fresh_leaf_jobs_and_deferred_calls_publish_in_source_order() {
        let target = proverb_target::Target::host();
        let std = StdPrefix::new(target, 1);
        let prefix = TypesPrefix::new(&std, 1);
        let env = Env::on(target);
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
            let (exported, _) = cache.export(&prefix, &resolved, workers, target, None);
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
                workers,
                Some(&mut cache),
            )
            .unwrap();
            assert_eq!(st.lineage().len(), depth + usize::from(value == 1));
            assert_eq!(cache.early(), if value == 1 { 0 } else { 2 });
            assert_eq!(cache.counts(), (0, 3));
            let (fresh, _) = check_for_export(&prefix, &resolved, 1, target, None);
            let control =
                chapter13_program_parallel(&mut st, &resolved, fresh, &env, c::prelude(), 1, None)
                    .unwrap();
            assert_eq!(actual, control);
        }
    }

    #[test]
    fn only_runtime_blocks_can_change_under_a_retained_environment() {
        let target = proverb_target::Target::host();
        let std = StdPrefix::new(target, 1);
        let prefix = TypesPrefix::new(&std, 1);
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
            let (exported, _) = cache.export(&prefix, &resolved, 3, target, None);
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
                3,
                Some(&mut cache),
            )
            .unwrap();
            assert_eq!(cache.environment_reused(), reused, "{text}");
            assert_eq!(cache.early(), usize::from(reused && !reverse), "{text}");
            if reused && !extra {
                assert_eq!(cache.counts(), (1, 1));
            }
            let (fresh, _) = check_for_export(&prefix, &resolved, 1, target, None);
            let (mut program, mut origins) =
                chapter13_program_parallel(&mut st, &resolved, fresh, &env, c::prelude(), 1, None)
                    .unwrap();
            // The session keeps `a` before `b` when the source swaps them.
            cache.place(c::prelude(), &mut program, &mut origins);
            assert_eq!(actual, (program, origins));
        }
    }

    /// A contract that names a static says its value, so its function is
    /// elaborated again when the value changes. One that only loads the
    /// static is not, nor is a caller, whose proof is found later.
    #[test]
    fn a_changed_static_reaches_only_what_reads_its_value() {
        let target = proverb_target::Target::host();
        let std = StdPrefix::new(target, 1);
        let prefix = TypesPrefix::new(&std, 1);
        let env = Env::on(target);
        let mut st = c::new_store();
        let mut cache = ElaborationCache::default();
        for (limit, counts) in [(3, (0, 6)), (4, (4, 2)), (4, (6, 0))] {
            let text = format!(
                "static LIMIT: u32 = {limit}u32;
                 static OTHER: u32 = 1u32;
                 fn aside() -> u32 {{ OTHER }}
                 fn load() -> u32 {{ LIMIT }}
                 fn small(x: u32) -> u32 needs(@(x < LIMIT)) {{ x }}
                 fn caller() -> u32 {{ small(2u32) }}"
            );
            let sources = PackageSource::from_example(&text);
            let parsed = parse_all(&sources, 1);
            let resolved = resolve_beside(&std, sources, parsed, 1);
            let mut check = |cache| {
                let (checked, _) = check_for_export(&prefix, &resolved, 1, target, None);
                assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
                let prelude = c::prelude();
                chapter13_program_parallel(&mut st, &resolved, checked, &env, prelude, 1, cache)
                    .unwrap()
            };
            let warm = check(Some(&mut cache));
            assert_eq!(warm, check(None), "{limit}");
            assert_eq!(cache.counts(), counts, "{limit}");
        }
    }
}
