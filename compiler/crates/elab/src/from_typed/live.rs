//! Retain raw per-declaration products. Linking trait members, admitting
//! definitions, solving signature holes and checking bodies all happen
//! after this point, including on a hit.
use super::{Bindings, Elaborated, Env, R, c, elaborate_with_reads, t};
use proverb_core::intern::FxMap;
use proverb_store::terms::{Layer, Store};
use proverb_types::identity::Identities;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

#[derive(Default)]
pub struct ElaborationCache {
    previous: Option<Snapshot>,
    counts: (usize, usize),
    streamed: usize,
}

impl ElaborationCache {
    /// Client declarations reused and elaborated on the last successful pass.
    pub fn counts(&self) -> (usize, usize) {
        self.counts
    }

    /// Reused products prepared by type workers and accepted by the reducer.
    pub fn streamed(&self) -> usize {
        self.streamed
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
        let Some(old) = &self.previous else {
            let (checked, reuse) = requests.check(prefix, resolved, threads, target, cache);
            return (checked.into(), reuse);
        };
        let staged = Staged::new(old);
        let (checked, reuse) = proverb_types::ExportRequests {
            ready: &|key, tree| {
                staged.prepare(old, key, tree);
                (requests.ready)(key, tree);
            },
            ..requests
        }
        .check(prefix, resolved, threads, target, cache);
        (
            Exported {
                checked,
                staged: Some(staged),
            },
            reuse,
        )
    }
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
            }),
        )
    }
}

pub(crate) struct Replay<'a> {
    cache: &'a mut ElaborationCache,
    staged: Option<Staged>,
}

impl<'a> From<&'a mut ElaborationCache> for Replay<'a> {
    fn from(cache: &'a mut ElaborationCache) -> Self {
        Self {
            cache,
            staged: None,
        }
    }
}

// Dense slots belong to one immutable snapshot. No worker locks the
// declaration map or reads term IDs out of the previous store.
enum Prepared {
    Hit(Box<Elaborated>),
    // Move the bindings to exactly one elaboration worker. Never wait
    // for another job: the slot is filled before dispatch.
    Changed(Box<Mutex<Option<Bindings>>>),
    Miss,
}

struct Staged {
    snapshot: Arc<()>,
    slots: Vec<OnceLock<Prepared>>,
    duplicate: AtomicBool,
}

impl Staged {
    fn new(old: &Snapshot) -> Self {
        Self {
            snapshot: old.tag.clone(),
            slots: (0..old.len).map(|_| OnceLock::new()).collect(),
            duplicate: AtomicBool::new(false),
        }
    }

    fn prepare(&self, old: &Snapshot, key: [u8; 32], tree: &t::TypedDecl) {
        if let Some(entry) = old.items.get(&key) {
            let product = if entry.input == *tree {
                Prepared::Hit(Box::new(entry.output.clone()))
            } else if let t::DeclKind::Fn(f) = &tree.kind {
                Prepared::Changed(Box::new(Mutex::new(Some(Bindings::new(tree, f)))))
            } else {
                Prepared::Miss
            };
            if self.slots[entry.slot].set(product).is_err() {
                // A key that routes two trees cannot identify a result.
                self.duplicate.store(true, Ordering::Relaxed);
            }
        }
    }
}

struct Snapshot {
    tag: Arc<()>,
    len: usize,
    lineage: Vec<Layer>,
    env: Env,
    // Keep the tree and raw product stationary as the entry moves
    // from snapshot to ordered publication and into the next snapshot.
    items: FxMap<[u8; 32], Box<Entry>>,
}

type Names = std::collections::BTreeSet<String>;
pub(super) type Definitions = std::cell::RefCell<Names>;

struct Entry {
    slot: usize,
    input: t::TypedDecl,
    output: Elaborated,
    definitions: Names,
}

impl Snapshot {
    fn validate(mut self, st: &Store, env: &Env) -> Option<Self> {
        // Numeric term IDs may repeat in a sibling layer.
        if !st
            .lineage()
            .iter()
            .map(|l| l.serial)
            .take(self.lineage.len())
            .eq(self.lineage.iter().map(|l| l.serial))
        {
            return None;
        }
        if self.env == *env {
            return Some(self);
        }

        // Compare the complete environment after separating the two
        // per-definition inputs. New fields automatically participate
        // in this comparison. The old snapshot is consumed on failure.
        let defs = std::mem::replace(&mut self.env.logic_fns, env.logic_fns.clone());
        let source = std::mem::replace(&mut self.env.source_logic, env.source_logic.clone());
        if self.env != *env {
            return None;
        }
        // Ordinary calls to built-in logical items can inline an elided
        // prelude constant. Keep that projection in the global guard.
        if !defs
            .iter()
            .filter(|(_, d)| d.elided)
            .eq(env.logic_fns.iter().filter(|(_, d)| d.elided))
        {
            return None;
        }
        self.items.retain(|_, entry| {
            entry.definitions.iter().all(|name| {
                defs.get(name) == env.logic_fns.get(name)
                    && source.get(name) == env.source_logic.get(name)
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
    decls: &[t::TypedDecl],
    schedule: proverb_work::Schedule<'_>,
    ids: Option<&Identities>,
    replay: Option<Replay<'_>>,
    mut publish: impl FnMut(usize, Elaborated) -> R<()>,
) -> R<()> {
    let resolve = |i: usize| {
        let d = &decls[i];
        ids.and_then(|ids| ids.of(proverb_resolve::FileId(d.file), d.node.0))
            .unwrap_or_else(|| *blake3::hash(d.path_of(d.path).as_bytes()).as_bytes())
    };
    let (mut cache, mut staged) = match replay {
        Some(replay) => (Some(replay.cache), replay.staged),
        None => (None, None),
    };
    let mut previous = cache
        .as_deref_mut()
        .and_then(|cache| cache.previous.take())
        .and_then(|old| old.validate(st, env));
    let mut streamed = 0;
    let mut ready = Vec::with_capacity(if previous.is_some() { decls.len() } else { 0 });
    let mut missing = Vec::new();
    // Cache the forward keys while building the reverse mapping. Only
    // missing jobs receive dispatch positions. The reducer reuses these
    // keys for both retained and fresh entries.
    let mut keys = Vec::new();
    let mut positions = FxMap::default();
    if let Some(old) = &mut previous {
        let mut slots = staged
            .as_mut()
            .filter(|s| Arc::ptr_eq(&s.snapshot, &old.tag) && !s.duplicate.load(Ordering::Relaxed))
            .map(|s| &mut s.slots);
        for (i, d) in decls.iter().enumerate() {
            // The key only locates a candidate. Equality includes all
            // types, paths, evidence, syntax node IDs and file identity.
            let identity = resolve(i);
            if schedule.requests.is_some() {
                keys.push(identity);
            }
            let mut bindings = None;
            let hit = old.items.remove(&identity).and_then(|mut entry| {
                // A prepared result belongs to this exact source occurrence.
                let prepared = slots
                    .as_mut()
                    .filter(|_| entry.input.file == d.file && entry.input.node == d.node)
                    .and_then(|slots| slots[entry.slot].take());
                entry.slot = i;
                let output = match prepared {
                    Some(Prepared::Hit(item)) => {
                        streamed += 1;
                        Some(item)
                    }
                    Some(Prepared::Changed(locals)) => {
                        bindings = Some(locals);
                        return None;
                    }
                    Some(Prepared::Miss) => return None,
                    None if entry.input == *d => None,
                    None => return None,
                };
                Some((entry, output))
            });
            if hit.is_none() {
                if schedule.requests.is_some() {
                    positions.insert(identity, missing.len());
                }
                missing.push((i, bindings));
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
    drop(staged);
    let count = if previous.is_some() {
        missing.len()
    } else {
        decls.len()
    };
    let index = |j: usize| if previous.is_some() { missing[j].0 } else { j };
    let mut next = FxMap::default();
    if cache.is_some() {
        next.reserve(decls.len());
    }
    let mut cursor = 0;
    let tracking = cache.is_some();
    let mut advance = |fresh: Option<(Elaborated, Names)>, end: usize| -> R<()> {
        if let Some((item, definitions)) = fresh {
            if cache.is_some() {
                next.insert(
                    key(cursor),
                    Box::new(Entry {
                        slot: cursor,
                        input: decls[cursor].clone(),
                        output: item.clone(),
                        definitions,
                    }),
                );
            }
            publish(cursor, item)?;
            cursor += 1;
        }
        while cursor < end {
            let (entry, output) = ready[cursor]
                .take()
                .expect("a retained slot between two misses");
            publish(
                cursor,
                output.map_or_else(|| entry.output.clone(), |item| *item),
            )?;
            next.insert(key(cursor), entry);
            cursor += 1;
        }
        Ok(())
    };
    advance(None, if count == 0 { decls.len() } else { index(0) })?;
    if count != 0 {
        let shared = Arc::new(std::mem::take(st));
        *st = Store::over_sealed(shared.clone());
        // Duplicate identities retain the general multi-job picker.
        let locate = |identity: &[u8; 32]| positions.get(identity).copied();
        schedule.ordered_indexed(
            count,
            |j| key(index(j)),
            (positions.len() == count).then_some(&locate),
            |j| {
                let mut own = Store::over_sealed(shared.clone());
                let reads = Definitions::default();
                let bindings = missing
                    .get(j)
                    .and_then(|(_, slot)| slot.as_ref())
                    .and_then(|slot| slot.lock().unwrap().take());
                elaborate_with_reads(
                    &mut own,
                    env,
                    &decls[index(j)],
                    tracking.then_some(&reads),
                    bindings,
                )
                .map(|item| (own, item, reads.into_inner()))
            },
            |j, result| {
                let (own, mut item, definitions) = result?;
                item.ids(&mut c::ids::Moved::new(&own, st));
                drop(own);
                let end = if j + 1 < count {
                    index(j + 1)
                } else {
                    decls.len()
                };
                advance(Some((item, definitions)), end)
            },
        )?;
    }
    if let Some(cache) = cache {
        cache.streamed = streamed;
        cache.counts = (decls.len() - count, count);
        cache.previous = Some(Snapshot {
            tag: Arc::new(()),
            len: decls.len(),
            lineage: st.lineage(),
            env: previous.map_or_else(|| env.clone(), |old| old.env),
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
        let mut st = c::new_store();
        // The header needs the number of results in the contract. The
        // equation itself only belongs to the function's own elaboration.
        let initial = st.len();
        let env = Env::of(&mut st, 64, &decls);
        let header = st.len();
        assert_eq!(env.gives["example::value"], 1);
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
                "struct Boxed {{ n: u32 }}\nfn a() -> u32 {{ 1u32 }}\nfn b() -> u32 {{ {value}u32 }}"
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
                    priorities: &requests,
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
                .filter(|s| matches!(s.get(), Some(Prepared::Hit(_))))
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
        check(&mut cache, &mut st, &original, cold, 64, 0, 0);
        let warm = prepare(&cache, &original, 3);
        check(&mut cache, &mut st, &original, warm, 64, 3, 3);
        let duplicate = prepare(&cache, &original, 3);
        let old = cache.previous.as_ref().unwrap();
        let (&key, entry) = old.items.iter().next().unwrap();
        duplicate
            .staged
            .as_ref()
            .unwrap()
            .prepare(old, key, &entry.input);
        check(&mut cache, &mut st, &original, duplicate, 64, 3, 0);
        let delayed = prepare(&cache, &original, 3);
        let change = prepare(&cache, &edited, 2);
        let slots = &change.staged.as_ref().unwrap().slots;
        assert_eq!(
            slots
                .iter()
                .filter(|s| matches!(s.get(), Some(Prepared::Changed(_))))
                .count(),
            1
        );
        check(&mut cache, &mut st, &edited, change, 64, 2, 2);
        // The slots of the two snapshots have the same numbers. Only
        // unchanged declarations are still reusable by comparison.
        check(&mut cache, &mut st, &original, delayed, 64, 2, 0);
        let retargeted = prepare(&cache, &original, 3);
        check(&mut cache, &mut st, &original, retargeted, 32, 0, 0);
        let unrelated = prepare(&cache, &original, 3);
        check(
            &mut cache,
            &mut c::new_store(),
            &original,
            unrelated,
            32,
            0,
            0,
        );
    }
}
