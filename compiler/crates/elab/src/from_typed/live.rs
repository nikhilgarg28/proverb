//! Retain raw per-declaration products. Linking trait members, admitting
//! definitions, solving signature holes and checking bodies all happen
//! after this point, including on a hit.
use super::{Elaborated, Env, R, c, elaborate, t};
use proverb_core::intern::FxMap;
use proverb_store::terms::{Layer, Store};
use proverb_types::identity::Identities;
use std::sync::Arc;

#[derive(Default)]
pub struct ElaborationCache {
    previous: Option<Snapshot>,
    counts: (usize, usize),
}

impl ElaborationCache {
    /// Client declarations reused and elaborated on the last successful pass.
    pub fn counts(&self) -> (usize, usize) {
        self.counts
    }
}

struct Snapshot {
    lineage: Vec<Layer>,
    env: Env,
    items: FxMap<[u8; 32], Entry>,
}

struct Entry {
    input: t::TypedDecl,
    output: Elaborated,
}

impl Snapshot {
    fn matches(&self, st: &Store, env: &Env) -> bool {
        // Numeric term IDs may repeat in a sibling layer. Check lineage
        // before comparing anything containing a term, including Env.
        st.lineage()
            .iter()
            .map(|l| l.serial)
            .take(self.lineage.len())
            .eq(self.lineage.iter().map(|l| l.serial))
            && self.env == *env
    }
}

/// Schedule only missing inputs. The same ordered reducer sees fresh and
/// retained declarations in source order, including the first error.
pub(super) fn deliver(
    st: &mut Store,
    env: &Env,
    decls: &[t::TypedDecl],
    threads: usize,
    ids: Option<&Identities>,
    mut cache: Option<&mut ElaborationCache>,
    mut publish: impl FnMut(usize, Elaborated) -> R<()>,
) -> R<()> {
    let key = |i: usize| {
        let d = &decls[i];
        ids.and_then(|ids| ids.of(proverb_resolve::FileId(d.file), d.node.0))
            .unwrap_or_else(|| *blake3::hash(d.path_of(d.path).as_bytes()).as_bytes())
    };
    let mut previous = cache
        .as_deref_mut()
        .and_then(|cache| cache.previous.take())
        .filter(|old| old.matches(st, env));
    let mut ready = Vec::new();
    let mut missing = Vec::new();
    if let Some(old) = &mut previous {
        for (i, d) in decls.iter().enumerate() {
            // The key only locates a candidate. Equality includes all
            // types, paths, evidence, syntax node IDs and file identity.
            let hit = old.items.remove(&key(i)).filter(|entry| entry.input == *d);
            if hit.is_none() {
                missing.push(i);
            }
            ready.push(hit);
        }
    }
    let count = if previous.is_some() {
        missing.len()
    } else {
        decls.len()
    };
    let index = |j: usize| if previous.is_some() { missing[j] } else { j };
    let mut next = FxMap::default();
    let mut cursor = 0;
    let mut advance = |fresh: Option<Elaborated>, end: usize| -> R<()> {
        if let Some(item) = fresh {
            if cache.is_some() {
                next.insert(
                    key(cursor),
                    Entry {
                        input: decls[cursor].clone(),
                        output: item.clone(),
                    },
                );
            }
            publish(cursor, item)?;
            cursor += 1;
        }
        while cursor < end {
            let entry = ready[cursor]
                .take()
                .expect("a retained slot between two misses");
            publish(cursor, entry.output.clone())?;
            next.insert(key(cursor), entry);
            cursor += 1;
        }
        Ok(())
    };
    advance(None, if count == 0 { decls.len() } else { index(0) })?;
    if count != 0 {
        let shared = Arc::new(std::mem::take(st));
        *st = Store::over_sealed(shared.clone());
        proverb_work::ordered(
            count,
            threads,
            |j| key(index(j)),
            |j| {
                let mut own = Store::over_sealed(shared.clone());
                elaborate(&mut own, env, &decls[index(j)]).map(|item| (own, item))
            },
            |j, result| {
                let (own, mut item) = result?;
                item.ids(&mut c::ids::Moved::new(&own, st));
                drop(own);
                let end = if j + 1 < count {
                    index(j + 1)
                } else {
                    decls.len()
                };
                advance(Some(item), end)
            },
        )?;
    }
    if let Some(cache) = cache {
        cache.counts = (decls.len() - count, count);
        cache.previous = Some(Snapshot {
            lineage: st.lineage(),
            env: previous.map_or_else(|| env.clone(), |old| old.env),
            items: next,
        });
    }
    Ok(())
}
