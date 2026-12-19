//! A linear refutation is a small directed graph of cancellations. A saved
//! edge chooses two earlier rows and an axis. It supplies neither coefficients
//! nor proof terms. Rebuild those from today's context and check the result
//! in the kernel exactly as for fresh search.
use super::{Derivation, ROWS, Row};
use num_traits::{Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// Storage for untrusted search hints. Losing a hint costs only search.
pub trait PlanStore: Send + Sync {
    fn read_plan(&self, key: &[u8; 32]) -> Option<Vec<u8>>;
    fn write_plan(&self, key: [u8; 32], bytes: Vec<u8>);
}

pub struct Plans {
    pub(super) store: Box<dyn PlanStore>,
    pub(super) hits: AtomicUsize,
    pub(super) misses: AtomicUsize,
}

impl Plans {
    pub fn new(store: impl PlanStore + 'static) -> Self {
        Self {
            store: Box::new(store),
            hits: AtomicUsize::new(0),
            misses: AtomicUsize::new(0),
        }
    }

    pub fn take_counts(&self) -> (usize, usize) {
        (self.hits.swap(0, Relaxed), self.misses.swap(0, Relaxed))
    }
}

pub(super) fn key(rows: &[Row]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key("Proverb linear cancellation plan v2");
    for row in rows {
        h.update(&(row.id as u64).to_le_bytes());
        h.update(&(row.e.len() as u64).to_le_bytes());
        for v in row.e.iter().chain([&row.r]) {
            let bytes = v.to_signed_bytes_le();
            h.update(&(bytes.len() as u64).to_le_bytes());
            h.update(&bytes);
        }
    }
    *h.finalize().as_bytes()
}

#[derive(Default)]
pub(super) struct Trace(Vec<[usize; 4]>);

impl Trace {
    pub fn record(&mut self, result: &Row, x: &Row, y: &Row, axis: usize) {
        self.0.push([result.id, x.id, y.id, axis]);
    }

    // Replay only the ancestry used by the certificate builder.
    pub fn encode(mut self, last: &Row) -> Option<Vec<u8>> {
        let mut needed = BTreeSet::from([last.id]);
        self.0.reverse();
        self.0.retain(|&[id, x, y, _]| {
            if !needed.contains(&id) {
                return false;
            }
            needed.extend([x, y]);
            true
        });
        if self.0.is_empty() || self.0.len() > ROWS {
            return None;
        }
        let mut bytes = Vec::with_capacity(self.0.len() * 8);
        for n in self.0.into_iter().rev().flatten() {
            bytes.extend(u16::try_from(n).ok()?.to_le_bytes());
        }
        Some(bytes)
    }
}

pub(super) fn replay(p: &mut Derivation, inputs: &[Row], bytes: &[u8]) -> Option<Row> {
    let start = p.steps.len();
    let result = replay_inner(p, inputs, bytes);
    if result.is_none() {
        p.steps.truncate(start);
    }
    result
}

fn replay_inner(p: &mut Derivation, inputs: &[Row], bytes: &[u8]) -> Option<Row> {
    let (steps, tail) = bytes.as_chunks::<8>();
    if steps.len() > ROWS || !tail.is_empty() {
        return None;
    }
    // Saved numbers label the original graph. The dense IDs returned by
    // combine belong to the new proof and must never index this table.
    let mut derived = BTreeMap::new();
    let mut previous = p.steps.len().checked_sub(1)?;
    for chunk in steps {
        let word = |i: usize| u16::from_le_bytes([chunk[i], chunk[i + 1]]) as usize;
        let (id, x, y, j) = (word(0), word(2), word(4), word(6));
        if id <= previous || p.steps.len() > ROWS {
            return None;
        }
        let get = |i| {
            derived
                .get(&i)
                .or_else(|| inputs.iter().find(|r| r.id == i))
        };
        let (x, y) = (get(x)?, get(y)?);
        let (a, b) = (x.e.get(j)?, y.e.get(j)?);
        if a.is_zero() || b.is_zero() || a.is_positive() == b.is_positive() {
            return None;
        }
        let row = p.combine(x, &b.abs(), y, &a.abs())?;
        derived.insert(id, row);
        previous = id;
    }
    let row = derived.remove(&previous)?;
    contradiction(&row).then_some(row)
}

pub(super) fn contradiction(row: &Row) -> bool {
    row.r.is_negative() && row.e.iter().all(|v| !v.is_negative())
}

#[cfg(test)]
mod tests {
    use super::super::{Step, refute};
    use super::*;
    use std::sync::Mutex;

    // Ignore keys deliberately. Even stale storage cannot substitute
    // yesterday's inequalities for the ones supplied by the checker.
    #[derive(Clone, Default)]
    struct Broken(std::sync::Arc<Mutex<Option<Vec<u8>>>>);

    impl PlanStore for Broken {
        fn read_plan(&self, _: &[u8; 32]) -> Option<Vec<u8>> {
            self.0.lock().unwrap().clone()
        }
        fn write_plan(&self, _: [u8; 32], bytes: Vec<u8>) {
            *self.0.lock().unwrap() = Some(bytes);
        }
    }

    fn problem() -> Vec<Row> {
        // x <= y, y <= z, z < x.
        [([1, -1, 0], 0), ([0, 1, -1], 0), ([-1, 0, 1], -1)]
            .into_iter()
            .enumerate()
            .map(|(id, (e, r))| Row {
                id,
                e: e.into_iter().map(Into::into).collect(),
                r: r.into(),
            })
            .collect()
    }

    fn derivation(rows: &[Row]) -> Derivation {
        Derivation {
            steps: rows
                .iter()
                .map(|r| (r.clone(), Step::Input { largest: 1.into() }))
                .collect(),
        }
    }

    #[test]
    fn replay_uses_the_current_certificate_builder_for_weights_and_cuts() {
        use super::super::{Fact, apps, konst, num, one_case, var};
        let twice = apps(konst("Nat.mul"), [num(2), var("x")]);
        for (lhs, rhs, upper) in [
            (
                apps(konst("Nat.add"), [twice.clone(), var("y")]),
                num(3),
                var("x"),
            ),
            (twice.clone(), num(5), twice),
        ] {
            let facts = vec![
                Fact::Le(lhs, num(5), var("a")),
                Fact::Le(rhs, upper, var("b")),
            ];
            let plans = Plans::new(Broken::default());
            let solve = |store| one_case(facts.clone(), &mut 0, store, true).unwrap();
            let expected = solve(None);
            assert_eq!(solve(Some(&plans)), expected);
            assert_eq!(plans.take_counts(), (0, 1));
            assert_eq!(solve(Some(&plans)), expected);
            assert_eq!(plans.take_counts(), (1, 0));
        }
    }

    #[test]
    fn a_plan_rebuilds_the_same_weights_and_rolls_back_incomplete_work() {
        let storage = Broken::default();
        let plans = Plans::new(storage.clone());
        let solve = |rows: Vec<Row>, cache| {
            let mut p = derivation(&rows);
            let last = refute(&mut p, 3, rows, cache).ok()?;
            p.weights(&last)
        };
        let expected = solve(problem(), None).unwrap();
        assert_eq!(solve(problem(), Some(&plans)).unwrap(), expected);
        assert_eq!(plans.take_counts(), (0, 1));
        let bytes = storage.read_plan(&[0; 32]).unwrap();
        assert_eq!(bytes.len(), 16);
        assert_eq!(solve(problem(), Some(&plans)).unwrap(), expected);
        assert_eq!(plans.take_counts(), (1, 0));

        let mut bad_axis = bytes.clone();
        bad_axis[14] = 255;
        let mut forward = bytes.clone();
        forward[10] = 255;
        for bad in [
            vec![],
            bytes[..8].to_vec(),
            bytes[..15].to_vec(),
            bad_axis,
            forward,
            vec![0; 8 * (ROWS + 1)],
        ] {
            let mut p = derivation(&problem());
            assert!(replay(&mut p, &problem(), &bad).is_none());
            assert_eq!(p.steps.len(), 3);
            storage.write_plan([0; 32], bad);
            assert_eq!(solve(problem(), Some(&plans)).unwrap(), expected);
            assert_eq!(plans.take_counts(), (0, 1));
        }

        let mut changed = problem();
        changed[2].r = 0.into();
        assert_ne!(key(&changed), key(&problem()));
        assert!(solve(changed, Some(&plans)).is_none());
        assert_eq!(plans.take_counts(), (0, 1));
    }
}
