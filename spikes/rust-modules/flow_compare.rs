//! `flow.rs` as it was, against the one generated from `flow.prvb`, on
//! pseudo-random inputs.
use crate::{Pattern, flow, flow_before};

struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % n
    }

    fn pattern(&mut self, depth: usize) -> Pattern {
        if depth == 0 || self.below(2) == 0 {
            return Pattern::Variable(self.below(6));
        }
        let args = (0..self.below(3)).map(|_| self.pattern(depth - 1)).collect();
        Pattern::Constructor(["A", "B"][self.below(2)].into(), args)
    }
}

#[test]
fn queries_have_the_same_edges() {
    let mut r = Random(7);
    let mut seen = [0; 3];
    for _ in 0..20_000 {
        let n = r.below(4);
        let actual: Vec<_> = (0..n).map(|_| r.pattern(3)).collect();
        let formal: Vec<_> = (0..r.below(4)).map(|_| r.pattern(3)).collect();
        let (callers, callees, unknown) = (r.below(4), r.below(4), r.below(4) == 0);
        let old = flow_before::Query {
            actual: actual.clone(),
            formal: formal.clone(),
            callers,
            callees,
            unknown,
        };
        let new = flow::Query { actual, formal, callers, callees, unknown }.solve();
        assert_eq!(old.solve(), new);
        seen[0] += usize::from(new.is_empty());
        seen[1] += new.iter().filter(|e| e.2).count();
        seen[2] += new.iter().filter(|e| !e.2).count();
    }
    assert!(seen.iter().all(|&n| n > 500), "{seen:?}");
}

#[test]
fn graphs_have_the_same_growing_edges() {
    let mut r = Random(11);
    let mut found = 0;
    for _ in 0..20_000 {
        let n = 1 + r.below(8);
        let flows: Vec<_> = (0..r.below(12))
            .map(|_| (r.below(n), r.below(n), r.below(3) == 0))
            .collect();
        let new = flow::growing_edges(n, &flows);
        assert_eq!(flow_before::growing_edges(n, &flows), new);
        found += new.1.len();
    }
    assert!(found > 1000, "{found}");
}
