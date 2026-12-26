//! Run the generated resolver on the intervals collected from each parsed file.
//! The compiler supplies the expected token, and sometimes the namespace.
#![forbid(unsafe_code)]

use super::{Binding, Space, fits};
use std::collections::HashMap;

#[allow(dead_code)]
mod generated {
    include!("lookup.rs");

    pub(super) fn run(
        rows: &[(usize, usize, usize, usize)],
        uses: &[usize],
        queries: &[usize],
    ) -> Vec<usize> {
        let decls: Vec<_> = rows.iter().map(|r| r.1).collect();
        let starts: Vec<_> = rows.iter().map(|r| r.0).collect();
        let stops: Vec<_> = rows.iter().map(|r| r.2).collect();
        let keys: Vec<_> = rows.iter().map(|r| r.3).collect();
        let mut out = vec![usize::MAX; uses.len()];
        resolve_all(&decls, &starts, &stops, &keys, uses, queries, &mut out);
        out
    }
}

#[derive(Default)]
pub struct Replay<'a> {
    names: HashMap<&'a str, usize>,
    rows: Vec<(usize, usize, usize, usize)>,
    uses: Vec<usize>,
    queries: Vec<usize>,
    expected: Vec<usize>,
}

impl<'a> Replay<'a> {
    fn key(&mut self, name: &'a str, want: Option<Space>) -> usize {
        let next = self.names.len();
        let id = *self.names.entry(name).or_insert(next);
        3 * id
            + match want {
                Some(Space::Type) => 0,
                Some(Space::Value) => 1,
                None => 2,
                _ => unreachable!(),
            }
    }

    pub fn bind(&mut self, text: &'a str, b: &Binding) {
        if b.import {
            return;
        }
        for want in [Some(Space::Type), Some(Space::Value), None] {
            if fits(b, want) {
                let key = self.key(text, want);
                for &(start, stop) in &b.at {
                    self.rows
                        .push((start as usize, b.decl as usize, stop as usize, key));
                }
            }
        }
    }

    pub fn query(&mut self, text: &'a str, want: Option<Space>, at: u32, decl: Option<u32>) {
        let key = self.key(text, want);
        self.uses.push(at as usize);
        self.queries.push(key);
        self.expected.push(decl.map_or(0, |d| d as usize + 1));
    }

    pub fn check(mut self, path: &str, wrong: &mut Vec<String>) -> usize {
        // For equal starts the comparison tool prefers the later token.
        self.rows.sort_unstable();
        let out = generated::run(&self.rows, &self.uses, &self.queries);
        for (i, result) in out.iter().enumerate() {
            if *result != self.expected[i] {
                wrong.push(format!(
                    "{path} at token {}: compiler slot {}, generated lookup {}",
                    self.uses[i], self.expected[i], result
                ));
            }
        }
        out.len()
    }
}

#[test]
fn crossing_intervals() {
    // Same key. The first two stretches cross, and the short third stretch
    // shadows both before the second becomes visible again.
    let rows = [(0, 7, 5, 1), (2, 0, 8, 1), (3, 2, 4, 1), (3, 6, 6, 2)];
    assert_eq!(
        generated::run(&rows, &[8, 5, 4, 3, 3, 2, 1], &[1, 1, 1, 2, 1, 1, 1]),
        [0, 1, 1, 7, 3, 1, 8]
    );
    assert_eq!(generated::run(&[], &[0], &[1]), [0]);
    assert!(generated::run(&rows, &[], &[]).is_empty());
}
