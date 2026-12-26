//! Normal forms of Sort levels (core.kernel.level). Numbers are immediate.
//! A symbolic level refers to a store list [least, parameter, offset, ...].
//! Each parameter ranges over positive Sort levels. Its largest offset is
//! enough, and a lower bound implied by any parameter is redundant.
use super::{List, Store};

pub const OPEN: u32 = 1 << 27;
// The portable form expands offsets to nested successors and the
// parameter list to nested maxima. A damaged word must not expand to
// millions of constructors when either reader unfolds a term.
const MAX_DEPTH: u32 = 1024;
const OVERFLOW: &str = "universe level overflow";

#[derive(Default)]
struct Normal {
    least: u32,
    parts: Vec<(u32, u32)>,
}

impl Normal {
    fn include(&mut self, st: &Store, u: u32, add: u32) -> Result<(), String> {
        let plus = |n: u32| n.checked_add(add).filter(|&x| x < OPEN).ok_or(OVERFLOW);
        if u < OPEN {
            self.least = self.least.max(plus(u)?);
        } else {
            let words = st.level_parts(u).ok_or("invalid symbolic level")?;
            self.least = self.least.max(plus(words[0])?);
            for pair in words[1..].as_chunks::<2>().0.iter() {
                self.parts.push((pair[0], plus(pair[1])?));
            }
        }
        Ok(())
    }

    fn intern(mut self, st: &mut Store) -> Result<u32, String> {
        if self.parts.is_empty() {
            return Ok(self.least);
        }
        self.parts.sort_unstable();
        let mut words = vec![self.least];
        for (p, offset) in self.parts {
            if offset + 1 >= words[0] {
                words[0] = 0;
            }
            if words.len() > 1 && words[words.len() - 2] == p {
                *words.last_mut().unwrap() = offset;
            } else {
                words.extend([p, offset]);
            }
        }
        if !valid_depth(&words) {
            return Err(OVERFLOW.into());
        }
        let id = st.list(&words).0;
        if id >= OPEN {
            return Err(OVERFLOW.into());
        }
        Ok(OPEN + id)
    }
}

fn valid_depth(words: &[u32]) -> bool {
    let n = (words.len() / 2) as u32;
    n <= MAX_DEPTH
        && words[2..]
            .iter()
            .step_by(2)
            .all(|&offset| offset <= MAX_DEPTH - n)
}

impl Store {
    /// A list used as a level must have the unique normal form. Lists
    /// also hold other data, so validate at the point of use.
    pub fn level_parts(&self, u: u32) -> Option<&[u32]> {
        let i = u.checked_sub(OPEN)?;
        if i >= self.counts().lists || i >= OPEN {
            return None;
        }
        let w = self.items(List(i));
        if w.len() < 3 || w.len() % 2 == 0 || w[0] >= OPEN || !valid_depth(w) {
            return None;
        }
        let mut prev = None;
        for p in w[1..].as_chunks::<2>().0.iter() {
            if prev.is_some_and(|n| n >= p[0])
                || p[0] == u32::MAX
                || (w[0] != 0 && w[0] <= p[1] + 1)
            {
                return None;
            }
            prev = Some(p[0]);
        }
        Some(w)
    }

    pub fn level_param(&mut self, index: u32) -> Result<u32, String> {
        if index == u32::MAX {
            return Err(OVERFLOW.into());
        }
        Normal {
            least: 0,
            parts: vec![(index, 0)],
        }
        .intern(self)
    }

    pub fn level_max(&mut self, u: u32, v: u32) -> Result<u32, String> {
        if u.max(v) < OPEN {
            return Ok(u.max(v));
        }
        let mut n = Normal::default();
        n.include(self, u, 0)?;
        n.include(self, v, 0)?;
        n.intern(self)
    }

    pub fn level_succ(&mut self, u: u32) -> Result<u32, String> {
        if u < OPEN - 1 {
            return Ok(u + 1);
        }
        let mut n = Normal::default();
        n.include(self, u, 1)?;
        n.intern(self)
    }

    pub fn level_le(&self, u: u32, v: u32) -> bool {
        if u == v || u == 0 {
            return true;
        }
        if v < OPEN {
            return u <= v;
        }
        let Some(b) = self.level_parts(v) else {
            return false;
        };
        let bound = |n| b[0] >= n || b[2..].iter().step_by(2).any(|&k| k + 1 >= n);
        if u < OPEN {
            return bound(u);
        }
        let Some(a) = self.level_parts(u) else {
            return false;
        };
        bound(a[0])
            && a[1..].as_chunks::<2>().0.iter().all(|x| {
                b[1..]
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .any(|y| x[0] == y[0] && x[1] <= y[1])
            })
    }

    pub fn level_at(&mut self, u: u32, args: List) -> Result<u32, String> {
        if u < OPEN {
            return Ok(u);
        }
        let w = self.level_parts(u).ok_or("invalid symbolic level")?;
        let mut n = Normal {
            least: w[0],
            parts: vec![],
        };
        for pair in w[1..].as_chunks::<2>().0.iter() {
            let arg = *self
                .items(args)
                .get(pair[0] as usize)
                .ok_or("undeclared level parameter")?;
            n.include(self, arg, pair[1])?;
        }
        n.intern(self)
    }

    pub fn level_arity(&self, u: u32) -> u32 {
        if u < OPEN {
            return 0;
        }
        self.level_parts(u).map_or(u32::MAX, |w| w[w.len() - 2] + 1)
    }

    pub(super) fn valid_levels(&self, l: List) -> bool {
        self.items(l)
            .iter()
            .all(|&u| u < OPEN || (u - OPEN < l.0 && self.level_parts(u).is_some()))
    }
}
