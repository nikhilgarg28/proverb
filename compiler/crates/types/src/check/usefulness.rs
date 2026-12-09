//! Which values a list of patterns leaves unmatched (`ops.match.exhaustive`)
//! and which patterns match nothing the ones before them do not
//! (`ops.match.unreachable`), by one algorithm: a pattern is *useful*
//! after some rows of patterns when some value matches it and none of the
//! rows. A `match` is exhaustive when `_` is not useful after its unguarded
//! arms, and an arm or an alternative is unreachable when it is not useful
//! after the unguarded arms and alternatives before it.
//!
//! The algorithm is Maranget's ("Warnings for pattern matching", 2007),
//! with the constructors of each column split so that each part is wholly
//! inside or wholly outside each pattern of the column: integer ranges
//! into intervals, slice lengths into the lengths written and one length
//! from which on all lengths are alike. It finds, besides whether a
//! pattern is useful, a value that shows it: the witness an error names.
//!
//! Nothing here knows the syntax or the types of the checker: a column's
//! type is an opaque `T`, and [`Shapes`] says what its values are.

/// An integer or a character, in an encoding that keeps the order of its
/// type: unsigned values as they are, signed ones with the sign bit
/// flipped.
pub(crate) type Int = u128;

/// The encoding of a signed value.
pub(crate) fn signed(v: i128) -> Int {
    (v as u128) ^ (1 << 127)
}

/// The value of an encoded signed value.
pub(crate) fn unsigned_to_signed(v: Int) -> i128 {
    (v ^ (1 << 127)) as i128
}

/// What a column's values are.
#[derive(Clone, Debug)]
pub(crate) enum Shape<T> {
    /// one of several variants, each with the types of its fields: an enum,
    /// or `bool` as `true` and `false`. No variant: a type with no values.
    Variants(Vec<Vec<T>>),
    /// one shape with fields: a tuple, a struct, a tuple struct
    Single(Vec<T>),
    /// integers or characters: the values, as disjoint ranges in order
    Ints(Vec<(Int, Int)>),
    /// an array of `len` parts, or a slice (`len` unknown)
    Slice { elem: T, len: Option<usize> },
    /// values compared only as literals (strings, floats), or a type whose
    /// values are not known here: only `_` and bindings cover it
    Opaque,
}

/// The shapes of the types of the columns.
pub(crate) trait Shapes {
    type Ty: Copy;
    fn shape(&mut self, ty: Self::Ty) -> Shape<Self::Ty>;
}

/// A constructor: what a pattern tests at the top of its value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Ctor {
    Variant(usize),
    Single,
    /// the values from `.0` to `.1`, both included
    Range(Int, Int),
    /// `len` parts; with `var`, `len` or more, the first `prefix` and the
    /// last `len - prefix` written
    Slice {
        len: usize,
        var: bool,
        prefix: usize,
    },
    /// a literal of an opaque type, equal to the literals of the same id
    Lit(u32),
}

/// A pattern, as this module reads it.
#[derive(Clone, Debug)]
pub(crate) enum Pat {
    Wild,
    Or(Vec<Pat>),
    Ctor(Ctor, Vec<Pat>),
}

/// A value that shows a pattern useful: `_` stands for any value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Witness {
    Wild,
    Ctor(Ctor, Vec<Witness>),
}

impl Witness {
    /// The witness as a pattern, to find another witness after it.
    pub(crate) fn to_pat(&self) -> Pat {
        match self {
            Witness::Wild => Pat::Wild,
            Witness::Ctor(c, fields) => {
                Pat::Ctor(c.clone(), fields.iter().map(Witness::to_pat).collect())
            }
        }
    }
}

pub(crate) struct Usefulness<'s, S: Shapes> {
    pub shapes: &'s mut S,
}

/// The rows with heads that are alternatives written out, one row per
/// alternative.
fn expand<'p>(rows: &[Vec<&'p Pat>]) -> Vec<Vec<&'p Pat>> {
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        expand_row(row, &mut out);
    }
    out
}

fn expand_row<'p>(row: &[&'p Pat], out: &mut Vec<Vec<&'p Pat>>) {
    match row.first() {
        Some(Pat::Or(alts)) => {
            for alt in alts {
                let mut r = Vec::with_capacity(row.len());
                r.push(alt);
                r.extend_from_slice(&row[1..]);
                expand_row(&r, out);
            }
        }
        _ => out.push(row.to_vec()),
    }
}

/// The number of parts of a constructor's value.
fn arity<T: Copy>(shape: &Shape<T>, c: &Ctor) -> usize {
    match (shape, c) {
        (Shape::Variants(vs), Ctor::Variant(i)) => vs.get(*i).map_or(0, Vec::len),
        (Shape::Single(fs), Ctor::Single) => fs.len(),
        (_, Ctor::Slice { len, .. }) => *len,
        _ => 0,
    }
}

/// The types of a constructor's parts.
fn fields<T: Copy>(shape: &Shape<T>, c: &Ctor) -> Vec<T> {
    match (shape, c) {
        (Shape::Variants(vs), Ctor::Variant(i)) => vs.get(*i).cloned().unwrap_or_default(),
        (Shape::Single(fs), Ctor::Single) => fs.clone(),
        (Shape::Slice { elem, .. }, Ctor::Slice { len, .. }) => vec![*elem; *len],
        _ => Vec::new(),
    }
}

/// Whether a pattern's constructor `head` matches every value of the
/// split constructor `part`, and if so the pattern's parts for those of
/// `part`.
fn covers<'p>(head: &Ctor, args: &'p [Pat], part: &Ctor, wild: &'p Pat) -> Option<Vec<&'p Pat>> {
    match (head, part) {
        (Ctor::Range(lo, hi), Ctor::Range(a, b)) => (lo <= a && b <= hi).then(Vec::new),
        (
            Ctor::Slice {
                len: m, var: false, ..
            },
            Ctor::Slice { len: k, var, .. },
        ) => (!var && m == k).then(|| args.iter().collect()),
        (
            Ctor::Slice {
                len: m,
                var: true,
                prefix,
            },
            Ctor::Slice { len: k, .. },
        ) => (m <= k).then(|| {
            let mut out: Vec<&Pat> = args[..*prefix].iter().collect();
            out.extend(std::iter::repeat_n(wild, k - m));
            out.extend(args[*prefix..].iter());
            out
        }),
        (a, b) => (a == b).then(|| args.iter().collect()),
    }
}

impl<S: Shapes> Usefulness<'_, S> {
    /// Whether `q` is useful after `rows`, all of one width with column
    /// types `tys`: a witness, one value per column, if so.
    pub(crate) fn useful(
        &mut self,
        rows: &[Vec<&Pat>],
        q: &[&Pat],
        tys: &[S::Ty],
    ) -> Option<Vec<Witness>> {
        let Some((&head, rest)) = q.split_first() else {
            return rows.is_empty().then(Vec::new);
        };
        if let Pat::Or(alts) = head {
            return alts.iter().find_map(|alt| {
                let mut q2 = vec![alt];
                q2.extend_from_slice(rest);
                self.useful(rows, &q2, tys)
            });
        }
        let rows = expand(rows);
        let shape = self.shapes.shape(tys[0]);
        let heads: Vec<(&Ctor, &[Pat])> = rows
            .iter()
            .filter_map(|r| match r[0] {
                Pat::Ctor(c, args) => Some((c, args.as_slice())),
                _ => None,
            })
            .collect();
        match head {
            Pat::Ctor(c, args) => {
                for part in split(&shape, &heads, Some(c)) {
                    let wild = Pat::Wild;
                    let Some(parts) = covers(c, args, &part, &wild) else {
                        continue;
                    };
                    let mut q2 = parts;
                    q2.extend_from_slice(rest);
                    if let Some(w) = self.specialized(&rows, &shape, &part, &q2, tys) {
                        return Some(w);
                    }
                }
                None
            }
            _ => {
                let parts = split(&shape, &heads, None);
                let missing: Vec<&Ctor> = parts
                    .iter()
                    .filter(|p| {
                        !heads
                            .iter()
                            .any(|(c, a)| covers(c, a, p, &Pat::Wild).is_some())
                    })
                    .collect();
                let complete = missing.is_empty() && !matches!(shape, Shape::Opaque);
                if complete {
                    for part in &parts {
                        let n = arity(&shape, part);
                        let wild = Pat::Wild;
                        let mut q2: Vec<&Pat> = vec![&wild; n];
                        q2.extend_from_slice(rest);
                        if let Some(w) = self.specialized(&rows, &shape, part, &q2, tys) {
                            return Some(w);
                        }
                    }
                    return None;
                }
                // the rows that match any value here
                let default: Vec<Vec<&Pat>> = rows
                    .iter()
                    .filter(|r| matches!(r[0], Pat::Wild))
                    .map(|r| r[1..].to_vec())
                    .collect();
                let mut w = self.useful(&default, rest, &tys[1..])?;
                let first = match missing.first() {
                    Some(c) if !heads.is_empty() => {
                        let n = arity(&shape, c);
                        Witness::Ctor((*c).clone(), vec![Witness::Wild; n])
                    }
                    _ => Witness::Wild,
                };
                w.insert(0, first);
                Some(w)
            }
        }
    }

    /// `q`, already specialized by `part`, against the rows specialized by
    /// it.
    fn specialized(
        &mut self,
        rows: &[Vec<&Pat>],
        shape: &Shape<S::Ty>,
        part: &Ctor,
        q: &[&Pat],
        tys: &[S::Ty],
    ) -> Option<Vec<Witness>> {
        let n = arity(shape, part);
        let wild = Pat::Wild;
        let mut next = Vec::new();
        for r in rows {
            let parts = match r[0] {
                Pat::Ctor(c, args) => covers(c, args, part, &wild),
                _ => Some(vec![&wild; n]),
            };
            if let Some(mut parts) = parts {
                parts.extend_from_slice(&r[1..]);
                next.push(parts);
            }
        }
        let mut tys2 = fields(shape, part);
        tys2.extend_from_slice(&tys[1..]);
        let mut w = self.useful(&next, q, &tys2)?;
        let rest = w.split_off(n);
        let mut out = vec![Witness::Ctor(part.clone(), w)];
        out.extend(rest);
        Some(out)
    }
}

/// The constructors of a column split so that each is wholly inside or
/// wholly outside each head's: all of them, or only those inside `within`.
fn split<T: Copy>(shape: &Shape<T>, heads: &[(&Ctor, &[Pat])], within: Option<&Ctor>) -> Vec<Ctor> {
    match shape {
        Shape::Variants(vs) => match within {
            Some(c) => vec![c.clone()],
            None => (0..vs.len()).map(Ctor::Variant).collect(),
        },
        Shape::Single(_) => vec![Ctor::Single],
        Shape::Opaque => match within {
            Some(c) => vec![c.clone()],
            None => heads.iter().map(|(c, _)| (*c).clone()).collect(),
        },
        Shape::Ints(domain) => {
            let mut cuts: Vec<Int> = Vec::new();
            for (c, _) in heads.iter().copied().chain(within.map(|c| (c, &[][..]))) {
                if let Ctor::Range(lo, hi) = c {
                    cuts.push(*lo);
                    if let Some(next) = hi.checked_add(1) {
                        cuts.push(next);
                    }
                }
            }
            cuts.sort_unstable();
            cuts.dedup();
            let (from, to) = match within {
                Some(Ctor::Range(lo, hi)) => (*lo, *hi),
                _ => (0, Int::MAX),
            };
            let mut out = Vec::new();
            for &(lo, hi) in domain {
                let (lo, hi) = (lo.max(from), hi.min(to));
                if lo > hi {
                    continue;
                }
                let mut start = lo;
                for &c in cuts.iter().filter(|&&c| c > lo && c <= hi) {
                    out.push(Ctor::Range(start, c - 1));
                    start = c;
                }
                out.push(Ctor::Range(start, hi));
            }
            out
        }
        Shape::Slice { len: Some(n), .. } => {
            let all = Ctor::Slice {
                len: *n,
                var: false,
                prefix: *n,
            };
            match within {
                Some(Ctor::Slice { len, var, .. }) if *len > *n || (!var && len != n) => Vec::new(),
                _ => vec![all],
            }
        }
        Shape::Slice { len: None, .. } => {
            // the lengths written, and one from which on every length is
            // matched by the same rows
            let mut max_fixed = None::<usize>;
            let mut max_var = 0;
            for (c, _) in heads.iter().copied().chain(within.map(|c| (c, &[][..]))) {
                if let Ctor::Slice { len, var, .. } = c {
                    if *var {
                        max_var = max_var.max(*len);
                    } else {
                        max_fixed = Some(max_fixed.map_or(*len, |m: usize| m.max(*len)));
                    }
                }
            }
            let big = max_var.max(max_fixed.map_or(0, |m| m + 1));
            let mut out: Vec<Ctor> = (0..big)
                .map(|k| Ctor::Slice {
                    len: k,
                    var: false,
                    prefix: k,
                })
                .collect();
            out.push(Ctor::Slice {
                len: big,
                var: true,
                prefix: big,
            });
            match within {
                Some(Ctor::Slice {
                    len, var: false, ..
                }) => {
                    out.retain(|c| matches!(c, Ctor::Slice { len: k, var: false, .. } if k == len))
                }
                Some(Ctor::Slice { len, var: true, .. }) => {
                    out.retain(|c| matches!(c, Ctor::Slice { len: k, .. } if k >= len))
                }
                _ => {}
            }
            out
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Column types for the tests: `Bool`, `Opt(inner)`, `U8`, `Pair(a, b)`,
    /// `Slice(elem)`.
    #[derive(Clone, Copy, Debug)]
    enum T {
        Bool,
        U8,
        OptBool,
        Pair,
        SliceBool,
    }

    struct S;
    impl Shapes for S {
        type Ty = T;
        fn shape(&mut self, ty: T) -> Shape<T> {
            match ty {
                T::Bool => Shape::Variants(vec![vec![], vec![]]),
                T::U8 => Shape::Ints(vec![(0, 255)]),
                T::OptBool => Shape::Variants(vec![vec![], vec![T::Bool]]),
                T::Pair => Shape::Single(vec![T::Bool, T::Bool]),
                T::SliceBool => Shape::Slice {
                    elem: T::Bool,
                    len: None,
                },
            }
        }
    }

    fn v(i: usize, args: Vec<Pat>) -> Pat {
        Pat::Ctor(Ctor::Variant(i), args)
    }
    fn r(lo: Int, hi: Int) -> Pat {
        Pat::Ctor(Ctor::Range(lo, hi), vec![])
    }

    fn missing(ty: T, pats: &[Pat]) -> Option<Witness> {
        let rows: Vec<Vec<&Pat>> = pats.iter().map(|p| vec![p]).collect();
        let mut s = S;
        let mut u = Usefulness { shapes: &mut s };
        u.useful(&rows, &[&Pat::Wild], &[ty])
            .map(|mut w| w.remove(0))
    }

    #[test]
    fn variants() {
        assert_eq!(missing(T::Bool, &[v(0, vec![]), v(1, vec![])]), None);
        assert_eq!(
            missing(T::Bool, &[v(0, vec![])]),
            Some(Witness::Ctor(Ctor::Variant(1), vec![]))
        );
        assert_eq!(
            missing(T::OptBool, &[v(0, vec![]), v(1, vec![v(0, vec![])])]),
            Some(Witness::Ctor(
                Ctor::Variant(1),
                vec![Witness::Ctor(Ctor::Variant(1), vec![])]
            ))
        );
        assert_eq!(
            missing(
                T::OptBool,
                &[Pat::Or(vec![v(0, vec![]), v(1, vec![Pat::Wild])])]
            ),
            None
        );
    }

    #[test]
    fn ranges() {
        assert_eq!(missing(T::U8, &[r(0, 127), r(128, 255)]), None);
        assert_eq!(
            missing(T::U8, &[r(0, 127), r(129, 255)]),
            Some(Witness::Ctor(Ctor::Range(128, 128), vec![]))
        );
        assert_eq!(
            missing(T::U8, &[r(5, 5)]),
            Some(Witness::Ctor(Ctor::Range(0, 4), vec![]))
        );
    }

    #[test]
    fn pairs() {
        let p = |a, b| Pat::Ctor(Ctor::Single, vec![v(a, vec![]), v(b, vec![])]);
        assert_eq!(
            missing(T::Pair, &[p(0, 0), p(0, 1), p(1, 0), p(1, 1)]),
            None
        );
        assert_eq!(
            missing(T::Pair, &[p(0, 0), p(0, 1), p(1, 0)]),
            Some(Witness::Ctor(
                Ctor::Single,
                vec![
                    Witness::Ctor(Ctor::Variant(1), vec![]),
                    Witness::Ctor(Ctor::Variant(1), vec![])
                ]
            ))
        );
    }

    #[test]
    fn slices() {
        let fixed = |n: usize| {
            Pat::Ctor(
                Ctor::Slice {
                    len: n,
                    var: false,
                    prefix: n,
                },
                vec![Pat::Wild; n],
            )
        };
        let var = |p: usize, s: usize| {
            Pat::Ctor(
                Ctor::Slice {
                    len: p + s,
                    var: true,
                    prefix: p,
                },
                vec![Pat::Wild; p + s],
            )
        };
        assert_eq!(missing(T::SliceBool, &[fixed(0), var(1, 0)]), None);
        assert_eq!(
            missing(T::SliceBool, &[fixed(0), fixed(1), var(1, 1)]),
            None
        );
        assert_eq!(
            missing(T::SliceBool, &[fixed(0), var(1, 1)]),
            Some(Witness::Ctor(
                Ctor::Slice {
                    len: 1,
                    var: false,
                    prefix: 1
                },
                vec![Witness::Wild]
            ))
        );
        // `[x, ..]` after `[]` and `[_, ..]` matches nothing new
        let rows: Vec<Pat> = vec![fixed(0), var(1, 0)];
        let rows: Vec<Vec<&Pat>> = rows.iter().map(|p| vec![p]).collect();
        let mut s = S;
        let mut u = Usefulness { shapes: &mut s };
        assert_eq!(u.useful(&rows, &[&var(1, 0)], &[T::SliceBool]), None);
        assert!(
            u.useful(&rows[..1], &[&fixed(2)], &[T::SliceBool])
                .is_some()
        );
    }
}
