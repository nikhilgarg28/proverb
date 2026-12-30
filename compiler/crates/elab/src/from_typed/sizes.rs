//! The size of a value of a logical type, or of the snapshot of a run-time
//! one (`types.logical.size`, `types.snapshot.size`), as definitions made
//! from the type's recursor.
//!
//! A value's size is one more than the sizes of its fields. For a type `T`
//! the definitions are `T.measure_by`, over the type's parameters, a function
//! to `Nat` for each type it stores, and the value, and for each constructor
//! `C` the equation `C.measure_eq`, over the parameters, the functions and the
//! fields. A run-time struct has `T.measure_eq` too, which takes the value and
//! reads the fields from it.
//!
//! The recursor of a type that is nested in others gives a size to those
//! too, by hypotheses, and the equation is to speak of their own `measure_by`.
//! So for each nested type there is `T.size#k`, what the recursor gives, and
//! `T.size_same#k`, which proves it is that type's own size.
//!
//! Types declared together share their recursion (`types.group.size`). Those
//! that take the same size functions are given their sizes by the same cases,
//! so the kernel sees that one's size of a field is the other's own. A member
//! that takes fewer functions is to the others what a nested type is.
//!
//! Nothing here is trusted: the proof kernel checks each definition.

use super::term::split_last;
use proverb_core::chapter13::snaps::{bounds, close, definition, domains};
use proverb_core::chapter13::terms::{Terms, TmId as Tm, View, instantiate, map_free, mk, shift};
use proverb_core::proof_kernel::Definition;
use proverb_store::terms::Store;

/// Which parameters of an inductive type are types whose values it stores,
/// each of which has a size function: none for a type that has no size.
pub(super) type Stored<'a> = &'a dyn Fn(&str) -> Option<Vec<bool>>;

/// How the names of a size and of an equation of one end.
const BY: &str = ".measure_by";
const EQUATION: &str = ".measure_eq";

/// The kernel's name of the size of the type `t`.
pub(super) fn by_name(t: &str) -> String {
    format!("{t}{BY}")
}

/// The kernel's name of the equation at the constructor `c`.
pub(super) fn equation_name(c: &str) -> String {
    format!("{c}{EQUATION}")
}

/// A constructor's case in a recursor, over the parameters and its fields.
struct Case {
    /// Which of the block's types it makes.
    of: usize,
    /// Each field's type, under the fields before it.
    fields: Vec<Tm>,
    /// For each field, the type of the block it has, where the recursor
    /// gives a hypothesis for it.
    hypotheses: Vec<Option<usize>>,
    /// The value it makes, under the fields.
    made: Tm,
}

/// What a recursor's type says of its block: the type and those it is
/// nested in, each over the parameters, and their constructors.
struct Block {
    params: Vec<Tm>,
    types: Vec<Tm>,
    cases: Vec<Case>,
}

/// `t`, under `inner` binders of its own, taken out of the `by` binders
/// around those.
fn lift(st: &mut Store, t: Tm, by: u32, inner: u32) -> Option<Tm> {
    let mut named = false;
    let out = map_free(st, t, inner, &mut |st, j, d| {
        named |= j < by;
        mk::bound(st, j.saturating_sub(by) + d)
    });
    (!named).then_some(out)
}

impl Block {
    /// Reads the type `rec` of the recursor of a type with `n` parameters.
    fn read(st: &mut Store, rec: Tm, n: usize) -> Option<Block> {
        let (all, _) = domains(st, rec);
        let params = all.get(..n)?.to_vec();
        let mut types = vec![];
        for (k, &t) in all[n..].iter().enumerate() {
            let (major, end) = domains(st, t);
            let ([major], View::Sort { .. }) = (&major[..], st.tm_view(end)) else {
                break;
            };
            types.push(lift(st, *major, k as u32, 0)?);
        }
        let mut cases = vec![];
        for (j, &t) in all[n + types.len()..].iter().enumerate() {
            let before = types.len() + j;
            let (binders, end) = domains(st, t);
            // which motive a hypothesis or the result is of, under `depth`
            // binders of the case, and what it is applied to
            let motive = |st: &Store, t: Tm, depth: usize| {
                let (f, args) = mk::spine(st, t);
                let ([a], View::Bound { i }) = (&args[..], st.tm_view(f)) else {
                    return None;
                };
                let k = (before + depth).checked_sub(1 + i as usize)?;
                (k < types.len()).then_some((k, *a))
            };
            // past the cases comes the value, which is of no motive
            let Some((of, made)) = motive(st, end, binders.len()) else {
                break;
            };
            let count = (binders.iter().enumerate())
                .take_while(|(i, t)| motive(st, **t, *i).is_none())
                .count();
            let mut hypotheses = vec![None; count];
            for (i, &t) in binders.iter().enumerate().skip(count) {
                let (k, a) = motive(st, t, i)?;
                let View::Bound { i: field } = st.tm_view(a) else {
                    return None;
                };
                hypotheses[i.checked_sub(1 + field as usize)?] = Some(k);
            }
            let fields = (binders[..count].iter().enumerate())
                .map(|(i, &t)| lift(st, t, before as u32, i as u32))
                .collect::<Option<_>>()?;
            let made = lift(st, made, (binders.len() - count) as u32, 0)?;
            cases.push(Case {
                of,
                fields,
                hypotheses,
                made: lift(st, made, before as u32, count as u32)?,
            });
        }
        Some(Block {
            params,
            types,
            cases,
        })
    }
}

/// Writes sizes under the parameters and size functions of one type.
struct Sizes<'a> {
    stored: Stored<'a>,
    /// How many parameters there are, and which has which size function.
    params: u32,
    functions: Vec<Option<u32>>,
    count: u32,
}

impl Sizes<'_> {
    /// The parameters and the size functions, `depth` binders in from them.
    fn scope(&self, st: &mut Store, depth: u32) -> Vec<Tm> {
        bounds(st, self.params + self.count, depth)
    }

    /// `t`, over the parameters and `inner` binders, over the size functions
    /// too and moved in by `by` binders outside `inner`.
    fn under(&self, st: &mut Store, t: Tm, by: u32, inner: u32) -> Tm {
        let by = self.count + by;
        map_free(st, t, inner, &mut |st, j, d| mk::bound(st, j + by + d))
    }

    /// The size of `x`, of the type `t`, `depth` binders in from the size
    /// functions.
    fn of(&self, st: &mut Store, t: Tm, x: Tm, depth: u32) -> Tm {
        let (head, args) = mk::spine(st, t);
        match st.tm_view(head) {
            View::Bound { i } if args.is_empty() => {
                let p = (self.params + self.count + depth).checked_sub(1 + i);
                let f = p.and_then(|p| *self.functions.get(p as usize)?);
                if let Some(f) = f {
                    let f = mk::bound(st, depth + self.count - 1 - f);
                    return mk::app(st, f, x);
                }
            }
            View::Const { name, levels } if st.name(name) == "PSigma" => {
                let levels = st.items(levels).to_vec();
                if let ([a, family], View::Lam { body, .. }) =
                    (&args[..], st.tm_view(args[args.len() - 1]))
                {
                    let [first, second] = ["PSigma.fst", "PSigma.snd"].map(|get| {
                        let get = mk::c(st, get, &levels);
                        mk::apps(st, get, [*a, *family, x])
                    });
                    let b = instantiate(st, body, first);
                    let parts = [self.of(st, *a, first, depth), self.of(st, b, second, depth)];
                    return sum(st, &parts);
                }
            }
            // the size of a type takes the type's levels
            View::Const { name, levels } => {
                let name = st.name(name).to_string();
                let levels = st.items(levels).to_vec();
                if let Some(functions) = self.functions_at(st, &name, &args, depth) {
                    let by = mk::c(st, &by_name(&name), &levels);
                    let all = args.into_iter().chain(functions).chain([x]);
                    return mk::apps(st, by, all);
                }
            }
            _ => {}
        }
        mk::nat(st, 0)
    }

    /// Whether a value of `t`, a type of a block, has a size of its own.
    fn sized(&self, st: &Store, t: Tm) -> bool {
        let (head, _) = mk::spine(st, t);
        mk::as_const(st, head).is_some_and(|c| c == "PSigma" || (self.stored)(c).is_some())
    }

    /// The size functions that the type `name` takes at `args`; none for a
    /// type without a size.
    fn functions_at(&self, st: &mut Store, name: &str, args: &[Tm], depth: u32) -> Option<Vec<Tm>> {
        let stored = (self.stored)(name)?;
        (stored.len() == args.len()).then_some(())?;
        let types = args.iter().zip(stored).filter(|(_, s)| *s);
        Some(types.map(|(t, _)| self.function(st, *t, depth)).collect())
    }

    /// The size of the values of the type `t`, as a function.
    fn function(&self, st: &mut Store, t: Tm, depth: u32) -> Tm {
        let inner = shift(st, t, 1);
        let x = mk::bound(st, 0);
        let body = self.of(st, inner, x, depth + 1);
        // `fun x => f x` is `f`
        if let Some((f, a)) = split_last(st, body)
            && a == x
            && let Some(f) = lift(st, f, 1, 0)
        {
            return f;
        }
        mk::lam(st, t, body)
    }
}

/// The levels of the constant `head`.
fn levels_of(st: &Store, head: Tm) -> Vec<u32> {
    match st.tm_view(head) {
        View::Const { levels, .. } => st.items(levels).to_vec(),
        _ => vec![],
    }
}

/// The sum of `parts`, without those that are 0.
fn sum(st: &mut Store, parts: &[Tm]) -> Tm {
    let add = mk::c(st, "Nat.add", &[]);
    let zero = mk::nat(st, 0);
    let all = parts.iter().copied().filter(|p| *p != zero).rev();
    let all = all.reduce(|rest, p| mk::apps(st, add, [p, rest]));
    all.unwrap_or_else(|| mk::nat(st, 0))
}

fn nat(st: &mut Store) -> Tm {
    mk::c(st, "Nat", &[])
}

fn equal(st: &mut Store, a: Tm, b: Tm) -> Tm {
    let (eq, nat) = (mk::c(st, "Eq", &[1]), nat(st));
    mk::apps(st, eq, [nat, a, b])
}

fn refl(st: &mut Store, a: Tm) -> Tm {
    let (refl, nat) = (mk::c(st, "Eq.refl", &[1]), nat(st));
    mk::apps(st, refl, [nat, a])
}

/// `p`, a proof of `claim from`, as one of `claim to` by `h: from === to`.
fn along(
    st: &mut Store,
    from: Tm,
    to: Tm,
    h: Tm,
    p: Tm,
    claim: &mut dyn FnMut(&mut Store, Tm) -> Tm,
) -> Tm {
    let n = nat(st);
    // under the end; the proof that it is equal is not named
    let end = mk::bound(st, 0);
    let inside = claim(st, end);
    let from_in = shift(st, from, 1);
    let is = equal(st, from_in, end);
    let inside = shift(st, inside, 1);
    let motive = mk::lam(st, is, inside);
    let motive = mk::lam(st, n, motive);
    let rec = mk::c(st, "Eq.rec", &[0, 1]);
    mk::apps(st, rec, [n, from, motive, p, to, h])
}

/// A type to define sizes for, with the definitions that read a run-time
/// struct's fields; none for any other type.
pub(super) struct Member {
    /// The kernel's name of the type.
    pub name: String,
    pub fields: Option<Vec<String>>,
}

/// The definitions of the sizes of `group`, the types declared together in
/// their order or one alone, from the type of the first one's recursor at a
/// universe, in the order they are admitted in. Those of the types they are
/// nested in come first. All take the `level_params` level parameters of the
/// types.
pub(super) fn definitions(
    st: &mut Store,
    group: &[Member],
    stored: Stored<'_>,
    level_params: u32,
    recursor: impl FnOnce(&mut Store, u32) -> Result<Tm, String>,
) -> Result<Vec<Definition>, String> {
    let own = (group.iter())
        .map(|m| stored(&m.name).ok_or("a type without a size"))
        .collect::<Result<Vec<_>, _>>()?;
    let rec = recursor(st, 1)?;
    let block = Block::read(st, rec, own[0].len()).ok_or("a recursor of another form")?;
    // a member's size is made of those of members with no other functions
    // than its own, so the fewest come first
    let mut classes = own.clone();
    classes.sort_by_key(|stored| (stored.iter().filter(|s| **s).count(), stored.clone()));
    classes.dedup();
    let mut out = vec![];
    for class in &classes {
        let made = Made::new(st, group, stored, &own, class, &block, level_params);
        let types = 0..block.types.len();
        for k in types.clone().filter(|&k| made.needed[k]) {
            out.push(made.size(st, k));
        }
        for k in types.filter(|&k| made.needed[k] && !made.shares[k]) {
            out.push(made.same(st, k));
        }
        for case in block.cases.iter().filter(|c| made.shares[c.of]) {
            out.push(made.equation(st, case));
        }
        for (k, m) in group.iter().enumerate().filter(|(k, _)| made.shares[*k]) {
            if let Some(fields) = &m.fields {
                out.push(made.by_value(st, k, fields)?);
            }
        }
    }
    Ok(out)
}

/// The definitions of the types of a group that take the same functions.
struct Made<'a> {
    group: &'a [Member],
    sizes: Sizes<'a>,
    block: &'a Block,
    /// The parameters' types, and then the size functions', each under those
    /// before it.
    scope: Vec<Tm>,
    /// Which types of the block these definitions are of: what the recursor
    /// gives one is the type's own size.
    shares: Vec<bool>,
    /// Which types of the block have a size.
    sized: Vec<bool>,
    /// Which of those the sizes of these types are made of, themselves
    /// included.
    needed: Vec<bool>,
    /// The types' level parameters, which each definition takes too.
    levels: Vec<u32>,
}

/// What a definition by cases gives for one case, whose arguments are bound,
/// from the recursion's answer for each argument that has one.
type Minor<'a> = dyn Fn(&mut Store, &Case, &Within, &[Option<Tm>]) -> Tm + 'a;

/// A constructor's case at a place in a definition.
struct Within {
    /// The types of the fields, and the fields.
    types: Vec<Tm>,
    fields: Vec<Tm>,
    /// How far in from the size functions the fields and what follows them
    /// are.
    depth: u32,
}

impl<'a> Made<'a> {
    /// `own` says for each of the group what it stores, and `class` which of
    /// them these definitions are of.
    fn new(
        st: &mut Store,
        group: &'a [Member],
        stored: Stored<'a>,
        own: &[Vec<bool>],
        class: &[bool],
        block: &'a Block,
        level_params: u32,
    ) -> Self {
        let (mut functions, mut count) = (vec![], 0);
        let mut scope = block.params.clone();
        let n = class.len() as u32;
        for (p, &stores) in class.iter().enumerate() {
            functions.push(stores.then_some(count));
            if stores {
                // the parameter, under those after it and the functions
                let a = mk::bound(st, n - 1 - p as u32 + count);
                let nat = nat(st);
                scope.push(mk::pi(st, a, nat));
                count += 1;
            }
        }
        let sizes = Sizes {
            stored,
            params: n,
            functions,
            count,
        };
        let sized: Vec<bool> = block.types.iter().map(|&t| sizes.sized(st, t)).collect();
        let shares: Vec<bool> = (0..sized.len())
            .map(|k| own.get(k).is_some_and(|o| o == class))
            .collect();
        let mut needed = shares.clone();
        let mut left: Vec<usize> = (0..needed.len()).filter(|&k| needed[k]).collect();
        while let Some(k) = left.pop() {
            for &j in (block.cases.iter().filter(|c| c.of == k))
                .flat_map(|c| c.hypotheses.iter().flatten())
            {
                if sized[j] && !needed[j] {
                    needed[j] = true;
                    left.push(j);
                }
            }
        }
        let levels = (0..level_params)
            .map(|i| st.level_param(i).expect("a declared level parameter"))
            .collect();
        Made {
            group,
            sizes,
            block,
            scope,
            shares,
            sized,
            needed,
            levels,
        }
    }

    /// The type these definitions are named for where they are of no other.
    fn first(&self) -> &str {
        let k = self.shares.iter().position(|s| *s);
        &self.group[k.expect("a class of the group")].name
    }

    /// What the recursor gives the type `k` of the block.
    fn size_name(&self, k: usize) -> String {
        match self.shares[k] {
            true => by_name(&self.group[k].name),
            false => format!("{}.size#{k}", self.first()),
        }
    }

    /// The type's constant or definition `name`, at its own levels.
    fn constant(&self, st: &mut Store, name: &str) -> Tm {
        mk::c(st, name, &self.levels)
    }

    fn define(&self, st: &Store, name: String, r#type: Tm, value: Tm) -> Definition {
        definition(st, self.levels.len() as u32, name, r#type, value)
    }

    /// `case`, whose fields are under `at` binders in from the size functions
    /// and which has `after` more binders after them.
    fn within(&self, st: &mut Store, case: &Case, at: u32, after: u32) -> Within {
        let m = case.fields.len() as u32;
        let types = (case.fields.iter().enumerate())
            .map(|(r, &t)| {
                let t = self.sizes.under(st, t, at, r as u32);
                shift(st, t, m - r as u32 + after)
            })
            .collect();
        Within {
            types,
            fields: bounds(st, m, after),
            depth: at + m + after,
        }
    }

    /// The size the block's recursor gives `x`, of the type `k` of the block.
    fn by_block(&self, st: &mut Store, k: usize, x: Tm, depth: u32) -> Tm {
        let by = self.constant(st, &self.size_name(k));
        let scope = self.sizes.scope(st, depth);
        mk::apps(st, by, scope.into_iter().chain([x]))
    }

    /// The size of a value of the case's constructor from the sizes of its
    /// fields: one more than their sum, and of a pair the sum.
    fn whole(&self, st: &mut Store, case: &Case, parts: &[Tm]) -> Tm {
        let of = sum(st, parts);
        if self.is_pair(st, case.of) {
            return of;
        }
        let (add, one) = (mk::c(st, "Nat.add", &[]), mk::nat(st, 1));
        if of == mk::nat(st, 0) {
            return one;
        }
        mk::apps(st, add, [one, of])
    }

    fn is_pair(&self, st: &Store, k: usize) -> bool {
        let (head, _) = mk::spine(st, self.block.types[k]);
        mk::as_const(st, head) == Some("PSigma")
    }

    /// `body` over the parameters, the size functions and `rest`.
    fn over(&self, st: &mut Store, mk: fn(&mut Store, Tm, Tm) -> Tm, rest: &[Tm], body: Tm) -> Tm {
        let body = close(st, mk, rest, body);
        close(st, mk, &self.scope, body)
    }

    /// The recursor of the type `k` of the block into `Sort u` at a value,
    /// the one binder in from the size functions. `motive` is under the
    /// value it is of. `minor` writes a case under its fields and
    /// hypotheses.
    fn recursor(
        &self,
        st: &mut Store,
        k: usize,
        u: u32,
        motive: &dyn Fn(&mut Store, usize, Tm, u32) -> Tm,
        minor: &Minor<'_>,
    ) -> Tm {
        let rec = match k.checked_sub(self.group.len()) {
            None => format!("{}.rec", self.group[k].name),
            Some(nested) => format!("{}.rec_{}", self.group[0].name, nested + 1),
        };
        let mut args = bounds(st, self.sizes.params, self.sizes.count + 1);
        for (j, &t) in self.block.types.iter().enumerate() {
            let t = self.sizes.under(st, t, 1, 0);
            let x = mk::bound(st, 0);
            let body = motive(st, j, x, 2);
            args.push(mk::lam(st, t, body));
        }
        for case in &self.block.cases {
            let m = case.fields.len() as u32;
            let given: Vec<(usize, usize)> = (case.hypotheses.iter().enumerate())
                .filter_map(|(r, k)| Some((r, (*k)?)))
                .collect();
            let h = given.len() as u32;
            let mut hypotheses = vec![None; case.fields.len()];
            for (q, &(r, _)) in given.iter().enumerate() {
                hypotheses[r] = Some(mk::bound(st, h - 1 - q as u32));
            }
            let within = self.within(st, case, 1, h);
            let mut body = minor(st, case, &within, &hypotheses);
            for (q, &(r, j)) in given.iter().enumerate().rev() {
                let q = q as u32;
                let field = mk::bound(st, m - 1 - r as u32 + q);
                let holds = motive(st, j, field, 1 + m + q);
                body = mk::lam(st, holds, body);
            }
            let fields: Vec<Tm> = (case.fields.iter().enumerate())
                .map(|(r, &t)| self.sizes.under(st, t, 1, r as u32))
                .collect();
            args.push(close(st, mk::lam, &fields, body));
        }
        args.push(mk::bound(st, 0));
        let levels: Vec<u32> = self.levels.iter().copied().chain([u]).collect();
        let rec = mk::c(st, &rec, &levels);
        mk::apps(st, rec, args)
    }

    /// `T.measure_by`, and for a nested type what the recursor gives it.
    fn size(&self, st: &mut Store, k: usize) -> Definition {
        let value = self.recursor(st, k, 1, &|st, _, _, _| nat(st), &|st, case, at, given| {
            if !self.needed[case.of] {
                return mk::nat(st, 0);
            }
            let parts: Vec<Tm> = (0..at.fields.len())
                .map(|r| match (case.hypotheses[r], given[r]) {
                    (Some(k), Some(h)) if self.sized[k] => h,
                    _ => self.sizes.of(st, at.types[r], at.fields[r], at.depth),
                })
                .collect();
            self.whole(st, case, &parts)
        });
        let x = self.sizes.under(st, self.block.types[k], 0, 0);
        let to = nat(st);
        let r#type = self.over(st, mk::pi, &[x], to);
        let value = self.over(st, mk::lam, &[x], value);
        self.define(st, self.size_name(k), r#type, value)
    }

    fn same_name(&self, k: usize) -> String {
        format!("{}.size_same#{k}", self.first())
    }

    /// Whether that the recursor gives a value of the type `k` the size it has
    /// by its own type is to be proved: not for the types themselves.
    fn differs(&self, k: usize) -> bool {
        self.needed[k] && !self.shares[k]
    }

    /// That what the recursor gives a value `x` of the type `k` is the size it
    /// has by its own type, where the two differ.
    fn agrees(&self, st: &mut Store, k: usize, x: Tm, depth: u32) -> Tm {
        if !self.differs(k) {
            return mk::c(st, "True", &[]);
        }
        let by_block = self.by_block(st, k, x, depth);
        let t = self.sizes.under(st, self.block.types[k], depth, 0);
        let own = self.sizes.of(st, t, x, depth);
        equal(st, by_block, own)
    }

    /// The proof of [`Self::agrees`] for the type `k`, by induction on the
    /// whole block.
    fn same(&self, st: &mut Store, k: usize) -> Definition {
        let motive = |st: &mut Store, j: usize, x: Tm, depth: u32| self.agrees(st, j, x, depth);
        let value = self.recursor(st, k, 0, &motive, &|st, case, at, given| {
            if !self.differs(case.of) {
                return mk::c(st, "True.intro", &[]);
            }
            let (by_block, own, p) = self.rewritten(st, case, at, &|_, r| given[r]);
            if self.is_pair(st, case.of) {
                return p;
            }
            // the type's own equation, turned around
            let t = self.sizes.under(st, self.block.types[case.of], at.depth, 0);
            let (head, args) = mk::spine(st, t);
            let name = mk::as_const(st, head).expect("a sized type").to_string();
            let functions = self.sizes.functions_at(st, &name, &args, at.depth);
            let made = self.sizes.under(st, case.made, 1, at.fields.len() as u32);
            let made = shift(st, made, at.depth - 1 - at.fields.len() as u32);
            let (ctor, _) = mk::spine(st, made);
            let ctor = mk::as_const(st, ctor).expect("a constructor").to_string();
            let levels = levels_of(st, head);
            let equation = mk::c(st, &equation_name(&ctor), &levels);
            let all = args.iter().copied().chain(functions.unwrap_or_default());
            let equation = mk::apps(st, equation, all.chain(at.fields.iter().copied()));
            let size = self.sizes.of(st, t, made, at.depth);
            let start = refl(st, size);
            let back = along(st, size, own, equation, start, &mut |st, z| {
                let size = shift(st, size, 1);
                equal(st, z, size)
            });
            along(st, own, size, back, p, &mut |st, z| {
                let by_block = shift(st, by_block, 1);
                equal(st, by_block, z)
            })
        });
        let x = self.sizes.under(st, self.block.types[k], 0, 0);
        let end = mk::bound(st, 0);
        let to = self.agrees(st, k, end, 1);
        let r#type = self.over(st, mk::pi, &[x], to);
        let value = self.over(st, mk::lam, &[x], value);
        self.define(st, self.same_name(k), r#type, value)
    }

    /// The size of the case's constructor with the sizes the recursor gives
    /// its fields, the same with the sizes of their own types, and a proof
    /// that the two are equal, from `proof` for each field of a nested type.
    fn rewritten(
        &self,
        st: &mut Store,
        case: &Case,
        at: &Within,
        proof: &dyn Fn(&mut Store, usize) -> Option<Tm>,
    ) -> (Tm, Tm, Tm) {
        let own: Vec<Tm> = (0..at.fields.len())
            .map(|r| self.sizes.of(st, at.types[r], at.fields[r], at.depth))
            .collect();
        let nested = |r: usize| case.hypotheses[r].filter(|&k| self.differs(k));
        let mut parts = own.clone();
        for (r, part) in parts.iter_mut().enumerate() {
            if let Some(k) = nested(r) {
                *part = self.by_block(st, k, at.fields[r], at.depth);
            }
        }
        let by_block = self.whole(st, case, &parts);
        let mut p = refl(st, by_block);
        for r in 0..parts.len() {
            let Some(h) = nested(r).and_then(|_| proof(st, r)) else {
                continue;
            };
            p = along(st, parts[r], own[r], h, p, &mut |st, z| {
                let mut parts: Vec<Tm> = parts.iter().map(|&t| shift(st, t, 1)).collect();
                parts[r] = z;
                let whole = self.whole(st, case, &parts);
                let by_block = shift(st, by_block, 1);
                equal(st, by_block, whole)
            });
            parts[r] = own[r];
        }
        (by_block, self.whole(st, case, &own), p)
    }

    /// `C.measure_eq` for a constructor of one of the types themselves.
    fn equation(&self, st: &mut Store, case: &Case) -> Definition {
        let at = self.within(st, case, 0, 0);
        let (_, own, p) = self.rewritten(st, case, &at, &|st, r| {
            let same = self.constant(st, &self.same_name(case.hypotheses[r]?));
            let scope = self.sizes.scope(st, at.depth);
            Some(mk::apps(st, same, scope.into_iter().chain([at.fields[r]])))
        });
        let made = self.sizes.under(st, case.made, 0, at.fields.len() as u32);
        let (ctor, _) = mk::spine(st, made);
        let ctor = mk::as_const(st, ctor).expect("a constructor").to_string();
        let size = self.by_block(st, case.of, made, at.depth);
        let to = equal(st, size, own);
        let fields: Vec<Tm> = (case.fields.iter().enumerate())
            .map(|(r, &t)| self.sizes.under(st, t, 0, r as u32))
            .collect();
        let r#type = self.over(st, mk::pi, &fields, to);
        let value = self.over(st, mk::lam, &fields, p);
        self.define(st, equation_name(&ctor), r#type, value)
    }

    /// `T.measure_eq` for the type `k`, a struct whose fields the definitions
    /// `get` read: the equation of its constructor, for a value by case
    /// analysis.
    fn by_value(&self, st: &mut Store, k: usize, get: &[String]) -> Result<Definition, String> {
        let mut own = self.block.cases.iter().filter(|c| c.of == k);
        let (Some(case), None) = (own.next(), own.next()) else {
            return Err("a struct without one constructor".into());
        };
        let claim = |st: &mut Store, x: Tm, depth: u32| {
            let scope = self.sizes.scope(st, depth);
            let params = &scope[..self.sizes.params as usize];
            let read = |st: &mut Store, r: usize, by: u32| {
                let get = self.constant(st, &get[r]);
                let all: Vec<Tm> = params.iter().copied().chain([x]).collect();
                let all: Vec<Tm> = all.into_iter().map(|t| shift(st, t, by)).collect();
                mk::apps(st, get, all)
            };
            let mut parts = vec![];
            for (r, &t) in case.fields.iter().enumerate() {
                // the field's type at the value's fields before it
                let t = self.sizes.under(st, t, depth, r as u32);
                let t = map_free(
                    st,
                    t,
                    0,
                    &mut |st, j, d| match (r as u32).checked_sub(1 + j) {
                        Some(before) => read(st, before as usize, d),
                        None => mk::bound(st, j - r as u32 + d),
                    },
                );
                let field = read(st, r, 0);
                parts.push(self.sizes.of(st, t, field, depth));
            }
            let whole = self.whole(st, case, &parts);
            let size = self.by_block(st, k, x, depth);
            equal(st, size, whole)
        };
        let motive = |st: &mut Store, j: usize, x: Tm, depth: u32| match j == k {
            true => claim(st, x, depth),
            false => mk::c(st, "True", &[]),
        };
        let value = self.recursor(st, k, 0, &motive, &|st, case, at, _| {
            if case.of != k {
                return mk::c(st, "True.intro", &[]);
            }
            let made = self.sizes.under(st, case.made, 0, at.fields.len() as u32);
            let (ctor, _) = mk::spine(st, made);
            let ctor = mk::as_const(st, ctor).expect("a constructor").to_string();
            let equation = self.constant(st, &equation_name(&ctor));
            let scope = self.sizes.scope(st, at.depth);
            mk::apps(st, equation, scope.into_iter().chain(at.fields.clone()))
        });
        let t = self.sizes.under(st, self.block.types[k], 0, 0);
        let x = mk::bound(st, 0);
        let to = claim(st, x, 1);
        let r#type = self.over(st, mk::pi, &[t], to);
        let value = self.over(st, mk::lam, &[t], value);
        let name = equation_name(&self.group[k].name);
        Ok(self.define(st, name, r#type, value))
    }
}

mod written;
pub(super) use written::{Of, Sized, applied};

#[cfg(test)]
mod tests;
