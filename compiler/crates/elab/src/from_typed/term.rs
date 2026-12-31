//! Reading and building terms of the store, for the hole search.
//!
//! A term is an id of the shared store: a part that occurs many times is
//! stored once, and equal terms have equal ids. So a term is never written
//! out as a tree here, which can be exponentially larger than what the
//! store holds, and every walk visits a shared part once for each depth
//! that matters to it.

use proverb_core::chapter13 as c;
use proverb_core::chapter13::snaps::{Eliminator, SnapDecl, eliminates, field_names};
use proverb_core::chapter13::terms::{Terms, TmIds, View, mk};
use proverb_core::layered::LayeredVec;
use proverb_store::fx::FxMap;
use proverb_store::terms::{Few, Id, Info, Store, Sym};

pub(super) use c::Tm;
pub(super) use mk::args_of;

/// A term made in the store `$st`, written with its head first:
///
/// * `x`: the term `x`; `(e)`: the term the expression `e` gives;
/// * `{i}`: the bound variable `i`;
/// * `["f" a b]`: the constant `f` applied to `a` and `b`, and
///   `["f" @[1, 0] a b]` at those universe levels;
/// * `[f a b]`, `[(e) a b]`: a term applied;
/// * `[fun d b]`, `[pi d b]`: `fun _: d => b` and `(_: d) -> b`.
macro_rules! tm {
    ($st:expr, $x:ident) => { $x };
    ($st:expr, ($e:expr)) => { $e };
    ($st:expr, {$i:expr}) => { ::proverb_core::chapter13::terms::mk::bound($st, $i) };
    ($st:expr, [fun $d:tt $b:tt]) => {{
        let (d, b) = (tm!($st, $d), tm!($st, $b));
        ::proverb_core::chapter13::terms::mk::lam($st, d, b)
    }};
    ($st:expr, [pi $d:tt $b:tt]) => {{
        let (d, b) = (tm!($st, $d), tm!($st, $b));
        ::proverb_core::chapter13::terms::mk::pi($st, d, b)
    }};
    ($st:expr, [$f:literal @ $u:tt $($a:tt)*]) => {{
        let f = ::proverb_core::chapter13::terms::mk::c($st, $f, &$u);
        let args: &[::proverb_core::chapter13::Tm] = &[$(tm!($st, $a)),*];
        ::proverb_core::chapter13::terms::mk::apps($st, f, args.iter().copied())
    }};
    ($st:expr, [$f:literal $($a:tt)*]) => { tm!($st, [$f @ [] $($a)*]) };
    ($st:expr, [$f:tt $($a:tt)*]) => {{
        let f = tm!($st, $f);
        let args: &[::proverb_core::chapter13::Tm] = &[$(tm!($st, $a)),*];
        ::proverb_core::chapter13::terms::mk::apps($st, f, args.iter().copied())
    }};
}
pub(super) use tm;

// -- Reading ----------------------------------------------------------------

/// The head constant of `t`, its universe levels, and its arguments.
pub(super) fn spine(st: &Store, t: Tm) -> Option<(&str, Vec<u32>, TmIds)> {
    let (head, args) = mk::spine(st, t);
    match st.tm_view(head) {
        View::Const { name, levels } => Some((st.name(name), st.items(levels).to_vec(), args)),
        _ => None,
    }
}

/// Case analysis into `Sort u` on a value of an inductive type: the type, how
/// it is taken apart, the type's levels and the arguments.
pub(super) fn elimination(
    st: &Store,
    t: Tm,
    u: u32,
) -> Option<(&str, Eliminator, Vec<u32>, TmIds)> {
    let (name, levels, args) = spine(st, t)?;
    let (ty, by) = Eliminator::read(name)?;
    let (own, into) = by.split_levels(name, &levels)?;
    (into == u).then(|| (ty, by, own.to_vec(), args))
}

/// Which type the constant `name` at `levels` takes a value of apart into
/// `Sort u`, and how.
pub(super) fn eliminator<'n>(
    name: &'n str,
    levels: &[u32],
    u: u32,
) -> Option<(&'n str, Eliminator)> {
    let (ty, by) = Eliminator::read(name)?;
    (into(name, by, levels) == Some(u)).then_some((ty, by))
}

/// The `u` of the `Sort u` that the constant `name` at `levels`, which is
/// `by`, goes into.
pub(super) fn into(name: &str, by: Eliminator, levels: &[u32]) -> Option<u32> {
    by.split_levels(name, levels).map(|(_, u)| u)
}

/// Whether `t` is case analysis on a value of an inductive type.
pub(super) fn is_elimination(st: &Store, t: Tm) -> bool {
    head_const(st, t).and_then(eliminates).is_some()
}

/// The name of the head constant of `t`.
pub(super) fn head_const(st: &Store, t: Tm) -> Option<&str> {
    mk::as_const(st, head(st, t))
}

/// `t` without its arguments.
pub(super) fn head(st: &Store, t: Tm) -> Tm {
    match st.tm_view(t) {
        View::App { f, .. } => f,
        _ => t,
    }
}

/// How many arguments `t` is applied to.
pub(super) fn arity(st: &Store, t: Tm) -> usize {
    match st.tm_view(t) {
        View::App { args, .. } => args.len(),
        _ => 0,
    }
}

/// `u`, `A`, `a` and `b` of `Eq.{u} A a b`.
pub(super) fn eq_at(st: &Store, t: Tm) -> Option<(u32, [Tm; 3])> {
    match spine(st, t) {
        Some(("Eq", levels, args)) => Some((*levels.first()?, args[..].try_into().ok()?)),
        _ => None,
    }
}

/// `A`, `a` and `b` of `Eq.{1} A a b`, an equation of data.
pub(super) fn eq_parts(st: &Store, t: Tm) -> Option<[Tm; 3]> {
    eq_at(st, t).and_then(|(u, args)| (u == 1).then_some(args))
}

/// The type `ty` that an equation is at, in the universe `level`: 1 for the
/// data of a program, 2 for logical data that holds types.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct At {
    pub(super) ty: Tm,
    pub(super) level: u32,
}

impl At {
    /// A type of data.
    pub(super) fn data(ty: Tm) -> At {
        At { ty, level: 1 }
    }

    /// `x = y`.
    pub(super) fn eq(self, st: &mut Store, x: Tm, y: Tm) -> Tm {
        let At { ty, level } = self;
        tm!(st, ["Eq" @[level] ty x y])
    }

    /// The proof of `x = x`.
    pub(super) fn refl(self, st: &mut Store, x: Tm) -> Tm {
        let At { ty, level } = self;
        tm!(st, ["Eq.refl" @[level] ty x])
    }

    /// The equation `h : t = v`.
    pub(super) fn along(self, t: Tm, v: Tm, h: Tm) -> Along {
        let At { ty, level } = self;
        Along { level, ty, t, v, h }
    }
}

/// `Eq.{u} A a b`, an equation of values: `A` at `u`, `a` and `b`.
pub(super) fn equation(st: &Store, t: Tm) -> Option<(At, Tm, Tm)> {
    let (level, [ty, a, b]) = eq_at(st, t)?;
    (level != 0).then_some((At { ty, level }, a, b))
}

/// `P` and `Q` of `(_: P) -> Q`, `Q` under the binder.
pub(super) fn pi(st: &Store, t: Tm) -> Option<(Tm, Tm)> {
    match st.tm_view(t) {
        View::Pi { domain, body } => Some((domain, body)),
        _ => None,
    }
}

/// Whether `t` is a call.
pub(super) fn is_app(st: &Store, t: Tm) -> bool {
    matches!(st.tm_view(t), View::App { .. })
}

/// `f(a)` and `b` of `f(a, b)`, for a reader that takes one argument at a
/// time. It makes the term `f(a)`.
pub(super) fn split_last(st: &mut Store, t: Tm) -> Option<(Tm, Tm)> {
    let (f, args) = mk::spine(st, t);
    let (&last, rest) = args.split_last()?;
    Some((mk::apps(st, f, rest.iter().copied()), last))
}

/// A part of one call and the part that stands in its place in another.
type Pair = (Tm, Tm);

/// The calls `p` and `t` side by side from their last arguments: `F` with
/// `g(x)`, and `a` with `y`, for `F(a)` and `g(x, y)`. None where either is
/// no call or `p` has more arguments.
pub(super) fn aligned(st: &mut Store, p: Tm, t: Tm) -> Option<(Pair, Few<Pair>)> {
    let ((f, xs), (g, ys)) = (mk::spine(st, p), mk::spine(st, t));
    let more = ys.len().checked_sub(xs.len()).filter(|_| !xs.is_empty())?;
    let g = mk::apps(st, g, ys[..more].iter().copied());
    Some((
        (f, g),
        xs.into_iter().zip(ys[more..].iter().copied()).collect(),
    ))
}

/// The arguments that the call `t` has after those of the call `start`: `b`
/// for `f(a, b)` and `f(a)`, which gives a function.
pub(super) fn after(st: &Store, t: Tm, start: Tm) -> Option<TmIds> {
    let View::App { f: g, args: first } = st.tm_view(start) else {
        return None;
    };
    let View::App { f, args } = st.tm_view(t) else {
        return None;
    };
    if f != g || args.len() <= first.len() {
        return None;
    }
    let args = st.args_items(args);
    let rest = args.strip_prefix(&st.args_items(first)[..])?;
    Some(rest.iter().copied().collect())
}

/// Whether `t` is the constant `name` at no universe level.
pub(super) fn is_const(st: &Store, t: Tm, name: &str) -> bool {
    match st.tm_view(t) {
        View::Const { name: n, levels } => st.name(n) == name && st.items(levels).is_empty(),
        _ => false,
    }
}

/// Whether `t` is the numeral `n`.
pub(super) fn is_nat(st: &Store, t: Tm, n: &str) -> bool {
    matches!(st.tm_view(t), View::Nat { n: m } if st.digits(m) == n)
}

/// The value `t` is where it is `Bool.true` or `Bool.false`.
pub(super) fn bool_value(st: &Store, t: Tm) -> Option<bool> {
    match mk::as_const(st, t)? {
        "Bool.true" => Some(true),
        "Bool.false" => Some(false),
        _ => None,
    }
}

/// `P` of `P -> False`.
pub(super) fn negation(st: &Store, t: Tm) -> Option<Tm> {
    let (p, no) = pi(st, t)?;
    is_const(st, no, "False").then_some(p)
}

/// No local and no hole: the truth of `t` does not depend on the run.
pub(super) fn closed(st: &Store, t: Tm) -> bool {
    let info = st.info(t.0);
    !info.has_var() && !info.has_hole() && !info.has_now()
}

/// Whether `t` mentions a binder outside it.
pub(super) fn has_loose(st: &Store, t: Tm) -> bool {
    !st.info(t.0).closed()
}

// -- Building ---------------------------------------------------------------

/// The constant `name` at no universe level.
pub(super) fn konst(st: &mut Store, name: &str) -> Tm {
    mk::c(st, name, &[])
}

pub(super) fn bool_const(st: &mut Store, b: bool) -> Tm {
    konst(st, if b { "Bool.true" } else { "Bool.false" })
}

/// `t = b` on `Bool`.
pub(super) fn bool_eq(st: &mut Store, t: Tm, b: bool) -> Tm {
    let b = bool_const(st, b);
    tm!(st, ["Eq" @[1] ["Bool"] t b])
}

// -- Walks ------------------------------------------------------------------

/// Calls `f` on the parts of `t` that are terms, `t` among them, each once
/// for each number of `t`'s binders it is under, and before its own parts.
/// The parts of one that `f` accepts are not visited.
pub(super) fn visit(st: &Store, t: Tm, f: &mut dyn FnMut(Tm, u32) -> bool) {
    fn go(
        st: &Store,
        id: Id,
        depth: u32,
        seen: &mut FxMap<(Id, u32), ()>,
        f: &mut dyn FnMut(Tm, u32) -> bool,
    ) {
        if seen.insert((id, depth), ()).is_some()
            || c::terms::is_tm(st, id) && f(Tm::from(id), depth)
        {
            return;
        }
        st.children_under(id, &mut |c, under| go(st, c, depth + under, seen, f));
    }
    go(st, t.0, 0, &mut FxMap::default(), f);
}

/// Whether `t` has a part that is a term `f` accepts.
pub(super) fn any(st: &Store, t: Tm, f: &mut dyn FnMut(Tm) -> bool) -> bool {
    any_part(st, t, &mut FxMap::default(), f)
}

/// [`any`] for one of several terms: `seen` keeps what `f` said of the parts
/// of those asked about before, so that parts they share are read once.
pub(super) fn any_part(
    st: &Store,
    t: Tm,
    seen: &mut FxMap<Id, bool>,
    f: &mut dyn FnMut(Tm) -> bool,
) -> bool {
    fn go(st: &Store, id: Id, seen: &mut FxMap<Id, bool>, f: &mut dyn FnMut(Tm) -> bool) -> bool {
        if let Some(&found) = seen.get(&id) {
            return found;
        }
        let mut found = c::terms::is_tm(st, id) && f(Tm::from(id));
        if !found {
            st.children(id, &mut |c| found = found || go(st, c, seen, f));
        }
        seen.insert(id, found);
        found
    }
    go(st, t.0, seen, f)
}

/// `t` rebuilt with each part `p` that is a term, `d` of `t`'s binders in,
/// replaced by what `f(p, d)` gives, its own parts not visited; one `f`
/// gives nothing for is rebuilt from its parts. A part `keep` accepts is
/// kept, without a look inside. What `f` gives must depend on its
/// arguments only.
pub(super) fn replace(
    st: &mut Store,
    t: Tm,
    keep: &dyn Fn(&Store, Id) -> bool,
    f: &mut dyn FnMut(&mut Store, Tm, u32) -> Option<Tm>,
) -> Tm {
    fn go(
        st: &mut Store,
        id: Id,
        depth: u32,
        keep: &dyn Fn(&Store, Id) -> bool,
        f: &mut dyn FnMut(&mut Store, Tm, u32) -> Option<Tm>,
        memo: &mut FxMap<(Id, u32), Id>,
    ) -> Id {
        if keep(st, id) {
            return id;
        }
        if let Some(&r) = memo.get(&(id, depth)) {
            return r;
        }
        let given = c::terms::is_tm(st, id)
            .then(|| f(st, Tm::from(id), depth))
            .flatten();
        let r = match given {
            Some(r) => r.0,
            None => st.map_children(id, &mut |st, c, under| {
                go(st, c, depth + under, keep, f, memo)
            }),
        };
        memo.insert((id, depth), r);
        r
    }
    Tm::from(go(st, t.0, 0, keep, f, &mut FxMap::default()))
}

/// `t` with parts replaced by variables that are bound outside it, as
/// [`replace`] does with `f`. The other bound variables of `t` are already in
/// their scopes. `None` where a `now` is left, which cannot be abstracted.
/// A part `keep` accepts holds none that `f` replaces.
fn bind(
    st: &mut Store,
    t: Tm,
    keep: &dyn Fn(&Store, Id) -> bool,
    f: &mut dyn FnMut(&mut Store, Tm, u32) -> Option<Tm>,
) -> Option<Tm> {
    let mut left = false;
    let out = replace(
        st,
        t,
        &|st, id| !st.info(id).has_now() && keep(st, id),
        &mut |st, u, depth| {
            let new = f(st, u, depth);
            left |= new.is_none() && matches!(st.tm_view(u), View::Now { .. });
            new
        },
    );
    (!left).then_some(out)
}

/// `t` with the variable `x` bound just outside it.
pub(super) fn bind_var(st: &mut Store, t: Tm, x: &str) -> Option<Tm> {
    abstract_var(st, t, x, 0)
}

/// `t` with the variable `x` replaced by the bound variable `depth`
/// binders outside `t`.
pub(super) fn abstract_var(st: &mut Store, t: Tm, x: &str, depth: u32) -> Option<Tm> {
    let x = mk::var(st, x);
    abstract_term(st, t, x, depth)
}

/// A term to find in others, with what says that one can't have it.
#[derive(Clone, Copy)]
pub(super) struct Sought {
    term: Tm,
    info: Info,
    /// No node before this place has the term in it.
    from: u32,
}

impl Sought {
    pub fn new(st: &Store, term: Tm) -> Sought {
        // the parts of a node are made before it; a call can start one that
        // was made earlier, which has the same function and arguments
        let from = match st.called(term.0) {
            None => term.0.place().unwrap_or(0),
            Some((f, args)) => {
                let parts = st.args_in_place(args).chain([f]);
                parts.map(|p| p.reach().places).max().unwrap_or(0)
            }
        };
        Sought {
            term,
            info: st.info(term.0),
            from,
        }
    }

    /// Whether the term is seen to occur nowhere in `id` without a look
    /// inside: what a term's parts hold it holds.
    pub fn is_not_in(self, st: &Store, id: Id) -> bool {
        match id.place() {
            None => id != self.term.0,
            Some(place) => place < self.from || !st.info(id).may_hold(self.info),
        }
    }
}

/// Whether one of `sought` occurs in `t`, with what was seen of the parts of
/// other terms in `seen`.
pub(super) fn holds(st: &Store, t: Tm, sought: &[Sought], seen: &mut FxMap<Id, bool>) -> bool {
    fn go(st: &Store, id: Id, sought: &[Sought], seen: &mut FxMap<Id, bool>) -> bool {
        if sought.iter().all(|s| s.is_not_in(st, id)) {
            return false;
        }
        if let Some(&found) = seen.get(&id) {
            return found;
        }
        let mut found = sought.iter().any(|s| {
            id == s.term.0 || c::terms::is_tm(st, id) && after(st, Tm::from(id), s.term).is_some()
        });
        if !found {
            st.children(id, &mut |c| found = found || go(st, c, sought, seen));
        }
        seen.insert(id, found);
        found
    }
    go(st, t.0, sought, seen)
}

/// `t` with each occurrence of `target`, a term with no loose binder,
/// replaced by the bound variable `depth` binders outside `t`. A call that
/// gives a function occurs in a longer one too: `f(a)` in `f(a, b)`.
pub(super) fn abstract_term(st: &mut Store, t: Tm, target: Tm, depth: u32) -> Option<Tm> {
    let sought = Sought::new(st, target);
    let keep = |st: &Store, id| sought.is_not_in(st, id);
    bind(st, t, &keep, &mut |st, u, under| {
        if u == target {
            return Some(mk::bound(st, depth + under));
        }
        applied_after(st, u, target, depth + under)
    })
}

/// The call `u` with the call `target` that it starts with replaced by the
/// bound variable `depth` binders outside it, and so in its other arguments.
pub(super) fn applied_after(st: &mut Store, u: Tm, target: Tm, depth: u32) -> Option<Tm> {
    let rest = after(st, u, target)?.into_iter();
    let rest: Option<TmIds> = rest.map(|a| abstract_term(st, a, target, depth)).collect();
    let f = mk::bound(st, depth);
    Some(mk::apps(st, f, rest?))
}

/// `t` under the binders of `names`, outermost first: each name bound.
pub(super) fn under(st: &mut Store, t: Tm, names: &[String]) -> Option<Tm> {
    let ids: Vec<Tm> = names.iter().map(|x| mk::var(st, x)).collect();
    if ids.is_empty() {
        return Some(t);
    }
    let keep = |st: &Store, id| !st.info(id).has_var();
    bind(st, t, &keep, &mut |st, u, depth| {
        let i = ids.iter().rev().position(|x| *x == u)?;
        Some(mk::bound(st, depth + i as u32))
    })
}

/// `t`, written under the binders of `names`, outermost first, with each of
/// their variables named: [`under`] undone.
pub(super) fn open(st: &mut Store, t: Tm, names: &[String]) -> Tm {
    let ids: Vec<Tm> = names.iter().rev().map(|x| mk::var(st, x)).collect();
    if ids.is_empty() || !has_loose(st, t) {
        return t;
    }
    replace(
        st,
        t,
        &|st, id| st.info(id).closed(),
        &mut |st, u, depth| {
            let View::Bound { i } = st.tm_view(u) else {
                return None;
            };
            let i = i.checked_sub(depth)?;
            Some(match ids.get(i as usize) {
                Some(x) => *x,
                None => mk::bound(st, i - ids.len() as u32 + depth),
            })
        },
    )
}

/// The definitions `(name, type, value)` of `defs` that `body` uses, itself
/// or through a later one, in their order. A search adds many facts to its
/// scope and its proof uses few of them. A proof that is part of a value is
/// part of every later fact on that value, so one that carried them all would
/// make the next proof a multiple of it.
pub(super) fn used(st: &mut Store, body: Tm, defs: &[(String, Tm, Tm)]) -> Vec<(String, Tm, Tm)> {
    fn read(st: &Store, id: Id, names: &[Tm], needed: &mut [bool], seen: &mut FxMap<Id, ()>) {
        if !st.info(id).has_var() || seen.insert(id, ()).is_some() {
            return;
        }
        match names.iter().rposition(|x| x.0 == id) {
            Some(i) => needed[i] = true,
            None => st.children(id, &mut |c| read(st, c, names, needed, seen)),
        }
    }
    let names: Vec<Tm> = defs.iter().map(|(x, ..)| mk::var(st, x)).collect();
    let mut needed = vec![false; defs.len()];
    let seen = &mut FxMap::default();
    read(st, body.0, &names, &mut needed, seen);
    for (i, (_, ty, value)) in defs.iter().enumerate().rev() {
        if needed[i] {
            read(st, ty.0, &names, &mut needed, seen);
            read(st, value.0, &names, &mut needed, seen);
        }
    }
    let kept = defs.iter().zip(needed);
    kept.filter(|(_, needed)| *needed)
        .map(|(d, _)| d.clone())
        .collect()
}

/// `body` in the scope of those of the definitions `defs` that it uses
/// ([`used`]), outermost first, each a fresh name, its type and its value,
/// which name those before it.
pub(super) fn lets(st: &mut Store, body: Tm, defs: &[(String, Tm, Tm)]) -> Option<Tm> {
    let defs = used(st, body, defs);
    let names: Vec<String> = defs.iter().map(|(x, ..)| x.clone()).collect();
    let mut out = under(st, body, &names)?;
    for (i, &(_, ty, value)) in defs.iter().enumerate().rev() {
        let ty = under(st, ty, &names[..i])?;
        let value = under(st, value, &names[..i])?;
        out = mk::let_e(st, ty, value, out);
    }
    Some(out)
}

/// `t` with each current value written as that of its place, whichever read
/// of the place it is.
pub(super) fn by_place(st: &mut Store, t: Tm) -> Tm {
    let reads: Vec<(u32, Tm)> = (t.holes(st).into_iter())
        .filter_map(|(id, x)| Some((id, mk::now(st, 0, &x?))))
        .collect();
    t.fill(st, &reads)
}

/// `t` occurs in `u`, where [`abstract_term`] would replace it.
pub(super) fn occurs(st: &Store, t: Tm, u: Tm) -> bool {
    let (mut found, mut left) = (false, false);
    fn go(st: &Store, id: Id, depth: u32, w: &mut Walk<'_>) {
        if *w.left || w.sought.is_not_in(st, id) && !st.info(id).has_now() {
            return;
        }
        if w.seen.insert((id, depth), ()).is_some() {
            return;
        }
        if id == w.target.0 {
            // a bound variable replaced by itself is no occurrence
            *w.found |= st.tm_view(Tm::from(id)) != (View::Bound { i: depth });
            return;
        }
        if c::terms::is_tm(st, id) {
            if matches!(st.tm_view(Tm::from(id)), View::Now { .. }) {
                *w.left = true;
                return;
            }
            *w.found |= after(st, Tm::from(id), w.target).is_some();
        }
        let deeper = w.binders;
        st.children_under(id, &mut |c, under| {
            go(st, c, if deeper { depth + under } else { 0 }, w);
        });
    }
    struct Walk<'a> {
        target: Tm,
        sought: Sought,
        /// Whether the target is a bound variable, so that depth matters.
        binders: bool,
        found: &'a mut bool,
        left: &'a mut bool,
        seen: FxMap<(Id, u32), ()>,
    }
    let mut w = Walk {
        target: t,
        sought: Sought::new(st, t),
        binders: matches!(st.tm_view(t), View::Bound { .. }),
        found: &mut found,
        left: &mut left,
        seen: FxMap::default(),
    };
    go(st, u.0, 0, &mut w);
    found && !left
}

/// `t` with the variable `x` replaced by `v`.
pub(super) fn subst_var(st: &mut Store, t: Tm, x: &str, v: Tm) -> Tm {
    let x = st.sym(x);
    c::terms::subst(st, t, &[(x, v)])
}

/// `t` with each occurrence of `from`, a term with no loose binder,
/// replaced by `to`; `None` as for [`abstract_term`].
pub(super) fn rewrite_term(st: &mut Store, t: Tm, from: Tm, to: Tm) -> Option<Tm> {
    let open = abstract_term(st, t, from, 0)?;
    Some(c::terms::instantiate(st, open, to))
}

/// `body` with the variables of the binders just outside it replaced by
/// `values`, the outermost binder's first, in one walk.
fn instantiate_all(st: &mut Store, body: Tm, values: &[Tm]) -> Tm {
    let n = values.len();
    replace(st, body, &|_, _| false, &mut |st, u, depth| {
        if st.info(u.0).loose() <= depth {
            return Some(u);
        }
        let View::Bound { i } = st.tm_view(u) else {
            return None;
        };
        let out = (i - depth) as usize;
        Some(match n.checked_sub(out + 1) {
            Some(at) => c::terms::shift(st, values[at], depth),
            None => mk::bound(st, i - n as u32),
        })
    })
}

/// `(fun x => b) a ..` with its head redexes reduced.
pub(super) fn beta_head(st: &mut Store, t: Tm) -> Tm {
    let mut t = t;
    loop {
        let (f, args) = mk::spine(st, t);
        let (mut body, mut taken) = (f, 0);
        while taken < args.len()
            && let View::Lam { body: inner, .. } = st.tm_view(body)
        {
            (body, taken) = (inner, taken + 1);
        }
        if taken == 0 {
            return t;
        }
        let (values, rest) = args.split_at(taken);
        let reduced = instantiate_all(st, body, values);
        t = mk::apps(st, reduced, rest.iter().copied());
    }
}

/// `t` with every redex in it reduced, under its binders too.
pub(super) fn beta_all(st: &mut Store, t: Tm) -> Tm {
    replace(st, t, &|_, _| false, &mut |st, u, _| {
        let (f, args) = mk::spine(st, u);
        if args.is_empty() || !matches!(st.tm_view(f), View::Lam { .. }) {
            return None;
        }
        let reduced = beta_head(st, u);
        Some(beta_all(st, reduced))
    })
}

/// An equation `h : t = v` at the type `ty`, of universe `level`.
#[derive(Clone, Copy, Debug)]
pub(super) struct Along {
    pub(super) level: u32,
    pub(super) ty: Tm,
    pub(super) t: Tm,
    pub(super) v: Tm,
    pub(super) h: Tm,
}

impl Along {
    /// An equation of data.
    pub(super) fn new(ty: Tm, t: Tm, v: Tm, h: Tm) -> Along {
        Along {
            level: 1,
            ty,
            t,
            v,
            h,
        }
    }

    /// The equation that `h` proves, where `t` is one, in any universe.
    pub(super) fn of(st: &Store, h: Tm, t: Tm) -> Option<Along> {
        let (level, [ty, t, v]) = eq_at(st, t)?;
        Some(Along { level, ty, t, v, h })
    }

    /// A proof of `body` at `v` from `p`, a proof of it at `t`: `Eq.rec`
    /// along `h`. `body` is the motive's body, under the binders of the
    /// value (index 1) and of its equation.
    pub(super) fn forward(self, st: &mut Store, body: Tm, p: Tm) -> Tm {
        let Along { level, ty, t, v, h } = self;
        tm!(st, ["Eq.rec" @[0, level] ty t [fun ty [fun ["Eq" @[level] ty t {0}] body]] p v h])
    }

    /// `v = t`, from `t = v`.
    pub(super) fn back(self, st: &mut Store) -> Along {
        let Along {
            level, ty, t, v, ..
        } = self;
        let body = tm!(st, ["Eq" @[level] ty {1} t]);
        let refl = tm!(st, ["Eq.refl" @[level] ty t]);
        Along {
            t: v,
            v: t,
            h: self.forward(st, body, refl),
            ..self
        }
    }

    /// A proof of `body` at `t` from `p`, a proof of it at `v`.
    pub(super) fn transport(self, st: &mut Store, body: Tm, p: Tm) -> Tm {
        self.back(st).forward(st, body, p)
    }
}

/// Calls `f` on `t` and the terms `parts` gives inside it, each once and
/// before its own parts. The parts of one that `f` accepts are not visited.
pub(super) fn each(
    st: &Store,
    t: Tm,
    parts: fn(&Store, Tm) -> TmIds,
    f: &mut dyn FnMut(Tm) -> bool,
) {
    each_of(st, &[t], parts, f);
}

/// [`each`] for the terms `ts`: a part they share is visited once.
pub(super) fn each_of(
    st: &Store,
    ts: &[Tm],
    parts: fn(&Store, Tm) -> TmIds,
    f: &mut dyn FnMut(Tm) -> bool,
) {
    fn go(
        st: &Store,
        t: Tm,
        parts: fn(&Store, Tm) -> TmIds,
        seen: &mut FxMap<Tm, ()>,
        f: &mut dyn FnMut(Tm) -> bool,
    ) {
        if seen.insert(t, ()).is_some() || f(t) {
            return;
        }
        for p in parts(st, t) {
            go(st, p, parts, seen, f);
        }
    }
    let mut seen = FxMap::default();
    for t in ts {
        go(st, *t, parts, &mut seen, f);
    }
}

/// The parts of a call, a function and a function type, for [`each`]: the
/// propositions and terms a goal is made of, not what a value holds.
pub(super) fn plain_parts(st: &Store, t: Tm) -> TmIds {
    match st.tm_view(t) {
        View::App { .. } => {
            let (f, args) = mk::spine(st, t);
            [f].into_iter().chain(args).collect()
        }
        View::Lam { domain, body } | View::Pi { domain, body } => {
            TmIds::from_slice(&[domain, body])
        }
        _ => TmIds::new(),
    }
}

/// The field `f` of the value `t`, read through the updates and record values
/// that write it.
pub(super) fn field(snaps: &LayeredVec<SnapDecl>, st: &mut Store, t: Tm, f: Sym) -> Tm {
    let mut of = t;
    loop {
        match st.tm_view(of) {
            View::SetField { f: g, v, .. } if g == f => return v,
            View::SetField { t, .. } => of = t,
            View::Record { s, values } => {
                if let Some(fields) = field_names(snaps, st, s)
                    && let Some(i) = fields.iter().position(|g| *g == f)
                    && let Some(&v) = st.tms_items(values).get(i)
                {
                    return v;
                }
                return st.tm(View::Field { t: of, f });
            }
            _ => return st.tm(View::Field { t: of, f }),
        }
    }
}

/// [`plain_parts`], and those of a `let`, a field and a written value.
pub(super) fn value_parts(st: &Store, t: Tm) -> TmIds {
    match st.tm_view(t) {
        View::LetE { ty, value, body } => TmIds::from_slice(&[ty, value, body]),
        View::Field { t, .. } => TmIds::from_slice(&[t]),
        View::Record { values, .. } | View::Variant { values, .. } => st.tms_items(values).into(),
        _ => plain_parts(st, t),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    #[test]
    fn later_definitions_see_only_their_predecessors() {
        let st = &mut c::new_store();
        let [a, b, f, outer] = ["a", "b", "F", "outer"].map(|x| mk::var(st, x));
        let one = mk::nat(st, 1);
        let body = tm!(st, [fun b [pi a [a [b {0}]]]]);
        let (of_a, same) = (tm!(st, [f a]), tm!(st, [fun a a]));
        let defs = [("a".to_string(), outer, one), ("b".to_string(), of_a, same)];
        let body_at = tm!(st, [fun {0} [pi {2} [{3} [{2} {0}]]]]);
        let (of_a, same) = (tm!(st, [f {0}]), tm!(st, [fun {0} {1}]));
        let inner = mk::let_e(st, of_a, same, body_at);
        let expected = mk::let_e(st, outer, one, inner);
        assert_eq!(lets(st, body, &defs), Some(expected));
    }

    /// `b` is used only by `c`, and `a` and `d` by nothing in the result.
    #[test]
    fn a_definition_that_the_body_does_not_need_is_left_out() {
        let st = &mut c::new_store();
        let [a, b, c, f] = ["a", "b", "c", "f"].map(|x| mk::var(st, x));
        let [one, two, three, four] = [1, 2, 3, 4].map(|n| mk::nat(st, n));
        let (of_b, of_a) = (tm!(st, [f b]), tm!(st, [f a]));
        let defs = [
            ("a".to_string(), f, one),
            ("b".to_string(), f, two),
            ("c".to_string(), of_b, three),
            ("d".to_string(), of_a, four),
        ];
        let body = tm!(st, [f c]);
        let of_b = tm!(st, [f {0}]);
        let inner = mk::let_e(st, of_b, three, of_b);
        let expected = mk::let_e(st, f, two, inner);
        assert_eq!(lets(st, body, &defs), Some(expected));
        assert_eq!(lets(st, f, &defs), Some(f));
    }

    #[test]
    fn a_definition_named_in_a_case_analysis_or_its_shape_is_used() {
        use c::tree::{id, lam, var};
        let st = &mut c::new_store();
        let one = mk::nat(st, 1);
        let defs = ["scrutinee", "shape", "arm"].map(|x| (x.to_string(), one, one));
        let shape = c::ShapeTree::Named {
            name: "E".into(),
            args: vec![var("shape")],
        };
        let t = c::TmTree::Cases {
            s: Arc::new(shape),
            t: Arc::new(var("scrutinee")),
            r: Arc::new(lam(c::tree::c("Nat", &[]), c::tree::c("Nat", &[]))),
            u: 1.into(),
            arms: vec![var("arm")],
        };
        let t = id(st, &t);
        assert_eq!(used(st, t, &defs), defs);
    }

    #[test]
    fn a_part_that_terms_share_is_read_once() {
        let st = &mut c::new_store();
        let [f, x, y] = ["f", "x", "y"].map(|x| mk::var(st, x));
        let shared = tm!(st, [f x]);
        let ts = [tm!(st, [f shared]), tm!(st, [shared y])];
        let mut visited = vec![];
        each_of(st, &ts, plain_parts, &mut |t| {
            visited.push(t);
            false
        });
        assert_eq!(visited, [ts[0], f, shared, x, ts[1], y]);
        let (mut seen, mut asked) = (FxMap::default(), 0);
        let found = ts.map(|t| {
            any_part(st, t, &mut seen, &mut |t| {
                asked += 1;
                t == y
            })
        });
        assert_eq!((found, asked), ([false, true], visited.len()));
    }

    /// `f(a)`, which gives a function, is the start of `f(a, b)`.
    #[test]
    fn a_call_occurs_in_a_longer_one() {
        let st = &mut c::new_store();
        let [a, b, f] = ["a", "b", "f"].map(|x| mk::var(st, x));
        let start = tm!(st, [f a]);
        let t = tm!(st, [f a [f b] [f a b]]);
        assert!(occurs(st, start, t));
        assert_eq!(
            abstract_term(st, t, start, 1),
            Some(tm!(st, [{1} [f b] [{1} b]]))
        );
        let other = tm!(st, [f b a]);
        assert!(!occurs(st, start, other));
        assert_eq!(abstract_term(st, other, start, 0), Some(other));
        assert_eq!(
            split_last(st, t),
            Some((tm!(st, [f a [f b]]), tm!(st, [f a b])))
        );
        let pairs = aligned(st, start, t).unwrap();
        assert_eq!(pairs.0, (f, tm!(st, [f a [f b]])));
        assert_eq!(pairs.1[..], [(a, tm!(st, [f a b]))]);
        assert!(aligned(st, t, start).is_none());
    }

    #[test]
    fn opening_the_binders_undoes_closing_them() {
        let st = &mut c::new_store();
        let [a, b, f] = ["a", "b", "f"].map(|x| mk::var(st, x));
        let names = ["a".to_string(), "b".to_string()];
        let named = tm!(st, [fun a [f a b {0}]]);
        let closed = under(st, named, &names).unwrap();
        assert_eq!(closed, tm!(st, [fun {1} [f {2} {1} {0}]]));
        assert_eq!(open(st, closed, &names), named);
        // a binder outside those of `names` is counted without them
        let t = tm!(st, [fun a [{3} {1}]]);
        assert_eq!(open(st, t, &names), tm!(st, [fun a [{1} b]]));
    }

    #[test]
    fn abstraction_counts_record_fields_but_not_arguments() {
        use c::{ShapeTree as S, TmTree as T};
        let target = c::tree::var("P");
        let proof = |prop: T| S::Proof {
            prop: Arc::new(prop),
        };
        let shape = |before: T, after: T| {
            let choice = S::Named {
                name: "Choice".into(),
                args: vec![T::Bound { i: 0 }, after],
            };
            T::ShapeTy {
                s: Arc::new(S::Record {
                    name: "Outer".into(),
                    fields: vec![("first".into(), proof(before)), ("next".into(), choice)],
                }),
            }
        };
        // Both arguments see the outer first field.
        // The existing reference to the first field keeps its binder.
        let st = &mut c::new_store();
        let p = c::tree::id(st, &target);
        let both = c::tree::id(st, &shape(target.clone(), target.clone()));
        let expected = c::tree::id(st, &shape(T::Bound { i: 1 }, T::Bound { i: 2 }));
        assert_eq!(abstract_term(st, both, p, 1), Some(expected));
        // A match already equal to its replacement is not an occurrence.
        for (i, found) in [(1, false), (2, true)] {
            let bound = mk::bound(st, i);
            let u = c::tree::id(st, &shape(target.clone(), T::Bound { i }));
            assert_eq!(occurs(st, bound, u), found);
        }
    }

    /// A part with no variable is kept for a target that has one, also where
    /// it was made after the target.
    #[test]
    fn a_part_without_the_target_is_kept() {
        let st = &mut c::new_store();
        let [x, f] = ["x", "f"].map(|x| mk::var(st, x));
        let target = tm!(st, [f x]);
        let one = mk::nat(st, 1);
        let plain = tm!(st, ["Nat.add" one one]);
        assert!(plain.0.place() > target.0.place());
        assert!(Sought::new(st, target).is_not_in(st, plain.0));
        let t = tm!(st, [fun plain ["g" plain [f x] {0}]]);
        assert!(!Sought::new(st, target).is_not_in(st, t.0));
        assert_eq!(
            abstract_term(st, t, target, 0),
            Some(tm!(st, [fun plain ["g" plain {1} {0}]]))
        );
        assert!(occurs(st, target, t) && !occurs(st, target, plain));
        // a target with no variable is looked for in every part
        assert_eq!(
            abstract_term(st, plain, one, 0),
            Some(tm!(st, ["Nat.add" {0} {0}]))
        );
    }
}
