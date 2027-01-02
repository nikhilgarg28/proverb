//! Common facts at joins (`elab.join.common`, owner decisions 6 and 11).
//!
//! A join point, and a loop's exit, keeps what every arrival at it knows.
//! Elaboration leaves each one a placeholder parameter and each jump to
//! it a hole ([`mark`]); while filling, the checker records the facts at
//! every arrival and asks [`common`] for those all of them share, then
//! checks each proof at its jump. The facts become ordinary parameters of
//! the join, so the Core that is finally checked states them explicitly.
//!
//! A fact is shared only if, once written in the join's own terms, it is
//! the same term on every arrival: each listed place's content there
//! becomes the variable naming it at the join, and a primitive result
//! named only on that path becomes its definition. Nothing else is
//! proved except explicit tag exclusions for retained enum cleanup. A
//! fact that holds on each path for a different reason, or a
//! weaker consequence of each, is not found (decision 6). Facts naming
//! what is not in scope after the join (a branch's own locals, the guard
//! of a `case`, a loop's own names) are not kept, nor is a fact whose
//! source block ended on that path; permissions are not facts.
//!
//! Where there is one arrival nothing has to be shared, and the join goes
//! on with what was made on the way to it ([`Carried`]): after
//! `while !small(v) { .. }` the call's result is a parameter of the exit,
//! so that what the call gives of it still tells about `v`.
//!
//! A listed place that every arrival leaves the same value, written in
//! terms in scope at the join statement (a primitive result named on one
//! path read as its definition), keeps it: the join's variable for the
//! place is defined as that value (`x -> v := t`), so what is known of
//! the value before the join holds of the place after it.

use super::term::{At, eq_at, field};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{Terms, View, mk};
use proverb_store::terms::Store;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// A case proof from which cleanup needs the excluded tags. Only
/// exclusions proved on every arriving path pass the intersection.
pub(super) const REMAINING: &str = "remaining";

pub(super) const PLACEHOLDER: &str = "$common";

/// What the names begin with that a join gives to the value of the form it
/// ends, where a `let` names proofs about it.
pub(super) const FORM_VALUE: &str = "value";

fn is_form_value(x: &str) -> bool {
    (x.strip_prefix('$')).is_some_and(|x| x.starts_with(FORM_VALUE))
}

/// Leave a join point's (or a loop exit's) parameters `params` a
/// placeholder for its common facts, hole `id`: the parameter `$common{id}`
/// whose type is the hole. Its facts become `$common{id}.0`, `.1`, ...;
/// the name is returned, so that its block can end them.
pub(super) fn placeholder(
    st: &mut Store,
    id: u32,
    params: &mut Vec<(String, c::LogicalTy)>,
) -> String {
    let x = format!("{PLACEHOLDER}{id}");
    let t = mk::hole(st, id);
    params.push((x.clone(), c::LogicalTy::Ty { r#type: t }));
    x
}

/// The placeholder a common fact `x` was found for, if it is one.
pub(super) fn found_for(x: &str) -> Option<&str> {
    x.rsplit_once('.')
        .map(|(p, _)| p)
        .filter(|p| p.starts_with(PLACEHOLDER))
}

fn hole(st: &mut Store, next_id: &mut u32) -> c::Tm {
    let id = *next_id;
    *next_id += 1;
    mk::hole(st, id)
}

fn has_placeholder(params: &[(String, c::LogicalTy)]) -> bool {
    params.iter().any(|(x, _)| x.starts_with(PLACEHOLDER))
}

/// Leave each jump and `break` to a join point or loop with a placeholder
/// a hole for the proofs of its common facts. `next_id` is the body's
/// next free hole.
pub(super) fn mark(st: &mut Store, body: &mut c::Stmt, next_id: &mut u32) {
    let mut marked: BTreeSet<String> = BTreeSet::new();
    body.each_mut(&mut |s| match s {
        c::Stmt::Join { j, params, .. } if has_placeholder(params) => {
            marked.insert(j.clone());
        }
        c::Stmt::Loop { l, exit_params, .. } if has_placeholder(exit_params) => {
            marked.insert(format!("{l}.exit"));
        }
        c::Stmt::Jump { j, args } if marked.contains(j.as_str()) => {
            args.push(c::LArg::Term {
                t: hole(st, next_id),
            });
        }
        c::Stmt::Break { l, args } if marked.contains(&format!("{l}.exit")) => {
            args.push(c::LArg::Term {
                t: hole(st, next_id),
            });
        }
        _ => {}
    });
}

/// Write what each jump of `body` passes for the kept bindings
/// (`elab.join`), `args` by the hole that stands for it.
pub(super) fn pass_kept(st: &Store, body: &mut c::Stmt, args: &mut BTreeMap<u32, Vec<c::LArg>>) {
    if args.is_empty() {
        return;
    }
    body.each_mut(&mut |s| {
        if let c::Stmt::Jump { args: passed, .. } = s
            && let Some(c::LArg::Term { t }) = passed.last()
            && let View::Hole { id } = st.tm_view(*t)
            && let Some(kept) = args.remove(&id)
        {
            passed.pop();
            passed.extend(kept);
        }
    });
}

/// How many times a primitive result's definition is read through: a
/// definition names earlier results, each at most this deep.
const DEFINITION_DEPTH: usize = 8;

/// The primitive results named on the path of arrival `e` only, each with
/// its definition, but for those in `skip`.
fn definitions(e: &c::check::CommonEdge<'_>, skip: &[(String, c::Tm)]) -> Vec<(String, c::Tm)> {
    e.fresh
        .iter()
        .filter_map(|&i| match &e.logic[i] {
            (x, c::LogicalTy::Defined { value, .. }) if !skip.iter().any(|r| r.0 == *x) => {
                Some((x.clone(), *value))
            }
            _ => None,
        })
        .collect()
}

/// `t` with each of the results `defined` read as its definition.
fn read_through(st: &mut Store, mut t: c::Tm, defined: &[(String, c::Tm)]) -> c::Tm {
    for _ in 0..DEFINITION_DEPTH {
        if !t.any_var(st, &|y| defined.iter().any(|d| d.0 == y)) {
            break;
        }
        t = t.subst(st, defined);
    }
    t
}

/// The value arrival `e` leaves each listed place, by the variable naming
/// it at the join, written in terms in scope at the join statement: `None`
/// where it cannot be.
fn edge_values(st: &mut Store, e: &c::check::CommonEdge<'_>) -> Vec<(String, Option<c::Tm>)> {
    let defined = definitions(e, &[]);
    let fresh: BTreeSet<&str> = e.fresh.iter().map(|&i| e.logic[i].0.as_str()).collect();
    let before: BTreeSet<&str> = e
        .logic
        .iter()
        .map(|x| x.0.as_str())
        .filter(|x| !fresh.contains(x))
        .collect();
    e.contents
        .iter()
        .map(|(t, v)| {
            let t = read_through(st, *t, &defined);
            let ok = !t.any_var(st, &|y| !before.contains(y));
            (v.clone(), ok.then_some(t))
        })
        .collect()
}

/// The listed variables every arrival leaves one value, each with it.
fn common_values(st: &mut Store, join: &c::check::CommonJoin<'_>) -> Vec<(String, c::Tm)> {
    let Some((first, others)) = join.edges.split_first() else {
        return vec![];
    };
    let mut shared: Vec<(String, c::Tm)> = edge_values(st, first)
        .into_iter()
        .filter_map(|(v, t)| Some((v, t?)))
        .collect();
    for e in others {
        if shared.is_empty() {
            break;
        }
        let here = edge_values(st, e);
        shared.retain(|(v, t)| here.iter().any(|(w, u)| w == v && *u == Some(*t)));
    }
    shared
}

/// How the facts of one arrival read in the join's terms: each listed
/// place's content, a variable not in scope after the join, as the
/// variable naming the place there, as is a part of such a variable (the
/// value of a call that gives a permission too), and each primitive result
/// named only on that path as its definition.
struct Reading {
    renamed: Vec<(String, c::Tm)>,
    parts: Vec<(c::Tm, c::Tm)>,
    defined: Vec<(String, c::Tm)>,
}

impl Reading {
    fn of(st: &mut Store, join: &c::check::CommonJoin<'_>, e: &c::check::CommonEdge<'_>) -> Self {
        let mut renamed: Vec<(String, c::Tm)> = vec![];
        let mut parts = vec![];
        for (t, v) in e.contents {
            let mut whole = *t;
            while let View::Field { t, .. } = st.tm_view(whole) {
                whole = t;
            }
            if whole != *t
                && let View::Var { x } = st.tm_view(whole)
                && !(join.visible)(st.name(x))
            {
                parts.push((*t, mk::var(st, v)));
            }
            if let View::Var { x } = st.tm_view(*t) {
                let x = st.name(x).to_owned();
                if !(join.visible)(&x) && !renamed.iter().any(|r| r.0 == x) {
                    let v = mk::var(st, v);
                    renamed.push((x, v));
                }
            }
        }
        let defined = definitions(e, &renamed);
        Reading {
            renamed,
            parts,
            defined,
        }
    }

    fn read(&self, st: &mut Store, t: c::Tm) -> c::Tm {
        let t = read_through(st, t, &self.defined);
        let t = match self.parts.is_empty() {
            true => t,
            false => super::term::replace(st, t, &|_, _| false, &mut |_, part, _| {
                self.parts.iter().find(|p| p.0 == part).map(|p| p.1)
            }),
        };
        t.subst(st, &self.renamed)
    }
}

/// One fact of an arrival: its name there, and its proposition in the
/// join's terms and as the arrival states it.
struct Known {
    name: String,
    read: c::Tm,
    stated: c::Tm,
}

/// The facts of one arrival, but for those whose source block has ended on
/// this path: they are not known there. An end marker is no fact.
fn edge_facts(
    st: &mut Store,
    join: &c::check::CommonJoin<'_>,
    e: &c::check::CommonEdge<'_>,
    reading: &Reading,
    unchanged: &HashSet<&str>,
) -> Vec<Known> {
    let ended = ended(e);
    let mut out = vec![];
    // A proof already in scope can acquire a new reading through a
    // listed place. Its original statement needs no new join parameter.
    for (i, entry) in e.logic.iter().enumerate() {
        let fresh = e.fresh.binary_search(&i).is_ok();
        if !fresh && e.contents.is_empty() {
            continue;
        }
        let (x, c::LogicalTy::Ty { r#type }) = entry else {
            continue;
        };
        if x.starts_with(super::search::END_FACT) || has_ended(&ended, x) {
            continue;
        }
        let read = if fresh {
            let read = reading.read(st, *r#type);
            out.push(Known {
                name: x.clone(),
                read,
                stated: *r#type,
            });
            read
        } else {
            *r#type
        };
        // A comparison may name two copied subjects. Consider each
        // separately and both at once. Always substitute into the
        // original reading so a later write cannot chain two copies.
        let mut copies = Vec::new();
        for (value, place) in e.contents {
            let View::Var { x: source } = st.tm_view(*value) else {
                continue;
            };
            let source = st.name(source);
            if source != place && read.any_var(st, &|v| v == source) {
                copies.push((source.to_owned(), mk::var(st, place)));
            }
        }
        let mut offer = |bindings: &[(String, c::Tm)]| {
            out.push(Known {
                name: x.clone(),
                read: read.subst(st, bindings),
                stated: *r#type,
            });
        };
        for (i, copy) in copies.iter().enumerate() {
            offer(std::slice::from_ref(copy));
            for other in &copies[..i] {
                if copy.0 != other.0 {
                    offer(&[copy.clone(), other.clone()]);
                }
            }
        }
    }
    // An operand of && or || can write a place and return a bound
    // on its new value. On the path that skips the operand, the old
    // proof is still current. The same happens at an ordinary choice.
    // Read only snapshots actually arriving at this edge. A fact about
    // an earlier version of a written place cannot qualify.
    if join.edges.len() > 1 {
        let mut preserved = HashMap::new();
        for &(t, ref v) in e.contents {
            if let View::Var { x } = st.tm_view(t)
                && (join.visible)(st.name(x))
                && !unchanged.contains(v.as_str())
            {
                preserved.entry(x).or_insert_with(|| mk::var(st, v).0);
            }
        }
        if !preserved.is_empty() {
            // One simultaneous substitution over the shared term DAG.
            // Do not search, unfold, or generate combinations of aliases.
            let mut memo = Default::default();
            for (x, ty) in e.logic {
                let c::LogicalTy::Ty { r#type } = ty else {
                    continue;
                };
                if !(join.visible)(x)
                    || x.starts_with(super::search::END_FACT)
                    || has_ended(&ended, x)
                {
                    continue;
                }
                let read = c::terms::TmId(st.rewrite(
                    r#type.0,
                    &|info| !info.has_var(),
                    &mut |_, id| preserved.get(&id.var()?).copied(),
                    &mut memo,
                ));
                if read != *r#type {
                    out.push(Known {
                        name: x.clone(),
                        read,
                        stated: *r#type,
                    });
                }
            }
        }
    }
    out
}

/// The names that an end marker of arrival `e` ends.
fn ended<'a>(e: &'a c::check::CommonEdge<'_>) -> BTreeSet<&'a str> {
    e.logic
        .iter()
        .filter_map(|(x, _)| x.strip_prefix(super::search::END_FACT))
        .collect()
}

fn has_ended(ended: &BTreeSet<&str>, x: &str) -> bool {
    ended.contains(x) || found_for(x).is_some_and(|p| ended.contains(p))
}

/// What every arrival knows (`elab.join.common`): the listed variables
/// every arrival leaves one value, and the facts, in the first arrival's
/// order, each with its proof at each arrival.
pub(super) fn common(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    join: &c::check::CommonJoin<'_>,
) -> c::check::Common {
    let Some((first, others)) = join.edges.split_first() else {
        return c::check::Common::default();
    };
    let defined = common_values(st, join);
    let reading = Reading::of(st, join, first);
    let unchanged = defined.iter().map(|(v, _)| v.as_str()).collect();
    let known = edge_facts(st, join, first, &reading, &unchanged);
    let mut facts = common_facts(k, st, join, &known, &unchanged, &reading);
    for f in value_facts(k, st, join, &defined) {
        // a fact whose statement names what is not in scope after the
        // join (a type parameter's shape, say) is not kept
        if !f.0.any_var(st, &|y| !(join.visible)(y)) && !facts.iter().any(|e| e.0 == f.0) {
            facts.push(f);
        }
    }
    if others.is_empty() {
        Carried::add(k, st, join, reading, known, &mut facts);
    }
    let named = named_proofs(st, join);
    c::check::Common {
        named,
        defined,
        facts,
    }
}

/// What each proof that a `let` names after a form with branches proves
/// there (`fn.contract.tail.branches`): the one proposition that all
/// arrivals prove, read with the form's value in place of the branch's. It
/// speaks of no other place that a branch writes.
fn named_proofs(st: &mut Store, join: &c::check::CommonJoin<'_>) -> Vec<Option<c::Tm>> {
    let count = join.edges.first().map_or(0, |e| e.named.len());
    if count == 0 {
        return vec![];
    }
    let readings: Vec<_> = (join.edges.iter())
        .map(|e| Reading::of(st, join, e))
        .collect();
    let written = |x: &str| join.listed.iter().any(|(v, _)| v == x) && !is_form_value(x);
    (0..count)
        .map(|i| {
            let mut shared = None;
            for (e, reading) in join.edges.iter().zip(&readings) {
                let View::Var { x } = st.tm_view(e.named[i]) else {
                    return None;
                };
                let x = st.name(x);
                let (_, ty) = e.logic.iter().rev().find(|(y, _)| y == x)?;
                // a proof that is a part of a value is defined as that part
                let ty = match ty {
                    c::LogicalTy::Defined { r#type, .. } => r#type,
                    ty => ty,
                };
                let c::LogicalTy::Ty { r#type: prop } = *ty else {
                    return None;
                };
                let prop = reading.read(st, prop);
                if shared.is_some_and(|p| p != prop) || prop.any_var(st, &written) {
                    return None;
                }
                shared = Some(prop);
            }
            shared
        })
        .collect()
}

/// The names in scope at the join statement, as arrival `e` sees them.
fn before<'a>(e: &'a c::check::CommonEdge<'_>) -> BTreeSet<&'a str> {
    let fresh: BTreeSet<usize> = e.fresh.iter().copied().collect();
    e.logic
        .iter()
        .enumerate()
        .filter(|(i, _)| !fresh.contains(i))
        .map(|(_, x)| x.0.as_str())
        .collect()
}

/// What every arrival's value of a listed place shows, beyond a value
/// they all leave it (`elab.join.common`, owner decisions of 2026-12-16):
/// a field `f` every arrival leaves one value `t`, the fact `v.f === t`,
/// proved at each arrival by evaluation; and a term `s` every arrival's
/// value equals by a fact of its own (`s === V(n)` in a `case` arm whose
/// value is `V(n)`), the fact `v === s`, proved by that fact turned
/// around. Both read as the join's name on the left, its value on the
/// right, as the search uses them (`join_values`).
fn value_facts(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    join: &c::check::CommonJoin<'_>,
    defined: &[(String, c::Tm)],
) -> Vec<(c::Tm, Vec<c::Tm>)> {
    let mut out = vec![];
    if join.edges.is_empty() {
        return out;
    }
    'listed: for (v, ty) in &join.listed {
        if defined.iter().any(|d| d.0 == *v) {
            continue;
        }
        // each arrival's value, read through its own definitions
        let mut values = vec![];
        for e in &join.edges {
            let Some((t, _)) = e.contents.iter().find(|c| c.1 == *v) else {
                continue 'listed;
            };
            let defs = definitions(e, &[]);
            values.push(read_through(st, *t, &defs));
        }
        let var = mk::var(st, v);
        // fields every arrival leaves one value
        if let c::LogicalTy::Snap { s } = ty
            && let Some(fields) = k.types().fields_of(st, *s)
        {
            for (f, fs) in fields {
                let mut shared: Option<c::Tm> = None;
                let mut ok = true;
                for (e, t) in join.edges.iter().zip(&values) {
                    let a = field(k.snaps(), st, *t, f);
                    let names = before(e);
                    if a.any_var(st, &|y| !names.contains(y)) || shared.is_some_and(|b| b != a) {
                        ok = false;
                        break;
                    }
                    shared = Some(a);
                }
                if let (true, Some(a)) = (ok, shared) {
                    let ty = mk::shape_ty(st, fs);
                    let Some(level) = k.type_level(st, ty) else {
                        continue;
                    };
                    let at = At { ty, level };
                    let lhs = st.tm(View::Field { t: var, f });
                    let p = at.eq(st, lhs, a);
                    let q = at.refl(st, a);
                    out.push((p, vec![q; join.edges.len()]));
                }
            }
        }
        // a term every arrival's value equals by a fact of its own
        let first = &join.edges[0];
        let names = before(first);
        let mut candidates: Vec<(c::Tm, At)> = vec![];
        for &i in &first.fresh {
            let (_, c::LogicalTy::Ty { r#type }) = &first.logic[i] else {
                continue;
            };
            if let Some((level, [ty, s, u])) = eq_at(st, *r#type)
                && u == values[0]
                && !s.any_var(st, &|y| !names.contains(y))
                && !candidates.iter().any(|c| c.0 == s)
            {
                candidates.push((s, At { ty, level }));
            }
        }
        for (s, at) in candidates {
            let mut proofs = vec![];
            for (e, t) in join.edges.iter().zip(&values) {
                let proof = e.fresh.iter().find_map(|&i| match &e.logic[i] {
                    (h, c::LogicalTy::Ty { r#type }) => match eq_at(st, *r#type) {
                        Some((_, [_, a, b])) if a == s && b == *t => Some(h.clone()),
                        _ => None,
                    },
                    _ => None,
                });
                let proof = proof.map(|h| {
                    let h = mk::var(st, &h);
                    at.along(s, *t, h).back(st).h
                });
                match proof {
                    Some(q) => proofs.push(q),
                    None if *t == s => proofs.push(at.refl(st, s)),
                    None => break,
                }
            }
            if proofs.len() == join.edges.len() {
                let p = at.eq(st, var, s);
                out.push((p, proofs));
            }
        }
    }
    out
}

/// The facts every arrival knows, in the first arrival's order, each with
/// its proof at each arrival. A fact is kept only if it is a proposition:
/// a logical variable of some type is not a fact. The first arrival's are
/// checked to be: the rest must be the same term. They are `known`.
fn common_facts(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    join: &c::check::CommonJoin<'_>,
    known: &[Known],
    unchanged: &HashSet<&str>,
    first_reading: &Reading,
) -> Vec<(c::Tm, Vec<c::Tm>)> {
    let Some((first, others)) = join.edges.split_first() else {
        return vec![];
    };
    let in_scope = |st: &Store, f: &Known| !f.read.any_var(st, &|y| !(join.visible)(y));
    // Intersect before asking the kernel. In particular a branch's
    // guard rarely survives the other edge. Keep all first-edge witnesses
    // until we know which ones prove propositions in that context.
    let mut candidates = vec![];
    for f in known {
        if in_scope(st, f) {
            candidates.push((f.read, vec![mk::var(st, &f.name)], f.stated));
        }
    }
    let exclusions = |st: &mut Store, facts: &[Known], reading: &Reading| {
        let mut out = vec![];
        for f in facts.iter().filter(|f| {
            f.name
                .strip_prefix('$')
                .is_some_and(|n| n.starts_with(REMAINING))
        }) {
            let h = mk::var(st, &f.name);
            for (p, q) in super::search::exclusions(k, st, h, f.stated) {
                let read = reading.read(st, p);
                if !read.any_var(st, &|y| !(join.visible)(y)) {
                    out.push((read, q, p));
                }
            }
        }
        out
    };
    for (p, q, stated) in exclusions(st, known, first_reading) {
        candidates.push((p, vec![q], stated));
    }
    for e in others {
        if candidates.is_empty() {
            break;
        }
        let reading = Reading::of(st, join, e);
        let mut here: HashMap<c::Tm, c::Tm> = HashMap::new();
        let facts = edge_facts(st, join, e, &reading, unchanged);
        for (p, q, _) in exclusions(st, &facts, &reading) {
            here.insert(p, q);
        }
        for f in facts.into_iter().rev() {
            if in_scope(st, &f) {
                here.insert(f.read, mk::var(st, &f.name));
            }
        }
        candidates.retain_mut(|(p, qs, _)| match here.get(p) {
            Some(q) => {
                qs.push(*q);
                true
            }
            None => false,
        });
    }
    let mut shared: Vec<(c::Tm, Vec<c::Tm>)> = vec![];
    let mut seen = HashSet::new();
    for (p, proofs, stated) in candidates {
        if !seen.contains(&p) && is_proposition(k, st, first, stated) {
            seen.insert(p);
            shared.push((p, proofs));
        }
    }
    shared
}

/// Whether `t` is a proposition where arrival `e` stands.
fn is_proposition(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    e: &c::check::CommonEdge<'_>,
    t: c::Tm,
) -> bool {
    let prop = c::LogicalTy::Ty {
        r#type: mk::sort(st, 0),
    };
    k.has_type(st, e.logic, &t, &prop)
}

/// The values made on the way of a join's one arrival (`elab.join.common`),
/// such as the result `r` of the call in `while !small(v) { .. }`: what is
/// known there of `v` is known through `r`, so the join takes `r` too.
struct Carried<'a> {
    join: &'a c::check::CommonJoin<'a>,
    reading: Reading,
    /// The type of each name made on the way that may be carried.
    types: HashMap<&'a str, c::Tm>,
    /// The parameter each name of the arrival is after the join.
    after: Vec<(String, c::Tm)>,
}

impl<'a> Carried<'a> {
    /// Add to `facts` those of the arrival's, which are `known`, that name
    /// what was made on its way, each after the values it names.
    fn add(
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        join: &'a c::check::CommonJoin<'a>,
        reading: Reading,
        known: Vec<Known>,
        facts: &mut Vec<(c::Tm, Vec<c::Tm>)>,
    ) {
        let e = &join.edges[0];
        let types = carriable(st, join, e);
        let named = tied_to_scope(st, join, &types, known);
        if named.is_empty() {
            return;
        }
        let after = found_already(st, join.name, facts);
        let mut carried = Carried {
            join,
            reading,
            types,
            after,
        };
        for f in named {
            if is_proposition(k, st, e, f.stated) {
                carried.param(st, &f.name, facts);
            }
        }
    }

    /// The parameter that `x`, a name of the arrival, is after the join,
    /// added to `facts` after what its type names. `None` if its type names
    /// what cannot be carried.
    fn param(
        &mut self,
        st: &mut Store,
        x: &str,
        facts: &mut Vec<(c::Tm, Vec<c::Tm>)>,
    ) -> Option<()> {
        if self.after.iter().any(|a| a.0 == x) {
            return Some(());
        }
        let t = self.types.get(x).copied()?;
        let t = self.reading.read(st, t);
        for y in names(st, t) {
            if !(self.join.visible)(&y) {
                self.param(st, &y, facts)?;
            }
        }
        let t = t.subst(st, &self.after);
        let name = c::fill::found_name(self.join.name, facts.len());
        let value = mk::var(st, x);
        facts.push((t, vec![value]));
        let after = mk::var(st, &name);
        self.after.push((x.to_owned(), after));
        Some(())
    }
}

/// The names made on the way of arrival `e` that the join may take, each
/// with its type. What a place held at the top of a loop's last iteration
/// is the loop's own, and a primitive result is read as its definition.
fn carriable<'a>(
    st: &mut Store,
    join: &c::check::CommonJoin<'_>,
    e: &'a c::check::CommonEdge<'_>,
) -> HashMap<&'a str, c::Tm> {
    let ended = ended(e);
    let mut types = HashMap::new();
    for &i in &e.fresh {
        let (x, a) = &e.logic[i];
        let t = match a {
            c::LogicalTy::Ty { r#type } => *r#type,
            c::LogicalTy::Snap { s } => mk::shape_ty(st, *s),
            c::LogicalTy::None | c::LogicalTy::Defined { .. } => continue,
        };
        if !has_ended(&ended, x) && !join.iteration.contains(&x.as_str()) {
            types.insert(x.as_str(), t);
        }
    }
    types
}

/// Of the facts `known` at a join's one arrival, those that name a value
/// made on its way and tell the code after the join something: the fact
/// names something in scope there too, or a value that such a fact names.
/// The `None` that ends a `for` loop is a value with no such fact.
fn tied_to_scope(
    st: &Store,
    join: &c::check::CommonJoin<'_>,
    types: &HashMap<&str, c::Tm>,
    known: Vec<Known>,
) -> Vec<Known> {
    let mut tied: BTreeSet<String> = BTreeSet::new();
    let mut named: Vec<(Known, BTreeSet<String>)> = vec![];
    for f in known {
        let mut made = names(st, f.read);
        let all = made.len();
        made.retain(|y| !(join.visible)(y));
        if made.is_empty() || !made.iter().all(|y| types.contains_key(y.as_str())) {
            continue;
        }
        if made.len() < all {
            tied.extend(made.iter().cloned());
        }
        named.push((f, made));
    }
    loop {
        let before = tied.len();
        for (_, made) in &named {
            if !made.is_disjoint(&tied) {
                tied.extend(made.iter().cloned());
            }
        }
        if tied.len() == before {
            break;
        }
    }
    named.retain(|(_, made)| !made.is_disjoint(&tied));
    named.into_iter().map(|(f, _)| f).collect()
}

/// The facts found for a join with one arrival, by their names there, each
/// with the parameter it is.
fn found_already(
    st: &mut Store,
    join: &str,
    facts: &[(c::Tm, Vec<c::Tm>)],
) -> Vec<(String, c::Tm)> {
    let mut out = vec![];
    for (n, (_, proofs)) in facts.iter().enumerate() {
        if let [proof] = proofs[..]
            && let View::Var { x } = st.tm_view(proof)
        {
            let x = st.name(x).to_owned();
            let parameter = mk::var(st, &c::fill::found_name(join, n));
            out.push((x, parameter));
        }
    }
    out
}

/// The variables in `t`.
fn names(st: &Store, t: c::Tm) -> BTreeSet<String> {
    let found = std::cell::RefCell::new(BTreeSet::new());
    t.any_var(st, &|y| {
        found.borrow_mut().insert(y.to_owned());
        false
    });
    found.into_inner()
}
