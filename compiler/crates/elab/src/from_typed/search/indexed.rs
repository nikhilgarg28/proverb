//! Recover a payload equation from two observations of an indexed
//! constructor. All steps are equalities of models. They cannot supply
//! a missing tag or a proof of ownership.
use super::super::{holes::instantiate, linear};
use super::*;
use c::TmTree as T;
use c::tree::{bound, eq};

struct Read<'a> {
    element: &'a T,
    list: &'a T,
    index: &'a T,
    proof: &'a T,
    model: &'a T,
}

impl<'a> Read<'a> {
    fn of(model: &'a T) -> Option<Self> {
        // Concrete models use a Model node. A type parameter's model
        // applies its dictionary projection to the same checked read.
        let (T::Model { t, .. } | T::App { a: t, .. }) = model else {
            return None;
        };
        let ("List.get", [], args) = spine(t)? else {
            return None;
        };
        let [element, list, index, proof] = args[..] else {
            return None;
        };
        Some(Self {
            element,
            list,
            index,
            proof,
            model,
        })
    }

    fn bound(&self, index: T) -> T {
        let length = apps(
            konst("List.length"),
            [self.element.clone(), self.list.clone()],
        );
        apps(konst("Nat.le"), [apps(konst("Nat.succ"), [index]), length])
    }

    // Transport "read i = v" along i = j. Quantify over the proof
    // argument so that the motive is well-typed even at a fresh index.
    fn at(&self, statement: &T, fact: &T, target: &Read<'_>, indices: &T) -> Option<T> {
        let context = abstract_term(statement, self.model, 0)?;
        let mut read = self.model.clone();
        let (T::Model { t, .. } | T::App { a: t, .. }) = &mut read else {
            unreachable!()
        };
        **t = apps(
            konst("List.get"),
            [self.element.clone(), self.list.clone(), bound(2), bound(0)],
        );
        let motive = T::Pi {
            domain: Box::new(self.bound(bound(1))),
            body: Box::new(instantiate(&context, &read)),
        };
        let base = T::Lam {
            domain: Box::new(self.bound(self.index.clone())),
            body: Box::new(fact.clone()),
        };
        Some(apps(
            forward(
                &konst("Nat"),
                self.index,
                target.index,
                indices,
                motive,
                base,
            ),
            [target.proof.clone()],
        ))
    }
}

fn sides(statement: &T) -> Option<[&T; 3]> {
    let ("Eq", [1], args) = spine(statement)? else {
        return None;
    };
    args.try_into().ok()
}

// Only expand statements which observe an actual indexed model.
// Proof arguments in unrelated facts can be very large.
fn observes_read(st: &Store, id: c::Tm) -> bool {
    let (head, args) = mk::spine(st, id);
    if mk::as_const(st, head) != Some("Eq") || args.len() != 3 {
        return false;
    }
    let (View::Model { t, .. } | View::App { a: t, .. }) = st.tm_view(args[1]) else {
        return false;
    };
    mk::as_const(st, mk::spine(st, t).0) == Some("List.get")
}

// A candidate observation or frame must be a bounded fact about
// an indexed model. Postpone proving the bound until the caller has
// inspected both sides of its conclusion.
fn bounded(st: &Store, id: c::Tm, index: &T) -> Option<(T, T)> {
    let View::Pi { body, .. } = st.tm_view(id) else {
        return None;
    };
    let View::Pi { body, .. } = st.tm_view(body) else {
        return None;
    };
    if !observes_read(st, body) {
        return None;
    }
    let T::Pi { domain, body } = c::tree::tree(st, id) else {
        return None;
    };
    if *domain != konst("Nat") {
        return None;
    }
    let T::Pi { domain, body } = instantiate(&body, index) else {
        return None;
    };
    numeric_bound(&domain).then_some((*domain, *body))
}

// For a returned array the observation is quantified over the output
// index. For an accessor returning a single payload it is already ground.
fn output_index(t: &T) -> Option<&T> {
    if let Some(read) = Read::of(t) {
        return Some(read.index);
    }
    let get = match spine(t)? {
        ("PSigma.fst", [1, 0], args) if args.len() == 3 => args[2],
        _ => t,
    };
    let ("List.get", [], args) = spine(get)? else {
        return None;
    };
    args.get(2).copied()
}

fn observation(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    id: c::Tm,
    proof: T,
    lhs: &T,
) -> Option<(T, T)> {
    if observes_read(st, id) {
        return Some((c::tree::tree(st, id), proof));
    }
    let index = output_index(lhs)?;
    let (domain, body) = bounded(st, id, index)?;
    let [_, _, value] = sides(&body)?;
    if Read::of(value).is_some() {
        return None;
    }
    let h = bound_proof(k, st, l, &domain)?;
    Some((instantiate(&body, &h), apps(proof, [index.clone(), h])))
}

// Specialize a bounded equality about the current read. A fact about
// a different array must not start a search for its index bound.
fn specialize(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    id: c::Tm,
    fact: T,
    read: &Read<'_>,
) -> Option<(T, T)> {
    let (domain, body) = bounded(st, id, read.index)?;
    let [_, from, _] = sides(&body)?;
    if Read::of(from)?.list != read.list {
        return None;
    }
    let h = bound_proof(k, st, l, &domain)?;
    let equation = instantiate(&body, &h);
    let [_, from, _] = sides(&equation)?;
    if !same(k, st, l, from, read.model) {
        return None;
    }
    Some((equation, apps(fact, [read.index.clone(), h])))
}

/// An invariant may state a payload equation throughout an interval.
/// It still holds at an index that a later frame preserved. Each
/// premise must cover that very index in its own snapshot.
pub(super) fn preserved(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &T,
) -> Option<T> {
    let [ty, latest, want] = sides(goal)?;
    Read::of(latest)?;
    let mut current = latest.clone();
    let mut evidence = None;
    for (x, a) in l.iter().rev() {
        let Some(id) = prop_id(a) else { continue };
        let read = Read::of(&current)?;
        let Some((equation, at)) = specialize(k, st, l, id, c::tree::var(x), &read) else {
            continue;
        };
        let [old_ty, from, to] = sides(&equation)?;
        if old_ty != ty {
            continue;
        }
        let matches = same(k, st, l, to, want);
        if !matches && Read::of(to).is_none() {
            continue;
        }
        let chain = match evidence {
            None => at,
            Some(previous) => forward(
                ty,
                from,
                to,
                &at,
                eq(ty.clone(), latest.clone(), bound(1)),
                previous,
            ),
        };
        if matches {
            return Some(chain);
        }
        current = to.clone();
        evidence = Some(chain);
    }
    None
}

/// A step's postcondition often names the input at a cursor. A
/// quantified postcondition names the same input at a fresh index.
/// Rewrite only the observed model, proving that both indices agree.
pub(super) fn at_equal_index(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &T,
) -> Option<T> {
    let [_, _, rhs @ T::App { a, .. }] = sides(goal)? else {
        return None;
    };
    // The result may be observed directly or inside a constructor
    // whose postcondition names the just-written value.
    let (want, target) = if let Some(read) = Read::of(a) {
        (rhs, read)
    } else {
        let T::App { a: input, .. } = a.as_ref() else {
            return None;
        };
        (a.as_ref(), Read::of(input)?)
    };
    for (x, a) in l.iter().rev() {
        let Some(id) = prop_id(a) else { continue };
        let (head, args) = mk::spine(st, id);
        if mk::as_const(st, head) != Some("Eq") || args.len() != 3 {
            continue;
        }
        let statement = c::tree::tree(st, id);
        let Some([ty, value, prior_result @ T::App { a, .. }]) = sides(&statement) else {
            continue;
        };
        let Some(prior) = Read::of(a) else { continue };
        if target.list != prior.list || target.index == prior.index {
            continue;
        }
        let projected = instantiate(&abstract_term(prior_result, prior.model, 0)?, target.model);
        if !same(k, st, l, &projected, want) {
            continue;
        }
        let base = instantiate(&abstract_term(goal, want, 0)?, value);
        let Some(proof) = fact_t(k, st, l, &base).or_else(|| reflexivity(k, st, l, &base)) else {
            continue;
        };
        let indices = eq(konst("Nat"), prior.index.clone(), target.index.clone());
        if let Some(p) =
            fact_t(k, st, l, &indices).or_else(|| linear::prove(k, st, l, &indices).ok())
        {
            let at = prior.at(&statement, &c::tree::var(x), &target, &p)?;
            return Some(forward(
                ty,
                value,
                want,
                &at,
                abstract_term(goal, want, 1)?,
                proof,
            ));
        }
    }
    None
}

/// Follow frame equalities backwards in context order. Each step
/// consumes one earlier fact. No recursive search for array equations.
pub(super) fn payload(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &T,
) -> Option<T> {
    let [_, lhs, rhs] = sides(goal)?;
    for (n, (x, a)) in l.iter().enumerate().rev() {
        let Some(id) = prop_id(a) else {
            continue;
        };
        let Some((observation, mut evidence)) = observation(k, st, l, id, c::tree::var(x), lhs)
        else {
            continue;
        };
        let Some([ty, latest, value]) = sides(&observation) else {
            continue;
        };
        let Some(ctor) = CtorValue::of(k, st, l, value) else {
            continue;
        };
        if !ctor.fields.iter().any(|f| same(k, st, l, lhs, f)) {
            continue;
        }
        let mut current = latest.clone();

        for (name, a) in l[..n].iter().rev() {
            let Some(id) = prop_id(a) else { continue };
            let read = Read::of(&current)?;
            let fact = c::tree::var(name);
            // Earlier facts can describe a whole interval of payloads
            // just as the frame can describe an interval of equal reads.
            let (earlier, fact) = if observes_read(st, id) {
                (c::tree::tree(st, id), fact)
            } else if let Some(known) = specialize(k, st, l, id, fact, &read) {
                known
            } else {
                continue;
            };
            let [old_ty, before, old] = sides(&earlier)?;
            let prior = Read::of(before)?;
            if ty != old_ty || prior.list != read.list {
                continue;
            }
            if Read::of(old).is_some() && same(k, st, l, before, &current) {
                evidence = forward(
                    ty,
                    before,
                    old,
                    &fact,
                    eq(ty.clone(), bound(1), value.clone()),
                    evidence,
                );
                current = old.clone();
                continue;
            }
            if CtorValue::of(k, st, l, old)
                .is_none_or(|c| !c.fields.iter().any(|f| same(k, st, l, rhs, f)))
            {
                continue;
            }
            let at = if same(k, st, l, before, &current) {
                fact
            } else {
                let indices = eq(konst("Nat"), prior.index.clone(), read.index.clone());
                let Some(h) = counter_bound(k, st, l, &indices)
                    .or_else(|| linear::prove(k, st, l, &indices).ok())
                else {
                    continue;
                };
                prior.at(&earlier, &fact, &read, &h)?
            };
            let proof = forward(
                ty,
                &current,
                value,
                &evidence,
                eq(ty.clone(), bound(1), old.clone()),
                at,
            );
            let equation = eq(ty.clone(), value.clone(), old.clone());
            for (p, field) in injections_of(k, st, l, vec![(proof, equation)]) {
                if same(k, st, l, &field, goal) {
                    return Some(p);
                }
            }
        }
    }
    None
}
