//! A concrete member exposes the signature it wrote. The dictionary
//! exposes the trait's signature. Transport evidence at that boundary
//! only, using the same checked equations as an explicit opening.
use super::{
    c,
    holes::shift,
    opening::{Opening, folds},
    t,
};
use c::TmTree as Term;
use proverb_core::chapter13::List;
use std::sync::Arc;

pub(super) fn name(path: &str) -> String {
    format!("$contract {path}")
}

/// Whether a signature opens a logic fn in one of its propositions.
pub(super) fn has_open_contract(d: &t::TypedDecl) -> bool {
    let opened = |ty| matches!(d.ty(ty), t::Ty::Proof(p) if opens(d.term(*p)));
    match &d.kind {
        t::DeclKind::LogicFn(f) => {
            opened(f.ret)
                || f.params
                    .iter()
                    .any(|p| opened(f.locals[p.local.0 as usize].ty))
                || f.needs.iter().any(|n| opened(n.ty))
        }
        t::DeclKind::Fn(f) => {
            f.gives.iter().any(|g| opened(g.ty)) || f.needs.iter().any(|n| opened(n.ty))
        }
        _ => false,
    }
}

/// Whether `e` holds an `unfold!` outside any binder of its own, where it
/// can be written back as the call the trait states.
fn opens(e: &t::Expr) -> bool {
    use t::ExprKind as K;
    match &e.kind {
        K::Unfold { .. } => true,
        K::LogicOp { args, .. }
        | K::Call { args, .. }
        | K::Tuple(args)
        | K::Variant { fields: args, .. } => args.iter().any(opens),
        K::Struct { fields, base } => {
            fields.iter().any(|(_, e)| opens(e)) || base.as_deref().is_some_and(opens)
        }
        K::Model(e) | K::Field { base: e, .. } | K::Use { place: e, .. } => opens(e),
        _ => false,
    }
}

/// The openings of `path`'s signature that its trait can state as calls:
/// those of the logic members of the same implementation, or of one that
/// meets a supertrait for it (`gen.trait.contract.restate`). Any other
/// `unfold!` is the trait's too.
fn own<'s>(
    env: &super::Env,
    path: &str,
    sites: impl IntoIterator<Item = &'s Opening>,
) -> Vec<&'s Opening> {
    let owner = |path: &str| path.rsplit_once("::").map(|(owner, _)| owner.to_owned());
    let Some(own) = owner(path) else {
        return vec![];
    };
    let supers = env.supers_met.get(&own).map_or(&[][..], |s| s);
    sites
        .into_iter()
        .filter(|o| {
            super::opening::spine(&o.call)
                .and_then(|(f, _, _)| owner(f))
                .is_some_and(|f| f == own || supers.contains(&f))
        })
        .collect()
}

pub(super) type Calls<A> = Vec<Option<(String, Vec<A>)>>;

/// Identify a contract entry by direction and position. Two predicates
/// can have identical bodies but require different opening equations.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Slot {
    Need(usize),
    Give(usize),
}

pub(super) type Sites = std::collections::BTreeMap<Slot, Vec<Opening>>;

/// What a contract predicate is applied to: a logical parameter or result,
/// or the model of an input, a final value, the result or a part of it.
/// Keep positions across the interface, never the trait's local names or
/// its abstract model functions.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(super) enum Input {
    Param(usize),
    /// The final value of a parameter.
    Final(usize),
    /// A logical parameter, counted from the last: an implementation's own
    /// come before its member's.
    Logical(usize),
    LogicalResult(usize),
    Result,
    Part(usize),
    /// The final value of the place that is the result, or a part of it.
    FinalResult,
    FinalPart(usize),
    /// The snapshot of a value, `snap!(..)`, and not its model.
    Snapshot(Box<Input>),
}

/// The logic member that each entry of a trait member's contract calls, as
/// the path of its declaration, with what it is applied to: a member of
/// the trait, or of a supertrait of it for the same `Self`.
pub(super) fn contract_calls(
    tys: &super::Types<'_>,
    f: &t::FnDecl,
    tr: &t::TraitDecl,
    owner: &t::TypedDecl,
) -> Calls<Input> {
    use t::ExprKind as K;
    let d = tys.d;
    let input = |e: &t::Expr| {
        let place = |mut e: &t::Expr| {
            while let K::Model(p) | K::Use { place: p, .. } = &e.kind {
                e = p;
            }
            let index = |x| f.params.iter().position(|p| p.local == x);
            let among = |xs: &[t::LocalId], x| xs.iter().position(|y| *y == x);
            match e.kind {
                K::Local(x) if Some(x) == f.result => Some(Input::Result),
                K::Local(x) => index(x)
                    .map(Input::Param)
                    .or_else(|| {
                        let i = f.generic.iter().rev().position(|(y, _)| *y == x)?;
                        Some(Input::Logical(i))
                    })
                    .or_else(|| among(&f.logical_results, x).map(Input::LogicalResult))
                    .or_else(|| among(&f.result_parts, x).map(Input::Part)),
                K::Final(x) if Some(x) == f.result => Some(Input::FinalResult),
                K::Final(x) => index(x)
                    .map(Input::Final)
                    .or_else(|| among(&f.result_parts, x).map(Input::FinalPart)),
                _ => None,
            }
        };
        match &e.kind {
            K::Snap(inner) => place(inner).map(|x| Input::Snapshot(Box::new(x))),
            _ => place(e),
        }
    };
    tys.contract_needs(f)
        .into_iter()
        .map(|n| n.ty)
        .chain(logical_gives(tys, f).map(|g| g.ty))
        .map(|ty| {
            let t::Ty::Proof(id) = d.ty(ty) else {
                return None;
            };
            let K::Call {
                callee,
                args,
                needs,
            } = &d.term(*id).kind
            else {
                return None;
            };
            if !needs.is_empty() {
                return None;
            }
            let member = d.path_of(callee.item);
            let (of, _) = member.rsplit_once("::")?;
            // a trait whose logic does not lower says so itself
            if !tys.env.interfaces.contains_key(of) {
                return None;
            }
            let own = || tr.members.iter().any(|(_, p)| owner.path_of(*p) == member);
            let inherited = || {
                matches!(callee.types.first().map(|t| d.ty(*t)),
                    Some(t::Ty::Param(x)) if x == "Self")
                    && ((tr.supertraits.iter()).any(|b| owner.path_of(b.r#trait) == of)
                        || tys.env.supers_of(owner.path_of(owner.path)).contains(&of))
            };
            if !own() && !inherited() {
                return None;
            }
            Some((
                member.to_string(),
                callee
                    .logical
                    .iter()
                    .chain(args)
                    .map(input)
                    .collect::<Option<_>>()?,
            ))
        })
        .collect()
}

/// The entries of `gives` that stay logical in Core: a value is a part of
/// the result (`fn.contract.entries`).
fn logical_gives<'f>(
    tys: &'f super::Types<'_>,
    f: &'f t::FnDecl,
) -> impl Iterator<Item = &'f t::Give> {
    f.gives
        .iter()
        .filter(|g| g.mode.is_val() && !tys.value_entry(g.ty))
}

/// Which logical entries of an implementation's `gives` are written out,
/// by position: those that do not call one of its own members.
pub(super) fn written_out(
    tys: &super::Types<'_>,
    f: &t::FnDecl,
    members: &std::collections::BTreeMap<String, String>,
) -> u64 {
    let calls_member = |ty| {
        matches!(tys.d.ty(ty), t::Ty::Proof(p)
            if matches!(&tys.d.term(*p).kind, t::ExprKind::Call { callee, .. }
                if members.values().any(|m| m == tys.d.path_of(callee.item))))
    };
    logical_gives(tys, f)
        .take(64)
        .enumerate()
        .filter(|(_, g)| !calls_member(g.ty))
        .fold(0, |open, (i, _)| open | 1 << i)
}

/// What the logic member `pred` of an implementation that meets a supertrait
/// takes first, for the implementation of the function at hand: as the
/// witness of that supertrait applies it. `None` for its own members.
fn inherited_args(tys: &super::Types<'_>, pred: &str) -> Option<Vec<Term>> {
    let (own, _) = tys.d.path_of(tys.d.path).rsplit_once("::")?;
    let met = tys.env.super_witnesses.get(own)?;
    met.iter().find_map(|(_, witness)| {
        let (_, _, fields) = super::opening::spine(witness)?;
        fields.into_iter().find_map(|field| {
            let (head, _, args) = super::opening::spine(field)?;
            (head == pred).then(|| args.into_iter().cloned().collect())
        })
    })
}

pub(super) fn instantiate(
    tys: &super::Types<'_>,
    f: &t::FnDecl,
    names: &[String],
    st: &mut super::Store,
    sig: &c::FnSig,
    calls: &Calls<Input>,
    opened: &mut Sites,
) -> super::R<()> {
    let node = tys.d.node;
    // Proof parameters precede needs, and logical results precede gives.
    let entries = sig
        .needs
        .iter()
        .enumerate()
        .skip(sig.needs.len().saturating_sub(tys.contract_needs(f).len()))
        .map(|(i, n)| (Slot::Need(i), &n.ty))
        .chain(
            sig.gives
                .iter()
                .enumerate()
                .skip(sig.results)
                .take(logical_gives(tys, f).count())
                .map(|(i, (_, ty))| (Slot::Give(i), ty)),
        );
    let local = |x: t::LocalId| Term::Var {
        x: names[x.0 as usize].clone(),
    };
    let result = Term::Var {
        x: sig.result.clone(),
    };
    let layout = tys.accessor_parts(st, f)?;
    let parts = tys.result_part_terms(f, names, &layout, &sig.result);
    let final_result = c::kernel::final_name(&sig.result);
    let final_parts = tys.result_part_terms(f, names, &layout, &final_result);
    let result_final = Term::Var { x: final_result };
    for (call, (slot, ty)) in calls.iter().zip(entries) {
        let (Some((pred, args)), c::LogicalTy::Ty { r#type }) = (call, ty) else {
            continue;
        };
        // The implementation's own parameters come first in each of its
        // members, a run-time type parameter as the variables that Core's
        // scope gives it (`Env::runtime_params`). A member of what meets a
        // supertrait takes that implementation's, at the types it is
        // selected for.
        let types: Vec<_> = match inherited_args(tys, pred) {
            Some(args) => args,
            None => (tys.own_generic_vars(pred).into_iter())
                .map(|x| Term::Var { x })
                .collect(),
        };
        let mut actual = types.clone();
        // then its logical parameters
        let arity = tys.definition(pred).map_or(0, |def| def.parameters.len());
        actual.extend(
            f.generic
                .iter()
                .map(|(x, _)| *x)
                .take(arity.saturating_sub(types.len() + args.len()))
                .map(local),
        );
        for arg in args {
            let missing = || super::unsupported(node, "a restatement missing a parameter");
            // The result bound whole, or as the one part of it.
            let whole = |parts: &[(t::LocalId, Term)], result: &Term| {
                let part = parts.iter().find(|(x, _)| Some(*x) == f.result);
                (f.ret, part.map_or(result, |(_, v)| v).clone())
            };
            let part = |parts: &[(t::LocalId, Term)], i: usize| {
                let x = f.result_parts.get(i)?;
                let (_, v) = parts.iter().find(|(y, _)| y == x)?;
                Some((f.locals[x.0 as usize].ty, v.clone()))
            };
            let (arg, snapshot) = match arg {
                Input::Snapshot(x) => (&**x, true),
                _ => (arg, false),
            };
            let (ty, value) = match *arg {
                Input::Logical(i) => {
                    let Some((x, _)) = f.generic.iter().rev().nth(i) else {
                        return missing();
                    };
                    actual.push(local(*x));
                    continue;
                }
                Input::LogicalResult(i) => {
                    let Some(x) = f.logical_results.get(i) else {
                        return missing();
                    };
                    actual.push(local(*x));
                    continue;
                }
                Input::Result => whole(&parts, &result),
                Input::FinalResult => whole(&final_parts, &result_final),
                Input::Part(i) => match part(&parts, i) {
                    Some(at) => at,
                    None => return missing(),
                },
                Input::FinalPart(i) => match part(&final_parts, i) {
                    Some(at) => at,
                    None => return missing(),
                },
                Input::Param(i) => {
                    let Some(p) = f.params.get(i) else {
                        return missing();
                    };
                    (p.ty, local(p.local))
                }
                Input::Final(i) => {
                    let Some(p) = f.params.get(i) else {
                        return missing();
                    };
                    let x = c::kernel::final_name(&names[p.local.0 as usize]);
                    (p.ty, Term::Var { x })
                }
                Input::Snapshot(_) => return missing(),
            };
            actual.push(match snapshot {
                true => value,
                false => tys.model_of(node, ty, value)?,
            });
        }
        let prop = c::tree::tree(st, *r#type);
        if let Some(site) = written(tys, node, pred, &actual, &prop)? {
            opened.entry(slot).or_default().push(site);
        }
    }
    Ok(())
}

/// Only the trait can nominate a predicate to open. Retain the original
/// arguments under the same de Bruijn binders as the implementation.
/// An unrelated predicate with an identical body is never a candidate.
pub(super) fn calls(
    mut ty: &Term,
    members: &std::collections::BTreeMap<String, String>,
) -> Calls<Term> {
    // The predicate's arguments can themselves call other members
    // (for example valid(join(a, b))). Close those field references
    // using the same implementation as the predicate.
    let fields: Vec<_> = members
        .iter()
        .map(|(m, path)| (super::logic::field_var(m), c::tree::c(path, &[])))
        .collect();
    let call = |mut t: &Term| {
        let mut args = vec![];
        while let Term::App { f, a } = t {
            args.push(a.subst(&fields));
            t = f;
        }
        let Term::Var { x } = t else {
            return None;
        };
        let path = members
            .iter()
            .find(|(m, _)| super::logic::field_var(m) == *x)?
            .1;
        args.reverse();
        Some((path.clone(), args))
    };
    let mut result = vec![];
    while let Term::Pi { domain, body } = ty {
        result.push(call(domain));
        ty = body;
    }
    result.push(call(ty));
    result
}

/// A written-out proposition is a restatement only at the exact arguments
/// of the trait application (gen.trait.contract.restate). The kernel checks
/// the equation and the adapter independently of this comparison.
pub(super) fn written(
    tys: &super::Types<'_>,
    node: t::NodeId,
    path: &str,
    args: &[Term],
    prop: &Term,
) -> super::R<Option<Opening>> {
    let head = c::tree::c(path, &[]);
    let call = c::tree::apps(head.clone(), args.iter().cloned());
    if call == *prop {
        return Ok(None);
    }
    // The same predicate at arguments spelled another way (a member of a
    // `where` bound's trait named through the implementation that meets
    // it): no opening; the kernel converts the arguments.
    let mut written_head = prop;
    while let Term::App { f, .. } = written_head {
        written_head = f;
    }
    if *written_head == head {
        return Ok(None);
    }
    let Some(def) = tys.definition(path) else {
        return super::unsupported(node, "a restatement awaiting its predicate");
    };
    if !def.opaque || def.recursive || def.parameters.len() != args.len() {
        return Ok(None);
    }
    // The same projection can appear as a model recursor in the
    // equation and as a field of a snapshot in the written contract.
    // Give Eq.rec the written proposition as its endpoint. Checking its
    // equation then requires kernel conversion at precisely these args.
    let body = prop.clone();
    let eq = proverb_core::proof_kernel::unfold::equation_name(path);
    let proof = c::tree::apps(c::tree::c(&eq, &[]), args.iter().cloned());
    Ok(Some(Opening {
        call,
        body,
        ty: Some(Term::Sort { u: 0.into() }),
        level: 1.into(),
        proof,
    }))
}

pub(super) fn logical(
    env: &super::Env,
    path: &str,
    binders: &[(String, Term)],
    domains: &[Term],
    opened: &[Vec<Opening>],
    ret: &Term,
    result: &[Opening],
) -> (Term, Term) {
    let mut args = vec![];
    let mut abstract_domains = vec![];
    for (i, (ty, sites)) in domains.iter().zip(opened).enumerate() {
        let arg = Term::Bound {
            i: (domains.len() - i - 1) as u32,
        };
        let steps = folds(ty, own(env, path, sites));
        // The equations were formed before binding this parameter.
        let up = |v| shift(v, (domains.len() - i) as u32);
        args.push(steps.iter().rev().fold(arg, |arg, step| {
            let step = Opening {
                call: up(&step.call),
                body: up(&step.body),
                ty: step.ty.as_ref().map(up),
                level: step.level.clone(),
                proof: up(&step.proof),
            };
            step.open(&arg)
        }));
        abstract_domains.push(steps.last().map_or(ty, |s| &s.call).clone());
    }
    let vars = binders.iter().map(|(x, _)| Term::Var { x: x.clone() });
    let steps = folds(ret, own(env, path, result));
    let mut value = c::tree::apps(c::tree::c(path, &[]), vars.chain(args));
    value = steps.iter().fold(value, |v, step| step.fold(&v));
    let mut ty = steps.last().map_or(ret, |s| &s.call).clone();
    for d in abstract_domains.into_iter().rev() {
        ty = Term::Pi {
            domain: Arc::new(d.clone()),
            body: Arc::new(ty),
        };
        value = Term::Lam {
            domain: Arc::new(d.clone()),
            body: Arc::new(value),
        };
    }
    (ty, value)
}

#[derive(Debug, Clone, PartialEq)]
pub(super) struct Adapter {
    pub sig: c::FnSig,
    pub body: c::SharedBody,
    pub origins: super::ContractOrigins,
}

/// The call of `path` at its own type and logical parameters, as a function
/// with the same parameters makes it.
pub(super) fn own_call(st: &mut super::Store, path: &str, sig: &c::FnSig) -> c::Target {
    let mut term = |x: &str| c::tree::id(st, &Term::Var { x: x.into() });
    c::Target {
        callee: c::Callee::Fn { g: path.into() },
        types: sig
            .type_params
            .iter()
            .map(|p| match p.r#const {
                true => c::Ty::Const {
                    arg: c::Len::Param { name: p.name },
                },
                false => c::Ty::Param { name: p.name },
            })
            .collect(),
        indices: sig.generic.iter().map(|(x, _)| term(x)).collect(),
        // each bound by itself (`core.check.evidence`)
        evidence: sig
            .type_params
            .iter()
            .flat_map(|p| {
                (0..p.bounds.len()).map(|k| c::Ev::Bound {
                    recv: c::Ty::Param { name: p.name },
                    k,
                    via: List::new(),
                })
            })
            .collect(),
    }
}

/// The concrete function keeps its contract. Only trait dispatch goes
/// through this forwarding body, checked like any other Core function.
pub(super) fn runtime(
    st: &mut super::Store,
    env: &super::Env,
    node: t::NodeId,
    f: &t::FnDecl,
    path: &str,
    sig: &c::FnSig,
    opened: &Sites,
) -> super::R<Adapter> {
    use c::{Arg, Mode, Operand, Place, Stmt};
    let accessor = matches!(sig.ret, c::FnResult::Places { .. });
    let local = |x: &str| Place::Loc { x: x.to_owned() };
    let operand = |x: &str, ty| {
        if env.copy(&sig.type_params, ty) {
            Operand::Copy { p: local(x) }
        } else {
            Operand::Move { p: local(x) }
        }
    };
    let result = "$returned";
    let given = |i: usize| format!("$given {i}");
    // An entry's hole has its position as its id, and values read from the
    // program take the ids after those.
    let mut next = sig.gives.len() as u32;
    let mut now = |x: &str| {
        next += 1;
        Term::Now {
            id: next - 1,
            x: x.into(),
        }
    };
    // What an entry's variables are at the return, and, for one about the
    // final values, once the yielded place is released (`$release0`, as in
    // a written release proof).
    let mut subst = vec![(sig.result.clone(), now(result))];
    let mut released = match &sig.ret {
        c::FnResult::Places { components, .. } if matches!(components[..], [(true, _)]) => {
            vec![(c::kernel::final_name(&sig.result), now("$release0"))]
        }
        _ => vec![],
    };
    // the value an accessor returns beside its places
    let owned = "$own";
    let beside = match &sig.ret {
        c::FnResult::Places { value, .. } => value.as_ref(),
        c::FnResult::Owned { .. } => None,
    };
    if beside.is_some() {
        let x = c::kernel::value_name(&sig.result);
        subst.push((x.clone(), now(owned)));
        released.push((x, now(owned)));
    }
    let mut args = vec![];
    for (x, (mode, ty)) in &sig.params {
        args.push(match mode {
            Mode::Val => Arg::Val { o: operand(x, ty) },
            Mode::Shr => Arg::Shr { p: local(x) },
            Mode::Mut => {
                let x_final = c::kernel::final_name(x);
                subst.push((x_final.clone(), now(x)));
                released.push((x_final, now(x)));
                Arg::Mut { p: local(x) }
            }
        });
    }
    // The result's type may name the logical results, by the names the
    // call below binds them to. An accessor's place has no type of its own.
    let named: Vec<_> = sig.gives[..sig.results]
        .iter()
        .enumerate()
        .map(|(i, (x, _))| (x.clone(), c::tree::id(st, &Term::Var { x: given(i) })))
        .collect();
    let returned = match &sig.ret {
        c::FnResult::Owned { ty } => Some(ty.subst(st, &[], &named)),
        c::FnResult::Places { .. } => None,
    };
    let mut contract = sig.clone();
    let mut binds = vec![];
    let mut gives = vec![];
    let mut casts = vec![];
    let mut released_steps = vec![];
    // The wrapper declares the result and assigns the call before
    // converting proofs. Only converted guarantees emit a let.
    let mut statements = if accessor {
        vec![None]
    } else {
        vec![None, None]
    };
    for (i, (x, a)) in contract.gives.iter_mut().enumerate() {
        let c::LogicalTy::Ty { r#type } = a else {
            return super::unsupported(node, "a restated contract returning a permission");
        };
        // HoldCall only names immediate evidence. RetPlaces unwinds the
        // loan first, so release facts are available at that return.
        // Before the entries of `gives` are the logical results, and after
        // them the proofs in the result list (`fn.accessor.mixed`).
        let at_release = match i
            .checked_sub(sig.results)
            .and_then(|i| f.gives.iter().filter(|g| g.mode.is_val()).nth(i))
        {
            Some(entry) => entry.at_release,
            None => r#type.any_var(st, &c::kernel::is_final),
        };
        if accessor && at_release {
            let goal = c::tree::tree(st, *r#type);
            let steps = folds(
                &goal,
                own(env, path, opened.get(&Slot::Give(i)).into_iter().flatten()),
            );
            let hole = Term::Hole { id: i as u32 };
            let value = match steps.last() {
                Some(last) => {
                    released_steps.push(i);
                    *r#type = c::tree::id(st, &last.call);
                    let given = super::holes::written(goal.clone(), hole);
                    steps
                        .iter()
                        .fold(given, |v, step| step.fold(&v))
                        .subst(&released)
                }
                None => hole,
            };
            let result_final = c::kernel::final_name(&sig.result);
            if value.any_var(&|x| x == sig.result || x == result_final) {
                return super::unsupported(
                    node,
                    "a restated release predicate that names its place as it was lent, or one of several places",
                );
            }
            gives.push(c::LArg::Term {
                t: c::tree::id(st, &value),
            });
            continue;
        }
        let var = given(binds.len());
        let proof = Term::Var { x: var.clone() };
        let goal = c::tree::tree(st, *r#type);
        let steps = folds(
            &goal,
            own(env, path, opened.get(&Slot::Give(i)).into_iter().flatten()),
        );
        let value = if let Some(last) = steps.last() {
            *r#type = c::tree::id(st, &last.call);
            // Ret consumes a move-only result before checking its evidence.
            // Capture the proof while the returned place is still whole.
            let id = format!("$converted {}", binds.len());
            let value = steps
                .iter()
                .fold(proof.clone(), |v, step| step.fold(&v))
                .subst(&subst);
            let ty = c::LogicalTy::Ty {
                r#type: c::tree::id(st, &last.call.subst(&subst)),
            };
            statements.push(Some(i));
            casts.push((id.clone(), ty, c::tree::id(st, &value)));
            Term::Var { x: id }
        } else {
            proof.clone()
        };
        subst.push((x.clone(), proof));
        binds.push(var);
        gives.push(c::LArg::Term {
            t: c::tree::id(st, &value),
        });
    }
    // The wrapper receives the abstract proof. Transport it forward to
    // the implementation's precondition before making the concrete call.
    let mut largs = Vec::new();
    for (i, n) in contract.needs.iter_mut().enumerate() {
        let mut proof = Term::Var { x: n.name.clone() };
        if let Some(sites) = opened.get(&Slot::Need(i))
            && let c::LogicalTy::Ty { r#type } = &mut n.ty
        {
            let steps = folds(&c::tree::tree(st, *r#type), own(env, path, sites));
            if let Some(last) = steps.last() {
                *r#type = c::tree::id(st, &last.call);
                proof = steps.iter().rev().fold(proof, |p, step| step.open(&p));
            }
        }
        largs.push(c::LArg::Term {
            t: c::tree::id(st, &proof),
        });
    }
    // The return converts the proofs about released places. Its error does
    // not say which, so only one alone is named.
    if let [i] = released_steps[..] {
        statements.push(Some(i));
    }
    let target = own_call(st, path, sig);
    // Several places are bound together, as a tuple of them.
    let yielded = match &sig.ret {
        c::FnResult::Places { components, .. } if components.len() > 1 => (0..components.len())
            .map(|i| Place::Field {
                p: Box::new(local(result)),
                f: i.to_string(),
            })
            .collect(),
        _ => vec![local(result)],
    };
    let mut rest = match &returned {
        None => Stmt::RetPlaces {
            ps: yielded,
            gives,
            value: beside.map(|ty| operand(owned, ty)),
        },
        Some(ty) => Stmt::Ret {
            o: operand(result, ty),
            gives,
        },
    };
    for (x, ty, value) in casts.into_iter().rev() {
        rest = Stmt::LetE {
            x,
            ty,
            value,
            rest: Box::new(rest),
        };
    }
    let body = match returned {
        // Keep the concrete call held through the return. Core checks
        // the origin and transfers its restoration obligations.
        None => Stmt::HoldCall {
            x: result.into(),
            f: target,
            args,
            binds,
            apart: vec![],
            largs,
            rest: Box::new(rest),
            value: beside.map(|_| owned.into()),
        },
        Some(ty) => Stmt::Var {
            x: result.into(),
            ty,
            rest: Box::new(Stmt::Assign {
                p: local(result),
                r: c::RVal::Call {
                    f: target,
                    args,
                    binds,
                    apart: vec![],
                    largs,
                },
                rest: Box::new(rest),
            }),
        },
    };
    let name = name(path);
    Ok(Adapter {
        sig: contract,
        body: c::SharedBody::new(name.clone(), &body),
        origins: super::ContractOrigins {
            name,
            // the logical results come first in the Core contract
            gives: std::iter::repeat_n(node, sig.results)
                .chain((f.gives.iter()).map(|g| f.locals[g.local.0 as usize].node))
                .collect(),
            statements,
        },
    })
}
