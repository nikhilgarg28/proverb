//! The conservative occurrence plan of CoreSpec.Kernel.Protection.
//!
//! This is a list of positions, not evidence of access or a transfer.
//! The value at each position must be carried intact with all its
//! obligations. Even an empty plan says nothing about Copy or whether
//! the bytes are initialized. Never infer these facts from layout.
pub(super) mod contract;

use super::{
    LogicalTy, StructDecl, Tm, Ty,
    context::RProj,
    kernel::{self, Inst, Kernel},
    layout,
    lookup::declared,
    terms::{mk, shift},
};
use proverb_store::terms::Store;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Treatment {
    Data,
    Pure,
    Intact,
    Refuse,
}

/// Kept exhaustive so adding a Core type requires a classification.
pub fn treatment(ty: &Ty) -> Treatment {
    match ty {
        Ty::Int { .. } | Ty::Bool | Ty::Char | Ty::Float { .. } => Treatment::Data,
        Ty::Logical {
            ty: LogicalTy::Ty { .. },
            ..
        } => Treatment::Pure,
        Ty::Tuple { elems, .. } if elems.is_empty() => Treatment::Pure,
        Ty::Ptr { .. }
        | Ty::Static { .. }
        | Ty::Named { .. }
        | Ty::Param { .. }
        | Ty::Tuple { .. }
        | Ty::Array { .. }
        | Ty::Assoc { .. } => Treatment::Intact,
        Ty::Never
        | Ty::Const { .. }
        | Ty::Any { .. }
        | Ty::Slice { .. }
        | Ty::Str
        | Ty::FnPtr { .. }
        | Ty::ExternFn { .. }
        | Ty::Logical { .. } => Treatment::Refuse,
    }
}

fn select(fields: Vec<(String, Ty)>) -> Option<Vec<(usize, Ty)>> {
    let mut slots = Vec::new();
    for (i, (_, ty)) in fields.into_iter().enumerate() {
        match treatment(&ty) {
            Treatment::Refuse => return None,
            Treatment::Data | Treatment::Pure => {}
            Treatment::Intact => slots.push((i, ty)),
        }
    }
    Some(slots)
}

/// All links are checked at admission, including the links of nested fields.
fn linked(p: &super::Program, a: &Ty, b: &Ty) -> bool {
    matches!((a,b), (Ty::Named { name, args, indices, evidence }, Ty::Named { name: other, args: us, indices: js, evidence: ds })
        if args == us && indices == js && evidence == ds &&
        declared(&p.structs, other).is_some_and(|d| d.partial_of.as_deref() == Some(name.as_str())))
}

fn partial_field(p: &super::Program, mut a: &Ty, mut b: &Ty) -> bool {
    for _ in 0..64 {
        match (a, b) {
            (Ty::Array { elem: t, len: i }, Ty::Array { elem: u, len: j }) if i == j => {
                a = t;
                b = u;
            }
            (
                _,
                Ty::Named {
                    name,
                    args,
                    indices,
                    evidence,
                },
            ) if name.as_str() == "std::heap::Slot" => {
                let Some(e) = declared(&p.enums, name) else {
                    return false;
                };
                return matches!(&args[..], [t] if t == a)
                    && indices.is_empty()
                    && evidence.0.is_empty()
                    && e.union
                    && !e.phantom
                    && e.tag.is_none()
                    && matches!((&e.type_params[..], &e.variants[..]), ([q], [(empty,xs),(full,ys)])
                        if !q.r#const && empty == "Uninit" && xs.is_empty() && full == "Init"
                        && matches!(&ys[..], [Ty::Param { name }] if *name == q.name));
            }
            _ => return linked(p, a, b),
        }
    }
    false
}

pub(super) fn link_ok(st: &Store, p: &super::Program, d: &StructDecl) -> bool {
    let Some(source) = &d.partial_of else {
        return true;
    };
    let Some(a) = declared(&p.structs, source) else {
        return false;
    };
    let mut cursor = a;
    for _ in 1..p.structs.len() {
        let Some(next) = &cursor.partial_of else {
            break;
        };
        let Some(parent) = declared(&p.structs, next) else {
            return false;
        };
        cursor = parent;
    }
    if cursor.partial_of.is_some()
        || a.type_params != d.type_params
        || a.indices != d.indices
        || a.proof_indices != d.proof_indices
        || a.align != d.align
        || a.fixed_layout != d.fixed_layout
        || a.coerce_field != d.coerce_field
        || a.c_abi != d.c_abi
        || a.fields.len() != d.fields.len()
        || [a, d]
            .iter()
            .any(|r| r.cell.is_some() || r.foreign || r.phantom || !r.proofs.is_empty())
    {
        return false;
    }
    a.fields.iter().zip(&d.fields).all(|((f, t), (g, u))| {
        let permission = matches!(t, Ty::Named { name, .. }
            if declared(&p.structs, name).is_some_and(|r| r.phantom));
        f == g
            && !t.is_logical()
            && !permission
            && partial_field(p, t, u)
            && !t.any_term_var(st, &|v| a.fields.iter().any(|(x, _)| v == x))
    })
}

/// A cell is never taken apart: its content is no field, and may change
/// behind a `&` (`cell.bytes`). As a part of another record it stays whole.
fn opens(d: &StructDecl, pair: bool) -> bool {
    d.cell.is_none()
        && (d.fixed_layout || pair)
        && !d.c_abi
        && d.plain
        && !d.linear
        && d.drop.is_none()
        && !d.phantom
}

/// Only project the fields whose declaration the caller can open.
/// No result confers the authority to change a place or free a block.
fn record(
    k: &Kernel<'_>,
    st: &mut Store,
    module: Option<&str>,
    ty: &Ty,
    pair: bool,
) -> Option<Vec<(usize, Ty)>> {
    let Ty::Named { name, .. } = ty else {
        return None;
    };
    let decl = declared(&k.program.structs, name)?;
    if !opens(decl, pair) || !k.destructible(ty, module) {
        return None;
    }
    let fields = k.fields_of_named(st, ty)?;
    for (_, t) in &fields {
        if matches!(treatment(t), Treatment::Pure | Treatment::Data)
            && !(k.copy(st, t) && k.plain(st, t))
        {
            return None;
        }
    }
    select(fields)
}

// The fact exists for one argument, during both filling and replay.
// No declaration, constructor or fixed layout alone proves its premise.
pub const INTRO: &str = "#image.intro";
pub const RESULT: &str = "#parts.result.";
pub const RELATED: &str = "foundation::mem::related";
pub(super) const RELATION: &str = "foundation::mem::reinterprets";

/// A pointer or literal array can pass through a record at its
/// exact type. Keep the location (including origin and logical cell)
/// or the entire array, including a zero count. Both stay protected
/// when replay checks which source fields may occupy a target gap.
pub(super) fn fixed_leaf(mut ty: &Ty) -> bool {
    while let Ty::Array {
        elem,
        len: super::Len::Lit { .. },
    } = ty
    {
        ty = elem;
    }
    matches!(ty, Ty::Ptr { .. }) || treatment(ty) == Treatment::Data
}

// The kernel projects a field only from a known record shape. Before
// projecting the result of a caller's literal getter, substitute its
// argument once, preserving the surrounding quantifiers.
fn getter_result(st: &mut Store, value: Tm) -> Tm {
    use super::terms::{Terms, View, instantiate};
    if let View::App { f, args } = st.tm_view(value)
        && let View::Lam { body, .. } = st.tm_view(f)
        && let &[arg] = st.args_items(args).as_slice()
    {
        return instantiate(st, body, arg);
    }
    value
}

fn exposed(
    k: &Kernel<'_>,
    st: &mut Store,
    module: Option<&str>,
    t: &Ty,
    v: Tm,
    pair: bool,
) -> Result<Vec<(Ty, Tm)>, &'static str> {
    if fixed_leaf(t) {
        return Ok(vec![(t.clone(), v)]);
    }
    if let Ty::Named { name, .. } = t {
        if declared(&k.program.enums, name).is_some() {
            return Err("an enum must pass intact or have a supplied representation proof");
        }
        if !k.destructible(t, module) {
            return Err("the constructor is private in this module");
        }
    }
    record(k, st, module, t, pair).ok_or("a protected part or unknown layout must stay intact")?;
    let fields = k.fields_of_named(st, t).ok_or("the fields are unknown")?;
    let v = getter_result(st, v);
    let mut out = vec![];
    for (name, ty) in fields {
        if pair || treatment(&ty) != Treatment::Pure {
            let value = k.part(st, &v, &RProj::Field(name));
            out.push((ty, value));
        }
    }
    Ok(out)
}

const MISSING_FIELD: &str = "a target field has no matching initialized source field at its offset";

/// The one payload of a union whose other variants are empty. Such a
/// union has as many parts as its payload, whether or not that is there.
fn union_payload(k: &Kernel<'_>, st: &mut Store, t: &Ty) -> Option<Ty> {
    let mut full = k.union(st, t)?.into_iter().filter(|(_, ts)| !ts.is_empty());
    match (full.next(), full.next()) {
        (Some((_, mut ts)), None) if ts.len() == 1 => ts.pop(),
        _ => None,
    }
}

/// Elements without bytes are counted by their parts: the lengths of the
/// arrays around the part that a transparent record or a union of one
/// payload holds. A type that isn't known yet ends the list and has to be
/// the same on both sides, so that every instance has the same count.
fn count_factors(k: &Kernel<'_>, st: &mut Store, t: &Ty) -> Option<(Vec<u64>, Option<Ty>)> {
    let mut ty = t.clone();
    let mut result = vec![];
    for _ in 0..64 {
        match ty {
            Ty::Array {
                len: super::Len::Lit { n: 0 },
                ..
            } => return Some((result, None)),
            Ty::Array {
                elem,
                len: super::Len::Lit { n },
            } => {
                result.push(n);
                ty = *elem;
            }
            Ty::Param { .. } | Ty::Assoc { .. } | Ty::Array { .. } => {
                return Some((result, Some(ty)));
            }
            Ty::Named { ref name, .. } => {
                if let Some(payload) = union_payload(k, st, &ty) {
                    ty = payload;
                    continue;
                }
                let Some(i) = declared(&k.program.structs, name).and_then(|d| d.coerce_field)
                else {
                    return Some((result, None));
                };
                ty = k.fields_of_named(st, &ty)?.get(i)?.1.clone();
            }
            _ => return Some((result, None)),
        }
    }
    None
}

const LAYOUTS: &str = "the layouts of the two inner types are not known to be equal";

/// What a proof about two types still has to show about their layouts.
/// Two known layouts are compared here, and two that are written alike are
/// equal at every instance. Otherwise the sizes and the alignments have to
/// be proved equal, and that `u` fits where `t` does: a type over the limit
/// has size zero in a proof. Whether a type is a pointer, which its layout
/// also says, does not matter to a place that holds it.
fn equal_layouts(
    k: &Kernel<'_>,
    st: &mut Store,
    t: &Ty,
    u: &Ty,
    refused: &'static str,
) -> Result<Vec<Tm>, &'static str> {
    let written = {
        let mut decls = k.layout_declarations(st);
        let dims = [t, u].map(|t| layout::dimensions(&mut decls, t));
        if let [Some(left), Some(right)] = dims {
            return (left == right).then(Vec::new).ok_or(refused);
        }
        if [t, u].map(|t| layout::exceeds_limit(&mut decls, t)) != [false; 2] {
            return Err(LAYOUTS);
        }
        [t, u].map(|t| layout::layout_of(&mut decls, t))
    };
    let [Some(left), Some(right)] = written else {
        return Err(LAYOUTS);
    };
    if left == right {
        return Ok(vec![]);
    }
    let max = super::tree::nat(layout::max_size(k.usize()));
    let of = |f: &str, l: &super::TmTree| {
        super::tree::apps(super::tree::c(f, &[]), [max.clone(), l.clone()])
    };
    let mut both = |f: &str| [&left, &right].map(|l| super::tree::id(st, &of(f, l)));
    let [size, align, fits] = ["Layout.size", "Layout.align", "Layout.in_range"].map(&mut both);
    let nat = mk::c(st, "Nat", &[]);
    let after = shift(st, fits[1], 1);
    Ok(vec![
        kernel::eq(st, nat, size[0], size[1]),
        kernel::eq(st, nat, align[0], align[1]),
        mk::pi(st, fits[0], after),
    ])
}

/// A view of a slice keeps the number of its elements. Where they have
/// bytes, the extent determines it. Where they have none, or may have
/// none, erasure goes by the parts, so these have to agree.
fn keeps_count(k: &Kernel<'_>, st: &mut Store, t: &Ty, u: &Ty) -> bool {
    if layout::dimensions(&mut k.layout_declarations(st), t).is_some_and(|(n, _)| n > 0) {
        return true;
    }
    let parts = count_factors(k, st, t);
    parts.is_some() && parts == count_factors(k, st, u)
}

/// What an image of `y` over the bytes of `x` still has to show. It sets
/// `open` when that includes facts about layouts that are not known here.
fn leaves(
    k: &Kernel<'_>,
    st: &mut Store,
    module: Option<&str>,
    (a, x): (&Ty, Tm),
    (b, y): (&Ty, Tm),
    open: &mut bool,
) -> Result<Tm, &'static str> {
    let unknown = "the whole layout and its parts must fit the target";
    // Identity requires neither opening the type nor evaluating a
    // generic layout. Both dictionaries have already been checked.
    if a == b
        && (x == y
            || !matches!(a, Ty::Named { .. })
            || exposed(k, st, module, a, x, false).is_err())
    {
        let image = k.image(st, a);
        return Ok(kernel::eq(st, image, x, y));
    }
    if let (Ty::Slice { elem: t }, Ty::Slice { elem: u }) = (a, b) {
        const REFUSED: &str = "a pointwise view must preserve the element layout and slice count";
        let layouts = equal_layouts(k, st, t, u, REFUSED)?;
        *open |= !layouts.is_empty();
        if !keeps_count(k, st, t, u) {
            return Err(REFUSED);
        }
        let point = super::coerce::rules::repeat_image(k, st, a, b, x, y).ok_or(unknown)?;
        return Ok(super::coerce::rules::all(
            st,
            [layouts, vec![point]].concat(),
        ));
    }
    let (size, other) = {
        let mut decls = k.layout_declarations(st);
        let size = layout::dimensions(&mut decls, a);
        let other = layout::dimensions(&mut decls, b);
        if (size.is_none() || other.is_none())
            && (layout::folded(&mut decls, a).is_none()
                || layout::folded(&mut decls, b).is_none()
                || layout::exceeds_limit(&mut decls, a)
                || layout::exceeds_limit(&mut decls, b)
                || matches!(a, Ty::Param { .. })
                || matches!(b, Ty::Param { .. }))
        {
            return Err(unknown);
        }
        (size, other)
    };
    // A sequence has its own metadata. Equal total byte sizes alone
    // are insufficient, even when both sequences are empty.
    if let (Ty::Array { elem: t, len: i }, Ty::Array { elem: u, len: j }) = (a, b) {
        const REFUSED: &str = "the array counts and element layouts must agree";
        if i != j {
            return Err(REFUSED);
        }
        let layouts = equal_layouts(k, st, t, u, REFUSED)?;
        *open |= !layouts.is_empty();
        let point = super::coerce::rules::repeat_image(k, st, a, b, x, y).ok_or(unknown)?;
        return Ok(super::coerce::rules::all(
            st,
            [layouts, vec![point]].concat(),
        ));
    }
    let pair = linked(k.program, a, b) || linked(k.program, b, a);
    let left = exposed(k, st, module, a, x, pair)?;
    let right = exposed(k, st, module, b, y, pair)?;
    let align = |t: &Ty| match t {
        Ty::Named { name, .. } => declared(&k.program.structs, name).and_then(|d| d.align.as_ref()),
        _ => None,
    };
    if size.is_some() && other.is_some() && size != other {
        return Err("the layouts do not match");
    }
    if left.len() == right.len() && (align(a) == align(b) || size.is_some() && size == other) {
        let mut goals = Vec::with_capacity(left.len());
        for ((t, v), (u, w)) in left.into_iter().zip(right) {
            // A different field needs a real, typed child proof. The
            // parent never opens that field or assumes an inverse.
            if t == u {
                let image = k.image(st, &t);
                goals.push(kernel::eq(st, image, v, w));
            } else {
                // A checked pair already places these fields at equal
                // offsets with equal extents, also at open arguments.
                if !pair {
                    let layouts = equal_layouts(k, st, &t, &u, MISSING_FIELD)?;
                    *open |= !layouts.is_empty();
                    goals.extend(layouts);
                }
                let args = k.type_var_terms(st, &[("A".into(), t), ("B".into(), u)]);
                let rel = mk::c(st, RELATION, &[]);
                goals.push(mk::apps(
                    st,
                    rel,
                    args.into_iter().map(|(_, arg)| arg).chain([v, w]),
                ));
            }
        }
        return Ok(super::coerce::rules::all(st, goals));
    }
    if size.is_none() || size != other {
        return Err(unknown);
    }
    // Unequal arities require an actual account of each gap.
    let mut place = |fields: Vec<(Ty, Tm)>| {
        let mut next = 0_u128;
        fields
            .into_iter()
            .map(|(ty, v)| {
                let (n, align) = layout::dimensions(&mut k.layout_declarations(st), &ty)?;
                let offset = next.next_multiple_of(align);
                next = offset + n;
                Some((ty, v, offset))
            })
            .collect::<Option<Vec<_>>>()
    };
    let left = place(left).ok_or(unknown)?;
    let right = place(right).ok_or(unknown)?;
    project_fields(k, st, left, right)
}

/// Walk both records in declaration order, as Kernel.Protection.projectFields
/// does. A field at the same offset and type stays, with a proof of its
/// value, and only data may end in padding.
fn project_fields(
    k: &Kernel<'_>,
    st: &mut Store,
    left: Vec<(Ty, Tm, u128)>,
    right: Vec<(Ty, Tm, u128)>,
) -> Result<Tm, &'static str> {
    let mut goals = vec![];
    let mut dst = right.into_iter().peekable();
    for (t, v, offset) in left {
        if let Some((_, w, _)) = dst.next_if(|(u, _, p)| t == *u && offset == *p) {
            let image = k.image(st, &t);
            goals.push(kernel::eq(st, image, v, w));
        } else if treatment(&t) != Treatment::Data {
            return Err("this move cannot preserve a protected part");
        }
    }
    if dst.next().is_some() {
        return Err(MISSING_FIELD);
    }
    Ok(super::coerce::rules::all(st, goals))
}

/// A hand-written Core declaration can have the same name. Check
/// opacity and the proposition's arity, never its private body.
fn installed(k: &Kernel<'_>) -> bool {
    sealed(k, RELATION, 18)
}

fn sealed(k: &Kernel<'_>, name: &str, arity: usize) -> bool {
    use crate::proof_kernel::{Level, Term};
    let defs = &k.program.definitions;
    let Some(d) = defs.position(name).and_then(|i| defs.get(i)) else {
        return false;
    };
    let mut t = &*d.r#type;
    for _ in 0..arity {
        let Term::Pi { body, .. } = t else {
            return false;
        };
        t = body;
    }
    d.opaque_body
        && matches!(
            t,
            Term::Sort {
                level: Level::Num(0)
            }
        )
}

/// Decode the exact types and reproduce their entire argument lists.
/// Callers have already checked the arity of the sealed relation.
fn canonical_pair<'a>(
    k: &Kernel<'_>,
    st: &mut Store,
    inst: &'a Inst,
    args: &[Tm],
) -> Option<(&'a Ty, &'a Ty)> {
    let mut find = |key| {
        inst.types
            .iter()
            .find(|(_, t)| k.exact(st, t) == key)
            .map(|(_, t)| t)
    };
    let (a, b) = (find(args[4])?, find(args[12])?);
    if !k.matches_type_vars(st, a, &args[..8]) || !k.matches_type_vars(st, b, &args[8..16]) {
        return None;
    }
    Some((a, b))
}

/// Keep the declared compatibility, validity or restoration proposition.
/// The caller can either prove it directly or apply a scoped implication
/// to the side conditions produced by replay. Check the entire telescope
/// before offering such an implication, including under a binder.
pub(super) fn parts_need(
    k: &Kernel<'_>,
    st: &mut Store,
    inst: &Inst,
    goal: LogicalTy,
    condition: LogicalTy,
) -> (LogicalTy, Option<LogicalTy>) {
    use super::coerce::rules::{COERCES, RETURNS, TAKES};
    use super::terms::{Terms, View};
    if goal == condition {
        return (goal, None);
    }
    let LogicalTy::Ty { r#type: p } = goal else {
        return (condition, None);
    };
    let mut tail = p;
    while let View::Pi { body, .. } = st.tm_view(tail) {
        tail = body;
    }
    let (f, args) = mk::spine(st, tail);
    let (name, arity) = match mk::as_const(st, f) {
        Some(COERCES) => (COERCES, 16),
        Some(TAKES) => (TAKES, 17),
        Some(RETURNS) => (RETURNS, 16),
        _ => return (condition, None),
    };
    if args.len() != arity
        || f != mk::c(st, name, &[])
        || canonical_pair(k, st, inst, &args).is_none()
    {
        return (goal, None);
    }
    let installed = match name {
        COERCES => k.has_parts_contract(),
        _ => sealed(k, name, arity),
    };
    if !installed {
        return (goal, None);
    }
    let LogicalTy::Ty { r#type: q } = condition else {
        return (goal, None);
    };
    // A route with no side conditions proves the exact goal. Avoid
    // weakening a large closed dictionary and immediately applying the
    // resulting implication to the constructor of True.
    if q == mk::c(st, "True", &[]) {
        return (goal.clone(), Some(goal));
    }
    let conclusion = shift(st, p, 1);
    (
        goal,
        Some(LogicalTy::Ty {
            r#type: mk::pi(st, q, conclusion),
        }),
    )
}

/// Authorize the result equations only from the sealed relation at
/// the two actual types. Retain the telescope around both the required
/// evidence and its conclusion (Kernel.Protection.resultElim).
pub(super) fn result_elim(
    k: &Kernel<'_>,
    st: &mut Store,
    inst: &Inst,
    result: &LogicalTy,
    equations: LogicalTy,
) -> Option<LogicalTy> {
    use super::terms::{Terms, View};
    let LogicalTy::Ty { r#type: mut p } = *result else {
        return None;
    };
    let LogicalTy::Ty { r#type: q } = equations else {
        return None;
    };
    let mut binders = vec![];
    while let View::Pi { domain, body } = st.tm_view(p) {
        binders.push(domain);
        p = body;
    }
    let args = mk::args_of::<18>(st, p, super::coerce::rules::SAME)?;
    if !sealed(k, RELATED, 18) || mk::spine(st, p).0 != mk::c(st, super::coerce::rules::SAME, &[]) {
        return None;
    }
    canonical_pair(k, st, inst, &args)?;
    let head = mk::c(st, RELATED, &[]);
    let relation = mk::apps(st, head, args);
    let premise = binders
        .into_iter()
        .rev()
        .fold(relation, |r, d| mk::pi(st, d, r));
    let body = shift(st, q, 1);
    Some(LogicalTy::Ty {
        r#type: mk::pi(st, premise, body),
    })
}

/// Transport.trans. Only combine actual proofs. This checks every
/// argument, including both halves of the intermediate dictionary and
/// the exact intermediate snapshot. No visibility test or field read.
fn via(st: &mut Store, facts: &[(String, LogicalTy)], args: &[Tm; 18]) -> Option<Tm> {
    let head = mk::c(st, RELATION, &[]);
    let edges: Vec<_> = facts
        .iter()
        .filter_map(|(_, ty)| {
            let LogicalTy::Ty { r#type: p } = *ty else {
                return None;
            };
            let values = mk::args_of::<18>(st, p, RELATION)?;
            (mk::spine(st, p).0 == head).then_some((p, values))
        })
        .collect();
    for (p, x) in &edges {
        if x[..8] != args[..8] || x[16] != args[16] {
            continue;
        }
        for (q, y) in &edges {
            if x[8..16] == y[..8] && x[17] == y[16] && y[8..16] == args[8..16] && y[17] == args[17]
            {
                return Some(kernel::and_prop(st, *p, *q));
            }
        }
    }
    None
}

/// Kernel.Protection.introduction. Bind the theorem to all arguments of
/// both actual types, including the two dictionaries and their indices.
/// A missing introduction does not preclude an ordinary proof.
pub(super) fn introduction(
    k: &Kernel<'_>,
    st: &mut Store,
    module: Option<&str>,
    facts: &[(String, LogicalTy)],
    inst: &Inst,
    goal: &LogicalTy,
    mismatch: &mut Option<String>,
) -> Option<LogicalTy> {
    let LogicalTy::Ty { r#type: p } = *goal else {
        return None;
    };
    use super::terms::{Terms, View};
    // The side condition must quantify over the very same snapshots.
    // This includes any proofs bound by implications in the premise.
    let mut binders = Vec::new();
    let mut tail = p;
    while let View::Pi { domain, body } = st.tm_view(tail) {
        binders.push(domain);
        tail = body;
    }
    let args = mk::args_of::<18>(st, tail, RELATION)?;
    if !installed(k) || mk::spine(st, tail).0 != mk::c(st, RELATION, &[]) {
        return None;
    }
    let (a, b) = canonical_pair(k, st, inst, &args)?;
    if binders.is_empty()
        && let Some(domain) = via(st, facts, &args)
    {
        let body = shift(st, p, 1);
        return Some(LogicalTy::Ty {
            r#type: mk::pi(st, domain, body),
        });
    }
    let mut open = false;
    let domain = match leaves(k, st, module, (a, args[16]), (b, args[17]), &mut open) {
        Ok(domain) => domain,
        Err(note) => {
            *mismatch = Some(note.into());
            return None;
        }
    };
    let domain = binders
        .into_iter()
        .rev()
        .fold(domain, |result, d| mk::pi(st, d, result));
    *mismatch = Some(
        if open {
            "the inner types need proofs that `layout_size` and `layout_align` are equal, that \
             `layout_fits` carries over, and that each source part represents its target"
        } else {
            "cannot prove the target image from the corresponding source fields"
        }
        .into(),
    );
    let body = shift(st, p, 1);
    Some(LogicalTy::Ty {
        r#type: mk::pi(st, domain, body),
    })
}

/// Explain a failed alignment proof at a shared projection. The name
/// of the premise is only a diagnostic hint. Require an actual image
/// request and a concrete mismatch before giving the two numbers.
pub(super) fn alignment_note(
    k: &Kernel<'_>,
    st: &mut Store,
    fs: &super::FnSig,
    inst: &Inst,
) -> Option<String> {
    if !fs.needs.iter().any(|q| match q.ty {
        LogicalTy::Ty { r#type: p } => mk::args_of::<18>(st, p, RELATION).is_some(),
        _ => false,
    }) {
        return None;
    }
    let [(_, src), (_, dst)] = inst.types.as_slice() else {
        return None;
    };
    let mut decls = k.layout_declarations(st);
    let (_, source) = layout::dimensions(&mut decls, src)?;
    let (_, target) = layout::dimensions(&mut decls, dst)?;
    (source < target).then(|| {
        format!("the source guarantees alignment {source}, but the target alignment is {target}")
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chapter13::{Len, Program};
    fn named(name: &str) -> Ty {
        Ty::Named {
            name: name.to_owned().into(),
            args: vec![].into(),
            indices: vec![].into(),
            evidence: Default::default(),
        }
    }

    #[test]
    fn opening_a_getter_does_not_capture_the_callers_bound_snapshot() {
        let mut st = Store::new();
        let t = mk::c(&mut st, "Nat", &[]);
        let outer = mk::bound(&mut st, 1);
        let inner = mk::lam(&mut st, t, outer);
        let getter = mk::lam(&mut st, t, inner);
        let applied = mk::app(&mut st, getter, outer);
        let shifted = mk::bound(&mut st, 2);
        let expected = mk::lam(&mut st, t, shifted);
        assert_eq!(getter_result(&mut st, applied), expected);
        assert_eq!(getter_result(&mut st, getter), getter);
    }

    #[test]
    fn a_pointer_is_a_leaf_but_never_plain_gap_bytes() {
        let p = Program::default();
        let mut st = Store::new();
        let k = Kernel::new(&mut st, &p);
        let value = mk::var(&mut st, "address");
        let field = |t| {
            (
                Ty::Ptr {
                    target: Box::new(t),
                },
                value,
                0,
            )
        };
        let first = field(Ty::Bool);
        let other = field(Ty::Char);
        assert!(fixed_leaf(&first.0));
        assert_eq!(treatment(&first.0), Treatment::Intact);
        let mut project = |targets| project_fields(&k, &mut st, vec![first.clone()], targets);
        assert!(project(vec![first.clone()]).is_ok());
        assert!(project(vec![other]).is_err());
        assert!(project(vec![]).is_err());
    }

    #[test]
    fn fields_at_other_offsets_and_dropped_empty_arrays_are_refused() {
        let p = Program::default();
        let mut st = Store::new();
        let k = Kernel::new(&mut st, &p);
        let x = mk::c(&mut st, "Bool.true", &[]);
        let one = (Ty::Bool, x, 0);
        let two = (Ty::Bool, x, 1);
        let z = (
            Ty::Array {
                elem: Box::new(Ty::Bool),
                len: Len::Lit { n: 0 },
            },
            x,
            1,
        );
        let mut project = |a, b| project_fields(&k, &mut st, a, b).is_ok();
        assert!(project(vec![one.clone(), two.clone()], vec![one.clone()]));
        assert!(!project(vec![one.clone()], vec![two.clone()]));
        assert!(!project(vec![one.clone()], vec![one.clone(), two]));
        assert!(!project(vec![one.clone(), z], vec![one.clone()]));
        assert!(!project(vec![], vec![one]));
    }

    #[test]
    fn record_duties_are_nominal_and_caller_scoped() {
        let mut p = Program::default();
        let decl = StructDecl {
            partial_of: None,
            cell: None,
            fixed_layout: true,
            c_abi: false,
            coerce_field: None,
            name: "Boxed".into(),
            type_params: vec![],
            indices: vec![],
            fields: vec![("grant".into(), named("Grant"))],
            proofs: vec![],
            proof_indices: vec![],
            plain: true,
            linear: false,
            copy: false,
            drop: None,
            model: None,
            own: None,
            phantom: false,
            sealed: Some("vault".into()),
            align: None,
            derived_drop: false,
            foreign: false,
            merged: false,
            order: None,
        };
        for mutate in [
            |d: &mut StructDecl| d.linear = true,
            |d: &mut StructDecl| d.drop = Some("empty".into()),
            |d: &mut StructDecl| d.phantom = true,
            |d: &mut StructDecl| d.c_abi = true,
            |d: &mut StructDecl| d.fixed_layout = false,
            |d: &mut StructDecl| d.plain = false,
            |d: &mut StructDecl| d.cell = Some(Ty::Bool),
        ] {
            let mut bad = decl.clone();
            mutate(&mut bad);
            assert!(!opens(&bad, false));
            if bad.fixed_layout {
                assert!(!opens(&bad, true));
            }
        }
        p.structs.push(StructDecl {
            name: "Envelope".into(),
            sealed: None,
            fields: vec![
                ("tag".into(), Ty::Bool),
                ("owner".into(), named("Grant")),
                ("again".into(), named("Grant")),
            ],
            ..decl.clone()
        });
        p.structs.push(decl);
        let mut st = Store::new();
        let k = Kernel::new(&mut st, &p);
        assert_eq!(
            record(&k, &mut st, None, &named("Envelope"), false),
            Some(vec![(1, named("Grant")), (2, named("Grant"))])
        );
        let ty = named("Boxed");
        assert_eq!(record(&k, &mut st, None, &ty, false), None);
        assert_eq!(record(&k, &mut st, Some("other"), &ty, true), None);
        assert_eq!(
            record(&k, &mut st, Some("vault"), &ty, false),
            Some(vec![(0, named("Grant"))])
        );
    }

    #[test]
    fn the_image_theorem_binds_the_caller_dictionaries_and_witness() {
        let mut p = Program::default();
        let word = Ty::Int {
            width: 32,
            signed: false,
            size: false,
        };
        p.structs.push(StructDecl {
            cell: None,
            partial_of: None,
            name: "Number".into(),
            type_params: vec![],
            indices: vec![],
            fields: vec![("n".into(), word.clone()), ("seal".into(), Ty::unit())],
            proofs: vec![],
            proof_indices: vec![],
            fixed_layout: true,
            c_abi: false,
            coerce_field: None,
            plain: true,
            linear: false,
            copy: false,
            drop: None,
            model: None,
            own: None,
            phantom: false,
            sealed: Some("vault".into()),
            align: None,
            derived_drop: false,
            foreign: false,
            merged: false,
            order: None,
        });
        use crate::proof_kernel::{Definition, Level, Term};
        let mut ty = Term::Sort {
            level: Level::Num(0),
        };
        let mut value = Term::Constant {
            name: "True".into(),
            levels: vec![],
        };
        for _ in 0..18 {
            let domain = Box::new(Term::Sort {
                level: Level::Num(0),
            });
            ty = Term::Pi {
                domain: domain.clone(),
                body: Box::new(ty),
            };
            value = Term::Lam {
                domain,
                body: Box::new(value),
            };
        }
        let mut st = Store::new();
        assert!(!installed(&Kernel::new(&mut st, &p)));
        let mut d = Definition {
            name: RELATION.into(),
            r#type: ty.into(),
            value: value.into(),
            opaque_body: false,
            level_params: 0,
        };
        p.definitions.push(d.clone());
        assert!(!installed(&Kernel::new(&mut st, &p)));
        d.opaque_body = true;
        p.definitions.set(0, d.clone());
        d.name = RELATED.into();
        p.definitions.push(d);
        let k = Kernel::new(&mut st, &p);
        let inst = Inst {
            types: vec![("A".into(), word), ("B".into(), named("Number"))],
            ..Default::default()
        };
        let f = mk::c(&mut st, RELATION, &[]);
        let mut args: Vec<_> = k
            .type_var_terms(&mut st, &inst.types)
            .into_iter()
            .map(|(_, t)| t)
            .collect();
        args.extend([mk::var(&mut st, "x"), mk::var(&mut st, "y")]);
        let fact = |st: &mut Store, m, args: &[Tm]| {
            let goal = LogicalTy::Ty {
                r#type: mk::apps(st, f, args.iter().copied()),
            };
            introduction(&k, st, Some(m), &[], &inst, &goal, &mut None)
        };
        assert_eq!(args.len(), 18);
        assert_eq!(fact(&mut st, "app", &args), None);
        let (x, y) = (args[16], args[17]);
        let number = named("Number");
        let here = (&number, x);
        let there = (&number, y);
        let opaque = leaves(&k, &mut st, Some("app"), here, there, &mut false).unwrap();
        let image = k.image(&mut st, &number);
        assert_eq!(opaque, kernel::eq(&mut st, image, x, y));
        let projected = leaves(&k, &mut st, Some("vault"), here, there, &mut false).unwrap();
        assert_ne!(opaque, projected);
        let original = fact(&mut st, "vault", &args).expect("visible payload");
        args[17] = mk::var(&mut st, "z");
        assert_ne!(fact(&mut st, "vault", &args), Some(original));
        args[17] = y;
        // A matching result name only introduces an implication.
        // The proof has to pass its actual witness to parts_related.
        let same = mk::c(&mut st, super::super::coerce::rules::SAME, &[]);
        let related = mk::c(&mut st, RELATED, &[]);
        let premise = mk::apps(&mut st, related, args.iter().copied());
        let project = |st: &mut Store, args: &[Tm]| {
            let result = LogicalTy::Ty {
                r#type: mk::apps(st, same, args.iter().copied()),
            };
            result_elim(&k, st, &inst, &result, LogicalTy::Ty { r#type: projected })
        };
        let expected = mk::pi(&mut st, premise, projected);
        assert_eq!(
            project(&mut st, &args),
            Some(LogicalTy::Ty { r#type: expected })
        );
        for i in 0..16 {
            let mut forged = args.clone();
            forged[i] = mk::var(&mut st, "wrong");
            assert_eq!(fact(&mut st, "vault", &forged), None, "argument {i}");
            assert_eq!(project(&mut st, &forged), None, "result argument {i}");
        }
    }

    #[test]
    fn preserve_every_occurrence_even_if_zero_sized() {
        let choices = [
            Ty::Bool,
            Ty::Char,
            named("Claim"),
            named("OneThread"),
            named("Grant"),
            Ty::Ptr {
                target: Box::new(named("OneThread")),
            },
            Ty::Array {
                elem: Box::new(named("Ticket")),
                len: Len::Lit { n: 0 },
            },
            Ty::Param { name: "T".into() },
            named("Ref"),
            named("Pinned"),
            named("Atomic"),
            named("Foreign"),
            named("Held"),
            named("RefMut"),
            named("DropGuard"),
            named("Linear"),
            Ty::Tuple {
                elems: vec![named("Grant"), named("Claim")].into(),
                proofs: vec![].into(),
            },
        ];
        let mut seed = 187u64;
        for n in 0..1024 {
            let mut fields = Vec::new();
            let mut expected = Vec::new();
            for i in 0..n % 47 {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                let idx = (seed >> 32) as usize % choices.len();
                let ty = choices[idx].clone();
                if idx >= 2 {
                    expected.push((i, ty.clone()));
                }
                fields.push((format!("f{i}"), ty));
            }
            assert_eq!(select(fields.clone()), Some(expected));
            fields.insert(
                n % (fields.len() + 1),
                (
                    "unsupported".into(),
                    Ty::ExternFn {
                        modes: vec![].into(),
                        params: vec![].into(),
                        ret: Box::new(Ty::Bool),
                    },
                ),
            );
            assert_eq!(select(fields), None);
        }
    }
}
