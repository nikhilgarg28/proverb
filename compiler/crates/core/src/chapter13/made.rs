//! Independent runs and the data of made statics and arrays.
//! Logical terms in this Core are closed over kernel declarations. They
//! cannot name runtime bodies or shared storage. Only sharedStatic gives
//! a shared place, and naming a static mut alone gives its constant key.

use super::check::{check_fn, const_ty, foreign_right};
use super::kernel::{Kernel, lookup};
use super::lookup::declared;
use super::{
    Callee, Datum, Ev, FnResult, FnSig, Intrinsic, Len, MemOp, Mode, Operand, Program, RVal, Stmt,
    Target, Ty,
};
use proverb_store::terms::Store;
use std::collections::HashSet;

fn supplied(i: &Intrinsic) -> bool {
    use MemOp::*;
    match i {
        Intrinsic::Atomic { .. } => false,
        Intrinsic::Mem { op } => match op {
            ReserveSystem
            | ReturnSystem
            | StaticMark
            | StaticStorage
            | StaticUnmark
            | SharedStatic { .. }
            | CellAt
            | CellGet
            | CellGetMut
            | PtrAddress
            | TagSet
            | TagClear
            | TagBits
            | SameType => false,
            Load | Take | Store | Copy | Move | WriteBytes | Via | ViaMut | Offset | PtrCast
            | FreshEmpty | EnterInline | LeaveInline | InlineBytes | InlineBlock | SizeOf
            | AlignOf | ViewStride | Transmute | Common | Coerce | CoerceRef | CoerceMut
            | CoerceCells | Recast | GrantsAligned | View | ViewMut | Zeroed | SliceBound
            | StaticGet | CellNew | CellInto => true,
        },
        Intrinsic::Arith { .. }
        | Intrinsic::Cmp { .. }
        | Intrinsic::Not
        | Intrinsic::Neg { .. }
        | Intrinsic::Convert { .. }
        | Intrinsic::Drop
        | Intrinsic::Bits { .. }
        | Intrinsic::Bytes { .. }
        | Intrinsic::FloatBits
        | Intrinsic::CharFrom
        | Intrinsic::CharCode
        | Intrinsic::Abort => true,
    }
}

fn members(p: &Program, tr: &str, m: &str, known: Option<&str>, todo: &mut Vec<String>) {
    let default = declared(&p.traits, tr).and_then(|d| lookup(&d.defaults, m));
    for i in p
        .impls
        .iter()
        .filter(|i| i.r#trait == tr && known.is_none_or(|n| n == i.name.as_str()))
    {
        if let Some(g) = lookup(&i.members, m).or(default) {
            todo.push(g.to_string());
        }
    }
}

fn drops(k: &Kernel<'_>, st: &mut Store, t: &Ty, todo: &mut Vec<String>) {
    let p = k.program();
    let t = k.norm_ty(st, t);
    match &t {
        Ty::Tuple { elems, .. } => {
            for u in elems.iter() {
                drops(k, st, u, todo)
            }
        }
        Ty::Array { elem, .. } => drops(k, st, elem, todo),
        Ty::Named { name, .. } => {
            if k.has_drop_impl(st, &t)
                && let Some(g) = declared(&p.structs, name)
                    .and_then(|s| s.drop.as_ref())
                    .or_else(|| declared(&p.enums, name).and_then(|s| s.drop.as_ref()))
            {
                todo.push(g.clone());
            }
            if let Some(u) = k.cell_of(&t) {
                drops(k, st, &u, todo)
            } else if let Some(fields) = k.fields_of(st, &t) {
                for (_, u) in fields {
                    drops(k, st, &u, todo)
                }
            } else if let Some(vs) = k.variants(st, &t).or_else(|| k.union(st, &t)) {
                for (_, us) in vs {
                    for u in us {
                        drops(k, st, &u, todo)
                    }
                }
            }
        }
        Ty::Param { .. } | Ty::Assoc { .. } | Ty::Any { .. } => {
            todo.extend(p.structs.iter().filter_map(|s| s.drop.clone()));
            todo.extend(p.enums.iter().filter_map(|s| s.drop.clone()));
        }
        _ => {}
    }
}

fn target(k: &Kernel<'_>, st: &mut Store, f: &Target, todo: &mut Vec<String>) {
    match &f.callee {
        Callee::Fn { g } => {
            todo.push(g.to_string());
            if k.functions()
                .get(g)
                .is_some_and(|r| r.sig.intrinsic == Some(Intrinsic::Drop))
            {
                for t in f.types.iter() {
                    drops(k, st, t, todo)
                }
            }
        }
        Callee::Member { r#trait, m, .. } => {
            let known = match f.evidence.first() {
                Some(Ev::Impl { name, .. }) => Some(name.as_str()),
                _ => None,
            };
            members(k.program(), r#trait, m, known, todo);
        }
    }
}

/// Include cleanup on leaving a scope and calls in arms that never execute.
/// A function address by itself introduces no edge to the function body.
fn calls(
    root: Option<&str>,
    k: &Kernel<'_>,
    st: &mut Store,
    sig: &FnSig,
    body: &Stmt,
    todo: &mut Vec<String>,
) -> bool {
    let mut blocks = vec![body];
    while let Some(s) = blocks.pop() {
        match s {
            Stmt::Assign {
                r: RVal::CallPtr { .. },
                ..
            } => return false,
            Stmt::Assign {
                r: RVal::ArrayMade { f, .. },
                rest,
                ..
            } => {
                let Callee::Fn { g } = &f.callee else {
                    return false;
                };
                // Every run is checked as a root. Ordinary recursion is fine,
                // but a run edge back to the root closes a dependency cycle.
                if root.is_none() || root == Some(g.as_str()) {
                    return false;
                }
                todo.push(g.to_string());
                blocks.push(rest);
            }
            Stmt::Assign {
                r: RVal::Call { f, .. } | RVal::ArrayConst { f, .. },
                rest,
                ..
            }
            | Stmt::HoldCall { f, rest, .. }
            | Stmt::Enter { f, rest, .. } => {
                // A bound supplied by opening a trait value uses dynamic dispatch.
                if matches!(f.callee, Callee::Member { .. })
                    && let Some(Ev::Bound { recv, .. }) = f.evidence.first()
                {
                    let mut params = Vec::new();
                    super::kernel::ty_params_of(recv, &mut params);
                    if params
                        .iter()
                        .any(|n| !sig.type_params.iter().any(|q| q.name == *n))
                    {
                        return false;
                    }
                }
                target(k, st, f, todo);
                if matches!(s, Stmt::Enter { .. })
                    && let Some(exit) = k.exit_of(f, &[])
                {
                    target(k, st, &exit, todo)
                }
                blocks.push(rest);
            }
            Stmt::Var { rest, .. }
            | Stmt::Assign { rest, .. }
            | Stmt::LetE { rest, .. }
            | Stmt::Bind { rest, .. }
            | Stmt::Unpack { rest, .. }
            | Stmt::Destruct { rest, .. }
            | Stmt::Pack { rest, .. }
            | Stmt::Select { rest, .. }
            | Stmt::SelectVal { rest, .. }
            | Stmt::EndE { rest, .. }
            | Stmt::Clear { rest, .. }
            | Stmt::Hold { rest, .. }
            | Stmt::Release { rest, .. }
            | Stmt::OpenAny { body: rest, .. } => blocks.push(rest),
            Stmt::Case { arms, .. } => blocks.extend(arms.iter().map(|(_, (_, b))| b)),
            Stmt::CasePlace { arms, .. } => blocks.extend(arms.iter().map(|(_, b)| b)),
            Stmt::Join { body, rest, .. } | Stmt::Loop { body, rest, .. } => {
                blocks.push(body);
                blocks.push(rest)
            }
            Stmt::Ret { .. }
            | Stmt::RetPlaces { .. }
            | Stmt::Jump { .. }
            | Stmt::Continue { .. }
            | Stmt::Break { .. }
            | Stmt::Absurd { .. } => {}
        }
    }
    true
}

fn independent(k: &Kernel<'_>, st: &mut Store, f: &str, seen: &mut HashSet<String>) -> bool {
    let mut todo = vec![f.to_owned()];
    let p = k.program();
    while let Some(name) = todo.pop() {
        if seen.contains(&name) {
            continue;
        }
        let Some(row) = k.functions().get(&name) else {
            return false;
        };
        seen.insert(name);
        let sig = row.sig;
        if sig.c_abi {
            return false;
        }
        if let Some((_, body)) = row.body {
            if !calls(Some(f), k, st, sig, &body.read(), &mut todo) {
                return false;
            }
        } else {
            if !sig.intrinsic.as_ref().map_or(sig.erased, supplied) {
                return false;
            }
            for q in &sig.type_params {
                for b in &q.bounds {
                    if let Some(tr) = declared(&p.traits, &b.r#trait) {
                        for (m, _) in &tr.members {
                            members(p, &b.r#trait, m, None, &mut todo);
                        }
                    }
                }
            }
        }
    }
    true
}

pub(super) fn entry(
    k: &Kernel<'_>,
    st: &mut Store,
    f: &str,
    seen: &mut HashSet<String>,
) -> Option<Ty> {
    let (sig, _) = k.functions().runtime(f)?;
    if !sig.type_params.is_empty() || !sig.generic.is_empty() {
        return None;
    }
    instance(k, st, f, &Default::default(), seen)
}

pub(super) fn constant(k: &Kernel<'_>, st: &mut Store, g: &str, t: &Ty) -> bool {
    let Some((sig, Some(body))) = k.functions().runtime(g) else {
        return false;
    };
    !sig.c_abi
        && !sig.drop_def
        && sig.intrinsic.is_none()
        && !t.is_logical()
        && k.literal(st, t)
        && calls(None, k, st, sig, &body.read(), &mut Vec::new())
}

// Inspect the written arguments before normalizing projections or dropping
// unused arguments. A Closed witness still belongs to the caller's scope.
pub(super) fn closed(st: &Store, f: &Target) -> bool {
    fn args(st: &Store, ts: &[Ty], is: &[super::Tm], es: &[Ev]) -> bool {
        ts.iter().all(|t| ty(st, t))
            && is
                .iter()
                .all(|i| !i.any_var(st, &|_| true) && i.holes(st).is_empty())
            && es.iter().all(|e| match e {
                Ev::Impl {
                    types,
                    indices,
                    reqs,
                    ..
                } => args(st, types, indices, reqs),
                Ev::Bound { .. } => false,
            })
    }
    fn form(st: &Store, f: &super::Form) -> bool {
        use super::Form::*;
        match f {
            Plain => true,
            Snap { ty: t } | Model { ty: t } | Itself { ty: t } => ty(st, t),
            Parts { forms } => forms.iter().all(|x| form(st, x)),
        }
    }
    fn ty(st: &Store, t: &Ty) -> bool {
        match t {
            Ty::Param { .. }
            | Ty::Const {
                arg: Len::Param { .. },
            }
            | Ty::Array {
                len: Len::Param { .. },
                ..
            } => false,
            Ty::Ptr { target: t }
            | Ty::Static { target: t }
            | Ty::Slice { elem: t }
            | Ty::Array { elem: t, .. } => ty(st, t),
            Ty::Tuple { elems, .. } => elems.iter().all(|t| ty(st, t)),
            Ty::Named {
                args: ts,
                indices,
                evidence,
                ..
            }
            | Ty::Assoc {
                args: ts,
                indices,
                evidence,
                ..
            } => args(st, ts, indices, &evidence.0),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                params.iter().all(|t| ty(st, t)) && ty(st, ret)
            }
            Ty::Logical { ty: a, form: f } => !a.any_var(st, &|_| true) && form(st, f),
            Ty::Any {
                binders,
                logicals,
                body,
            } => {
                ty(st, body)
                    && logicals.iter().all(|l| !l.any_var(st, &|_| true))
                    && binders.iter().all(|(bs, _)| {
                        bs.iter().all(|e| {
                            e.1.iter().all(|t| ty(st, t)) && e.2.iter().all(|(_, t)| ty(st, t))
                        })
                    })
            }
            Ty::Int { .. }
            | Ty::Float { .. }
            | Ty::Bool
            | Ty::Char
            | Ty::Str
            | Ty::Never
            | Ty::Const { .. } => true,
        }
    }
    args(st, &f.types, &f.indices, &f.evidence)
}

pub(super) fn instance(
    k: &Kernel<'_>,
    st: &mut Store,
    f: &str,
    inst: &super::kernel::Inst,
    seen: &mut HashSet<String>,
) -> Option<Ty> {
    let (sig, body) = k.functions().runtime(f)?;
    body?;
    if sig.c_abi
        || sig.drop_def
        || !sig.needs.is_empty()
        || !sig.gives.is_empty()
        || sig.results != 0
    {
        return None;
    }
    match sig.params.as_slice() {
        [] => {}
        [
            (
                _,
                (
                    Mode::Shr,
                    t @ Ty::Named {
                        name,
                        indices,
                        evidence,
                        ..
                    },
                ),
            ),
        ] if indices.is_empty()
            && evidence.is_empty()
            && foreign_right(k.program(), t)
            && declared(&k.program().structs, name)?.root.as_deref() == Some("root.abort") => {}
        _ => return None,
    }
    let FnResult::Owned { ty } = &sig.ret else {
        return None;
    };
    let ty = k.subst_ty(st, inst, ty);
    let ty = k.norm_ty(st, &ty);
    if matches!(ty, Ty::Logical { .. }) || !independent(k, st, f, seen) {
        return None;
    }
    let mut roots = k.scoped(vec![]);
    roots.checking_roots = true;
    roots.reached = Default::default();
    roots.send(st, &ty).then_some(ty)
}

/// The data never gives a term to a proof. In particular an absent field
/// cannot be projected to manufacture its proof.
pub(super) fn shape(k: &Kernel<'_>, st: &mut Store, t: &Ty, d: &Datum) -> bool {
    let t = k.norm_ty(st, t);
    if let Datum::Proof { t: proof } = d {
        return matches!(&t, Ty::Logical{ty,..} if k.check(st,&[],proof,ty).is_ok());
    }
    let zero = k.no_bytes(st, &t);
    if zero || matches!(d, Datum::Absent) {
        return zero && matches!(d, Datum::Absent);
    }
    let each = |st: &mut Store, us: &[Ty], xs: &[Datum]| {
        us.len() == xs.len() && us.iter().zip(xs).all(|(u, x)| shape(k, st, u, x))
    };
    match d {
        Datum::Const { c } => const_ty(c).is_ok_and(|u| {
            u == match t {
                // Floats have no logical constants. Their data is the exact bit word.
                Ty::Float { width } => Ty::Int {
                    width,
                    signed: false,
                    size: false,
                },
                _ => t,
            }
        }),
        Datum::Address { .. } => k.datum(st, &t, d, false).is_ok(),
        Datum::Pointer { o } => {
            if !matches!(**o, Operand::FnAddr { .. } | Operand::StaticAddr { .. }) {
                return false;
            }
            let sig = FnSig {
                type_params: vec![],
                generic: vec![],
                params: vec![],
                needs: vec![],
                ret: FnResult::Owned { ty: t },
                result: "result".into(),
                gives: vec![],
                results: 0,
                c_abi: false,
                drop_def: false,
                erased: false,
                intrinsic: None,
                closed: vec![],
                module: None,
            };
            check_fn(
                k,
                st,
                &sig,
                &Stmt::Ret {
                    o: (**o).clone(),
                    gives: vec![],
                },
            )
            .is_ok()
        }
        Datum::Fields { xs } => {
            if let Some(u) = k.cell_of(&t) {
                return each(st, &[u], xs);
            }
            k.fields_of(st, &t)
                .is_some_and(|fs| each(st, &fs.into_iter().map(|(_, u)| u).collect::<Vec<_>>(), xs))
        }
        Datum::Variant { v, xs } => {
            matches!(t, Ty::Named { .. })
                && k.variants(st, &t)
                    .or_else(|| k.union(st, &t))
                    .is_some_and(|vs| vs.iter().any(|(w, us)| w == v && each(st, us, xs)))
        }
        Datum::Array { xs } => {
            matches!(&t,Ty::Array{elem,len:Len::Lit{n}} if *n==xs.len() as u64 && xs.iter().all(|x|shape(k,st,elem,x)))
        }
        Datum::Repeated { x } => {
            matches!(&t,Ty::Array{elem,len:Len::Lit{..}} if shape(k,st,elem,x))
        }
        Datum::Null | Datum::Empty => matches!(t, Ty::Ptr { .. }),
        Datum::Unwritten => k.slot_of(st, &t).is_some(),
        Datum::Within { .. } | Datum::Run { .. } | Datum::Proof { .. } | Datum::Absent => false,
    }
}

#[test]
fn float_data_requires_exact_unsigned_bits() {
    let p = Program::default();
    let k = Kernel::of_types(&p);
    let mut st = super::new_store();
    let mut accepts = |float, width, signed, size, bits| {
        shape(
            &k,
            &mut st,
            &Ty::Float { width: float },
            &Datum::Const {
                c: super::Const::Int {
                    value: super::Integer::new(false, bits).unwrap(),
                    width,
                    signed,
                    size,
                },
            },
        )
    };
    assert!(accepts(32, 32, false, false, 0x7fc12345));
    assert!(accepts(64, 64, false, false, 1 << 63));
    assert!(!accepts(64, 32, false, false, 0));
    assert!(!accepts(32, 32, true, false, 0));
    assert!(!accepts(32, 32, false, true, 0));
    assert!(!accepts(32, 32, false, false, 1 << 32));
}

#[test]
fn made_pointer_sentinels_and_repeats() {
    let p = Program::default();
    let k = Kernel::of_types(&p);
    let mut st = super::new_store();
    let ptr = Ty::Ptr {
        target: Box::new(Ty::Char),
    };
    let array = Ty::Array {
        elem: Box::new(ptr.clone()),
        len: Len::Lit { n: 2 },
    };
    for d in [Datum::Null, Datum::Empty] {
        assert!(!shape(&k, &mut st, &Ty::Char, &d));
        assert!(shape(&k, &mut st, &ptr, &d));
        let repeated = Datum::Repeated { x: Box::new(d) };
        assert!(shape(&k, &mut st, &array, &repeated));
        assert!(!shape(&k, &mut st, &ptr, &repeated));
    }
}
