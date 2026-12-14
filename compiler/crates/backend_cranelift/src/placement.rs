//! Local storage for straight-line Cranelift release bodies. The
//! existing layout proof decides which conversions forward their input.
//! This pass only decides where a verified value may live.
use super::abi;
use proverb_codegen::forward::Forward;
use proverb_erase::{Value as V, *};

/// Places outside `Stmt::operands` whose address or storage is used.
/// A slice can retain a pointer into its base even without a call.
fn address_inputs(v: &V, mut observe: impl FnMut(&Place)) {
    match v {
        V::Address(place) | V::Len(place, _) | V::Range(place, ..) => observe(place),
        V::Call(_, args) | V::CallPtr(_, args) => {
            for a in args {
                if let Arg::Shared(place) | Arg::Mutable(place) = a {
                    observe(place);
                }
            }
        }
        V::Load(l) => observe(&Place::local(*l)),
        _ => (),
    }
}

/// In straight-line release code, an unexposed scalar local can be
/// represented by its SSA value. Dereferencing a pointer observes the
/// pointee, not the address of the pointer itself.
pub(super) fn direct_scalars(p: &Program, f: &Function, forward: &Forward) -> Vec<Option<TypeId>> {
    let mut direct = f
        .locals
        .iter()
        .map(|l| abi::scalar(p, l.ty).map(|_| l.ty))
        .collect::<Vec<_>>();
    // A full, transparent wrapper used only to build an array can carry
    // its scalar payload straight to the element store. Never represent
    // an empty variant or an observed wrapper this way.
    let mut wrappers = false;
    for s in &f.statements {
        match s {
            Stmt::Block(_) | Stmt::End(_) | Stmt::Return(_) => (),
            Stmt::Assign(dst, v @ V::Enum(e, tag, _)) if forward.input(v).is_some() => {
                if let Some(x) = dst.as_local() {
                    let field = p.enums[*e].variants[*tag].fields[0];
                    if abi::scalar(p, field).is_some() {
                        direct[x.0] = Some(field);
                        wrappers = true;
                    }
                }
            }
            Stmt::Assign(..) => (),
            _ => return vec![],
        }
    }
    for a in &f.params {
        direct[a.local.0] = None;
    }
    for s in &f.statements {
        if wrappers {
            let mut observe = |place: &Place, element: bool| {
                if let Root::Local(l) = place.root
                    && (!element || !place.path.is_empty())
                    && direct[l.0].is_some_and(|t| t != f.locals[l.0].ty)
                {
                    direct[l.0] = None;
                }
            };
            let element = matches!(s, Stmt::Assign(_, V::Array(_) | V::ArrayRepeat(_)));
            for o in s.operands() {
                if let Some(place) = o.as_place() {
                    observe(place, element);
                }
            }
            if let Stmt::Assign(dst, v) = s {
                observe(dst, matches!(v, V::Enum(..)) && forward.input(v).is_some());
            }
        }
        let Stmt::Assign(_, v) = s else { continue };
        let require_address = |place: &Place| {
            if let Root::Local(l) = place.root
                && !matches!(place.path.first(), Some(Proj::Deref))
            {
                direct[l.0] = None;
            }
        };
        address_inputs(v, require_address);
    }
    direct
}

/// An assignment may save the previous value only to end it. The
/// checked cleanup, if any, is a separate operation. Omit a chain of
/// plain copies only when no result or address of the chain is read.
pub(super) fn unused_copies(f: &Function) -> Vec<bool> {
    if !f
        .statements
        .iter()
        .any(|s| matches!(s, Stmt::Assign(_, V::Use(Operand::Read(_)))))
    {
        return vec![];
    }
    fn index(live: &mut [bool], ix: Index) {
        if let Index::Local(l) | Index::Deref(l) = ix {
            live[l.0] = true;
        }
    }
    fn observe(live: &mut [bool], place: &Place) {
        if let Root::Local(x) = place.root {
            live[x.0] = true;
        }
        for step in &place.path {
            if let Proj::Element(ix) = step {
                index(live, *ix);
            }
        }
    }
    let mut from = vec![None; f.locals.len()];
    let mut live = vec![false; f.locals.len()];
    for a in &f.params {
        live[a.local.0] = true;
    }
    for s in &f.statements {
        if let Stmt::Assign(dst, v) = s {
            if let Some(x) = dst.as_local()
                && from[x.0].is_none()
                && let V::Use(Operand::Read(src)) = v
                && let Root::Local(y) = src.root
                && src.path.iter().all(|p| {
                    matches!(
                        p,
                        Proj::Field(_)
                            | Proj::Deref
                            | Proj::Payload { .. }
                            | Proj::Element(Index::Literal(_))
                    )
                })
            {
                from[x.0] = Some(y);
                continue;
            }
            observe(&mut live, dst);
            address_inputs(v, |p| observe(&mut live, p));
            if let V::Range(_, lo, hi) = v {
                index(&mut live, *lo);
                index(&mut live, *hi);
            }
        } else if !matches!(s, Stmt::Block(_) | Stmt::End(_) | Stmt::Return(_)) {
            return vec![];
        }
        for o in s.operands() {
            if let Some(place) = o.as_place() {
                observe(&mut live, place);
            }
        }
    }
    for i in 0..live.len() {
        if live[i] {
            let mut x = i;
            while let Some(y) = from[x] {
                if live[y.0] {
                    break;
                }
                x = y.0;
                live[x] = true;
            }
        }
    }
    from.iter()
        .zip(live)
        .map(|(src, used)| src.is_some() && !used)
        .collect()
}

/// Treat an ordinary copy and a verified representation identity
/// alike when comparing the lifetimes of two aggregate locals.
pub(super) fn copy_input<'a>(forward: &Forward, v: &'a V) -> Option<&'a Operand> {
    match v {
        V::Use(input) => Some(input),
        _ => forward.input(v),
    }
}

/// When addresses rule out whole-function placement, a layout identity
/// can still transfer an unexposed aggregate at its last use. A source
/// borrowed earlier can only back an immediate read of scalar fields.
/// In that case there is no intervening operation through the alias.
pub(super) fn aggregate_views(p: &Program, f: &Function, forward: &Forward) -> Vec<bool> {
    let Some(Stmt::Block(body)) = f.body.map(|id| &f.statements[id.0]) else {
        return vec![];
    };
    let aggregate = |x: LocalId| {
        matches!(
            p.types[f.locals[x.0].ty.0],
            Type::Struct(_) | Type::Array(..)
        )
    };
    let mut candidates = vec![];
    for (pos, id) in body.iter().enumerate() {
        match &f.statements[id.0] {
            Stmt::Assign(dst, v) => {
                if let Some(x) = dst.as_local()
                    && aggregate(x)
                    && let Some(y) = copy_input(forward, v)
                        .and_then(Operand::as_place)
                        .and_then(Place::as_local)
                    && x != y
                    && aggregate(y)
                {
                    candidates.push((x, y, pos));
                }
            }
            Stmt::End(_) | Stmt::Return(_) => (),
            _ => return vec![],
        }
    }
    if candidates.is_empty() {
        return vec![];
    }
    #[derive(Clone, Default)]
    struct Uses {
        first: Option<usize>,
        last: usize,
        writes: usize,
        exposed: bool,
    }
    let mut uses = vec![Uses::default(); f.locals.len()];
    for a in &f.params {
        uses[a.local.0].exposed = true;
        uses[a.local.0].writes = 1;
    }
    for (pos, id) in body.iter().enumerate() {
        let s = &f.statements[id.0];
        let mut note = |place: &Place, write: bool, exposed: bool| {
            if let Root::Local(l) = place.root {
                let u = &mut uses[l.0];
                u.first.get_or_insert(pos);
                u.last = pos;
                u.writes += usize::from(write);
                u.exposed |= exposed;
            }
        };
        for o in s.operands() {
            if let Some(place) = o.as_place() {
                note(place, false, false);
            }
        }
        if let Stmt::Assign(dst, v) = s {
            note(dst, true, false);
            address_inputs(v, |place| note(place, false, true));
        }
    }
    let mut views = vec![false; f.locals.len()];
    for (x, y, pos) in candidates {
        let dst = &uses[x.0];
        let src = &uses[y.0];
        if dst.writes != 1 || dst.first != Some(pos) {
            continue;
        }
        let transfer = !src.exposed && src.last == pos;
        let immediate = !dst.exposed
            && dst.last == pos + 1
            && scalar_reads(p, f, x, &f.statements[body[pos + 1].0]);
        views[x.0] = transfer || immediate;
    }
    views
}

/// All arguments are evaluated before entering the callee. Do not
/// forward a place or an aggregate that the callee could still read.
fn scalar_reads(p: &Program, f: &Function, x: LocalId, s: &Stmt) -> bool {
    let Stmt::Assign(_, V::Call(_, args)) = s else {
        return false;
    };
    args.iter().all(|a| match a {
        Arg::Value(Operand::Read(place)) if place.root == Root::Local(x) => {
            !place.path.is_empty() && abi::scalar(p, p.place_ty(f, place)).is_some()
        }
        Arg::Value(_) => true,
        _ => false,
    })
}
