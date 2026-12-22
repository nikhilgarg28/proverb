//! Inlining an element accessor must preserve the identity of its loan.
//! Inspect resolved locals, not method spelling or source text. The
//! implementation itself is checked normally, including its release proof.
use super::Env;
use proverb_typed::{self as t, ExprKind as E, Stmt};

fn local(e: &t::Expr, id: t::LocalId) -> bool {
    matches!(e.kind, E::Local(x) if x == id)
}

fn copied(e: &t::Expr, id: t::LocalId) -> bool {
    matches!(&e.kind, E::Use { mode: t::UseMode::Copy, place } if local(place, id))
}

/// Under the physical bound required by Core's Elem, the out-of-bounds
/// branch cannot execute. Every other runtime step must be the projection
/// and the return of that very loan. In particular no call, mutation or
/// re-evaluation of the index can disappear during specialization.
pub(super) fn element(f: &t::FnDecl) -> bool {
    let [base, index] = f.params.as_slice() else {
        return false;
    };
    let Some(body) = &f.body else { return false };
    let Some(E::Giving { value, entries }) = body.tail.as_deref().map(|e| &e.kind) else {
        return false;
    };
    if base.mode != f.ret_mode
        || index.mode != t::Mode::Val
        || entries
            .iter()
            .any(|e| !matches!(e, t::Entry::Given(p) if p.role == t::Role::Proof))
    {
        return false;
    }
    let Some((last, prefix)) = body.stmts.split_last() else {
        return false;
    };
    for stmt in prefix {
        match stmt {
            Stmt::Let {
                init: Some(init),
                els: None,
                ..
            } if init.role != t::Role::Runtime => {}
            Stmt::Expr(t::Expr {
                kind: E::If {
                    cond, els: None, ..
                },
                ..
            }) => {
                let E::Prim {
                    op: t::PrimOp::Ge,
                    args,
                    proof: None,
                } = &cond.kind
                else {
                    return false;
                };
                let [i, len] = args.as_slice() else {
                    return false;
                };
                if !copied(i, index.local)
                    || !matches!(&len.kind, E::Len {base: b} if local(b, base.local))
                {
                    return false;
                }
            }
            _ => return false,
        }
    }
    let Stmt::Let {
        pat,
        init: Some(init),
        els: None,
        ..
    } = last
    else {
        return false;
    };
    let t::PatKind::Bind {
        local: loan,
        mode,
        sub: None,
    } = &pat.kind
    else {
        return false;
    };
    let E::Index {
        base: receiver,
        index: i,
        via: None,
        proof: None,
    } = &init.kind
    else {
        return false;
    };
    matches!(
        (base.mode, mode),
        (t::Mode::Shr, t::BindMode::ByRef) | (t::Mode::Mut, t::BindMode::ByRefMut)
    ) && local(receiver, base.local)
        && copied(i, index.local)
        && local(value, *loan)
}

impl Env {
    pub(super) fn projects_element(&self, d: &t::TypedDecl, callee: &t::Callee) -> bool {
        let Some(m) = self.members.get(d.path_of(callee.item)) else {
            return false;
        };
        let Some(t::ImplRef::Impl { path, .. }) = callee.impls.first() else {
            return false;
        };
        self.impl_members
            .get(d.path_of(*path))
            .and_then(|members| members.get(&m.name))
            .is_some_and(|path| self.element_projections.contains(path))
    }
}

// A logical binding cannot add another runtime source of a loan.
// Its term or proof is still elaborated and checked normally.
fn after_logical_bindings(mut stmts: &[Stmt]) -> &[Stmt] {
    while let [
        Stmt::Let {
            init: Some(init),
            els: None,
            ..
        },
        rest @ ..,
    ] = stmts
        && init.role != t::Role::Runtime
    {
        stmts = rest;
    }
    stmts
}

/// A scoped pointer alone does not justify making a longer-lived reference.
/// Accept a sealed constructor only at the end of a projection of the
/// original reference. The ordinary loan checker still verifies bounds,
/// the accessor origins and separation of all simultaneous mutable loans.
/// No key is inferred from equality of models or addresses.
pub(super) fn reference(
    env: &Env,
    d: &t::TypedDecl,
    site: &t::Expr,
    exclusive: bool,
) -> Option<()> {
    use t::{BindMode, Mode, PatKind};
    let t::DeclKind::Fn(f) = &d.kind else {
        return None;
    };
    let parent = f.params.first()?;
    let key = |ty| {
        let t::Ty::Adt { indices, .. } = d.ty(ty) else {
            return None;
        };
        let [i] = indices.as_slice() else { return None };
        let E::Local(k) = d.term(*i).kind else {
            return None;
        };
        Some(k)
    };
    if parent.mode != Mode::Val || key(parent.ty)? != key(site.ty)? {
        return None;
    }
    let body = f.body.as_ref()?;
    // A failed split can return the parent after its borrow ends. On the
    // successful path the partition must leave the function immediately.
    let (body, scoped) = match body.stmts.as_slice() {
        [
            Stmt::Expr(t::Expr {
                kind: E::Block(inner),
                ..
            }),
        ] if exclusive => {
            let E::Variant { fields, .. } = &body.tail.as_deref()?.kind else {
                return None;
            };
            let [arg] = fields.as_slice() else {
                return None;
            };
            let E::Use {
                mode: t::UseMode::Move,
                place,
            } = &arg.kind
            else {
                return None;
            };
            if !local(place, parent.local) {
                return None;
            }
            (inner, true)
        }
        _ => (body, false),
    };
    let (first, rest) = body.stmts.split_first()?;
    let Stmt::Let {
        pat,
        init: Some(open),
        els: None,
        ..
    } = first
    else {
        return None;
    };
    let PatKind::Bind {
        local: base,
        mode,
        sub: None,
    } = pat.kind
    else {
        return None;
    };
    let E::Call { callee, args, .. } = &open.kind else {
        return None;
    };
    let [arg] = args.as_slice() else { return None };
    let op = d.path_of(callee.item);
    if exclusive {
        if op != "$ref_mut.deref_mut"
            || mode != BindMode::ByRefMut
            || !matches!(&arg.kind,E::Borrow{mode:Mode::Mut,place} if local(place,parent.local))
        {
            return None;
        }
    } else if op != "$ref.deref" || mode != BindMode::ByRef || !copied(arg, parent.local) {
        return None;
    }
    // Before the loans, a bounds guard may return None. An exclusive
    // partition comes from one accessor borrowing only this parent.
    let rest = after_logical_bindings(rest);
    let rest = match rest {
        [
            Stmt::Expr(t::Expr {
                kind: E::If { els: None, .. },
                ..
            }),
            rest @ ..,
        ] => after_logical_bindings(rest),
        _ => rest,
    };
    let mut loans = vec![];
    let mut tail = body.tail.as_deref()?;
    let rest = if scoped {
        let E::If {
            then, els: None, ..
        } = &tail.kind
        else {
            return None;
        };
        if !rest.is_empty() {
            return None;
        }
        tail = then.tail.as_deref()?;
        after_logical_bindings(&then.stmts)
    } else {
        rest
    };
    if exclusive {
        let [
            Stmt::Let {
                pat,
                init: Some(split),
                els: None,
                ..
            },
        ] = rest
        else {
            return None;
        };
        let E::Call {
            callee,
            args,
            needs,
        } = &split.kind
        else {
            return None;
        };
        // A split may also take a cut position. It must be a plain
        // by-value input to this function, never another source of loans.
        let [arg, extra @ ..] = args.as_slice() else {
            return None;
        };
        match extra {
            [] => {}
            [cut]
                if f.params.iter().skip(1).any(|p| {
                    p.mode == Mode::Val
                        && matches!(d.ty(p.ty), t::Ty::Int(t::IntTy::Usize))
                        && copied(cut, p.local)
                }) => {}
            _ => return None,
        }
        if !env.tuple_accessors.contains(d.path_of(callee.item))
            || !matches!(&arg.kind,E::Borrow{mode:Mode::Mut,place} if local(place,base))
            || needs.iter().any(|e| matches!(e, t::Entry::Perm { .. }))
        {
            return None;
        }
        let PatKind::Tuple(parts) = &pat.kind else {
            return None;
        };
        for part in parts {
            let PatKind::Bind {
                local: id,
                mode: BindMode::ByRefMut,
                sub: None,
            } = part.kind
            else {
                return None;
            };
            let E::Lend {
                exclusive: true,
                place,
                reference,
                body,
                ..
            } = &tail.kind
            else {
                return None;
            };
            if !local(place, id) || !after_logical_bindings(&body.stmts).is_empty() {
                return None;
            }
            loans.push(*reference);
            tail = body.tail.as_deref()?;
        }
    } else {
        if !rest.is_empty() {
            return None;
        }
        let E::Lend {
            exclusive: false,
            place,
            reference,
            body,
            ..
        } = &tail.kind
        else {
            return None;
        };
        if !matches!(&place.kind,E::Index{base:b,..}|E::IndexRange{base:b,..}|E::Field{base:b,..} if local(b,base))
            || !after_logical_bindings(&body.stmts).is_empty()
        {
            return None;
        }
        loans.push(*reference);
        tail = body.tail.as_deref()?;
    }
    if let E::Return(Some(value)) = &tail.kind {
        tail = value;
    } else if scoped {
        return None;
    }
    // A return proof changes neither the value nor its origin.
    if let E::Giving { value, entries } = &tail.kind {
        if entries
            .iter()
            .any(|e| !matches!(e, t::Entry::Given(p) if p.role == t::Role::Proof))
        {
            return None;
        }
        tail = value;
    }
    if let E::Variant { fields, .. } = &tail.kind {
        let [value] = fields.as_slice() else {
            return None;
        };
        tail = value;
    }
    let outputs = match &tail.kind {
        E::Tuple(es) => es.as_slice(),
        _ => std::slice::from_ref(tail),
    };
    if outputs.len() != loans.len() {
        return None;
    }
    let mut found = false;
    for (out, id) in outputs.iter().zip(loans) {
        found |= out.node == site.node;
        let E::Struct { fields, base: None } = &out.kind else {
            return None;
        };
        // Every field, including the captured shared model, must come
        // from the corresponding live subloan, exactly once and in order.
        if !fields.iter().all(|(name, expr)| {
            let E::Use { place, .. } = &expr.kind else {
                return false;
            };
            matches!(&place.kind,E::Field{base,field} if name==field && local(base,id))
        }) {
            return None;
        }
    }
    found.then_some(())
}
