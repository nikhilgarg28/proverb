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
    /// Whether `callee` is std's `Index::index` or `IndexMut::index_mut`,
    /// which `v[i]` calls, of an implementation known here.
    pub(super) fn indexes(&self, d: &t::TypedDecl, callee: &t::Callee) -> bool {
        matches!(
            d.path_of(callee.item),
            "std::ops::Index::index" | "std::ops::IndexMut::index_mut"
        ) && matches!(callee.impls.first(), Some(t::ImplRef::Impl { .. }))
    }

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
