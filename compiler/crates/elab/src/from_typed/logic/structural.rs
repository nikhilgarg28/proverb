//! One lexicographic order for all unmeasured calls (logic.fn.total.nested).
use super::super::visit::Visit;
use super::{named_local, t};
use t::ExprKind as K;

#[derive(Clone, Copy, PartialEq)]
enum Change {
    Same,
    Smaller,
    Unknown,
}

struct Calls<'a> {
    d: &'a t::TypedDecl,
    params: &'a [t::LocalId],
    parts: Vec<(t::LocalId, usize)>,
    rows: Vec<(t::NodeId, Vec<Change>)>,
}

impl<'a> Visit<'a> for Calls<'a> {
    fn tree(&self) -> &'a t::TypedDecl {
        self.d
    }
    fn ty(&mut self, _: t::TyId) {}
    fn call(&mut self, _: &'a t::Callee) {}
    fn unread(&mut self) {}

    fn expr(&mut self, e: &'a t::Expr) {
        match &e.kind {
            K::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                let root = named_local(scrutinee).and_then(|x| {
                    self.params
                        .iter()
                        .position(|p| *p == x)
                        .or_else(|| self.parts.iter().find(|(l, _)| *l == x).map(|p| p.1))
                });
                for a in arms {
                    let before = self.parts.len();
                    if let Some(i) = root {
                        let mut field = |p: &t::Pat| {
                            if let t::PatKind::Bind { local, .. } = p.kind
                                && p.ty == scrutinee.ty
                            {
                                self.parts.push((local, i));
                            }
                        };
                        match &a.pat.kind {
                            t::PatKind::Variant { fields, .. } => fields.iter().for_each(field),
                            t::PatKind::Struct { fields, .. } => {
                                fields.iter().for_each(|(_, p)| field(p))
                            }
                            _ => {}
                        }
                    }
                    self.exprs(&a.guard);
                    self.expr(&a.body);
                    self.parts.truncate(before);
                }
                return;
            }
            K::Call { callee, args, .. }
                if self.d.path_of(callee.item) == self.d.path_of(self.d.path) =>
            {
                let row = self
                    .params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| match args.get(i).and_then(named_local) {
                        Some(x) if x == *p => Change::Same,
                        Some(x) if self.parts.contains(&(x, i)) => Change::Smaller,
                        _ => Change::Unknown,
                    })
                    .collect();
                self.rows.push((e.node, row));
            }
            _ => {}
        }
        self.walk_expr(e);
    }
}

// A chosen parameter is unchanged in every call left to settle, so it
// cannot constrain the rest of the order.
pub(super) fn order(
    d: &t::TypedDecl,
    b: &t::Block,
    params: &[t::LocalId],
) -> Result<Vec<t::LocalId>, t::NodeId> {
    let mut calls = Calls {
        d,
        params,
        parts: vec![],
        rows: vec![],
    };
    calls.block(b);
    let mut rows = calls.rows;
    let mut order = vec![];
    while let Some((node, _)) = rows.last() {
        let Some(i) = (0..params.len()).find(|&i| {
            rows.iter().all(|(_, r)| r[i] != Change::Unknown)
                && rows.iter().any(|(_, r)| r[i] == Change::Smaller)
        }) else {
            return Err(*node);
        };
        order.push(params[i]);
        rows.retain(|(_, r)| r[i] == Change::Same);
    }
    Ok(order)
}

// Commute independent case splits so that the existing recursor for
// each parameter generalizes over the later parameters. Only lift a
// whole match on a parameter. No local from an enclosing arm is needed
// to evaluate its scrutinee or choose a constructor.
fn find(e: &t::Expr, x: t::LocalId) -> Option<&t::Expr> {
    match &e.kind {
        K::Block(b) => find(b.tail.as_deref()?, x),
        K::Match { scrutinee, arms } if named_local(scrutinee) == Some(x) => arms
            .iter()
            .all(|a| {
                a.guard.is_none()
                    && a.name.is_none()
                    && matches!(a.pat.kind, t::PatKind::Variant { .. } | t::PatKind::Wild)
            })
            .then_some(e),
        K::Match { arms, .. } => arms.iter().find_map(|a| find(&a.body, x)),
        _ => None,
    }
}

fn specialize(e: &mut t::Expr, node: t::NodeId, value: &t::Expr) {
    if e.node == node {
        *e = value.clone();
    } else {
        match &mut e.kind {
            K::Block(b) => {
                if let Some(t) = &mut b.tail {
                    specialize(t, node, value);
                }
            }
            K::Match { arms, .. } => {
                for a in arms {
                    specialize(&mut a.body, node, value);
                }
            }
            _ => {}
        }
    }
}

fn lift(e: &mut t::Expr, order: &[t::LocalId]) {
    let Some((x, later)) = order.split_first() else {
        return;
    };
    let Some(inner) = find(e, *x) else {
        return lift(e, later);
    };
    if inner.node != e.node {
        let mut outer = inner.clone();
        outer.ty = e.ty;
        if let K::Match { arms, .. } = &mut outer.kind {
            for a in arms {
                let mut branch = e.clone();
                specialize(&mut branch, outer.node, &a.body);
                a.body = branch;
            }
        }
        *e = outer;
    }
    if let K::Match { arms, .. } = &mut e.kind {
        for a in arms {
            lift(&mut a.body, later);
        }
    }
}

pub(super) fn reordered(body: &t::Block, order: &[t::LocalId]) -> t::Block {
    let mut b = body.clone();
    if let Some(e) = &mut b.tail {
        lift(e, order);
    }
    b
}
