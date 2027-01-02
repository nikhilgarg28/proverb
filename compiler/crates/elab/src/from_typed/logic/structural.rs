//! One lexicographic order for all unmeasured calls (logic.fn.total.nested).
use super::super::holes::{shift, unshift};
use super::super::visit::Visit;
use super::super::{OrderConflict, SourceError, SourceMessage, Unsupported};
use super::{Eliminator, R, Scope, Types, named_local, t, t_};
use proverb_core::chapter13::TmTree as Tm;
use std::sync::Arc;
use t::ExprKind as K;

#[derive(Clone, Copy, PartialEq)]
enum Change {
    Same,
    Smaller,
    Larger,
    Unknown,
}

struct Calls<'a> {
    d: &'a t::TypedDecl,
    params: &'a [t::LocalId],
    parts: Vec<(t::LocalId, usize)>,
    rows: Vec<(t::NodeId, Vec<Change>)>,
}

impl Calls<'_> {
    // Only follow edges of the recursive type itself. A binding at the
    // root stands for the whole parameter and is never a strict part.
    fn fields(&mut self, pat: &t::Pat, i: usize) {
        let mut field = |p: &t::Pat| {
            if p.ty == pat.ty {
                if let t::PatKind::Bind { local, .. } = p.kind {
                    self.parts.push((local, i));
                }
                self.fields(p, i);
            }
        };
        match &pat.kind {
            t::PatKind::Variant { fields, .. } => fields.iter().for_each(field),
            t::PatKind::Struct { fields, .. } => fields.iter().for_each(|(_, p)| field(p)),
            t::PatKind::Bind { sub: Some(sub), .. } => self.fields(sub, i),
            _ => {}
        }
    }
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
                        self.fields(&a.pat, i);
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
                        // Distinguish a constructor around the parameter
                        // from other changes only to explain a conflict.
                        _ if args.get(i).is_some_and(|arg| match &arg.kind {
                            K::Variant { fields, .. } => {
                                fields.iter().any(|f| named_local(f) == Some(*p))
                            }
                            K::Struct { fields, .. } => {
                                fields.iter().any(|(_, f)| named_local(f) == Some(*p))
                            }
                            _ => false,
                        }) =>
                        {
                            Change::Larger
                        }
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
    locals: &[t::LocalDecl],
) -> R<Vec<usize>> {
    let mut calls = Calls {
        d,
        params,
        parts: vec![],
        rows: vec![],
    };
    calls.block(b);
    let mut rows = calls.rows;
    let mut order = vec![];
    while !rows.is_empty() {
        let Some(i) = (0..params.len()).find(|&i| {
            rows.iter()
                .all(|(_, r)| matches!(r[i], Change::Same | Change::Smaller))
                && rows.iter().any(|(_, r)| r[i] == Change::Smaller)
        }) else {
            return Err(conflict(d, &rows, |i| &locals[params[i].0 as usize].name));
        };
        order.push(i);
        rows.retain(|(_, r)| r[i] == Change::Same);
    }
    Ok(order)
}

/// A call with no smaller argument fails on its own. Otherwise the
/// unresolved calls explain why no remaining parameter can go first.
fn conflict<'a>(
    d: &t::TypedDecl,
    rows: &[(t::NodeId, Vec<Change>)],
    parameter: impl Fn(usize) -> &'a str,
) -> Unsupported {
    let rows = match rows
        .iter()
        .rev()
        .find(|(_, r)| !r.contains(&Change::Smaller))
    {
        Some(row) => std::slice::from_ref(row),
        None => rows,
    };
    let mut calls = rows
        .iter()
        .map(|(node, row)| {
            let names = |changes: &[Change]| {
                row.iter()
                    .enumerate()
                    .filter(|(_, c)| changes.contains(c))
                    .map(|(i, _)| format!("`{}`", parameter(i)))
                    .collect::<Vec<_>>()
            };
            let smaller = names(&[Change::Smaller]);
            let other = names(&[Change::Unknown, Change::Larger]);
            let reason = match (&smaller[..], &other[..]) {
                ([], []) => "this call passes every parameter unchanged".into(),
                ([], _) => "no argument is a smaller part of its parameter".into(),
                ([x], [y]) => {
                    let change = if row.contains(&Change::Larger) {
                        "grows"
                    } else {
                        "changes"
                    };
                    format!("shrinks {x} and {change} {y}, so {x} must come before {y}")
                }
                _ => format!(
                    "a smaller argument ({}) must come before the other changes ({})",
                    smaller.join(", "),
                    other.join(", ")
                ),
            };
            (*node, reason)
        })
        .collect::<Vec<_>>();
    let name = d.path_of(d.path).rsplit("::").next().unwrap();
    let (node, primary) = calls
        .pop()
        .expect("a conflict has at least one unresolved call");
    Unsupported {
        node,
        file: None,
        internal: false,
        construct: "a recursive call that is not structural".into(),
        diagnostic: Some(SourceError {
            file: d.file,
            code: crate::codes::PROOF_NOT_FOUND.0,
            message: SourceMessage::StructuralOrder(Box::new(OrderConflict {
                name: name.into(),
                primary,
                others: calls,
            })),
            help: "Pass a smaller part at the first changed parameter in one fixed order, or give a measure.".into(),
        }),
    }
}

/// A split parameter is accompanied by a function that takes one handler
/// per constructor. It applies just the chosen handler to the fields and
/// their induction hypotheses. Each written match supplies its own handlers.
#[derive(Clone)]
pub(super) struct Selector {
    pub(super) param: usize,
    pub(super) at: usize,
    pub(super) general: Vec<usize>,
    pub(super) result: Tm,
}

fn over(domains: &[Tm], body: Tm, bind: fn(Tm, Tm) -> Tm) -> Tm {
    domains.iter().rev().fold(body, |b, d| bind(d.clone(), b))
}

impl Types<'_> {
    /// Nest recursors in descent order without distributing a source
    /// match across every constructor of every earlier parameter.
    /// For example, the step for a list xs and remaining parameter y is
    ///
    ///   let k = fun xs select y => ... select nilArm consArm ...
    ///   rec (k Nil (fun n c => n))
    ///       (fun h t ih => k (Cons h t) (fun n c => c h t ih)) xs y
    ///
    /// Only k contains the next recursor. Its xs is reconstructed because
    /// in a recursive call the original parameter would be the wrong list.
    pub(super) fn structural_body(
        &self,
        f: &t::FnDecl,
        order: &[usize],
        s: &mut Scope,
        body: &dyn Fn(&mut Scope) -> R<Tm>,
    ) -> R<Tm> {
        let Some((&p, later)) = order.split_first() else {
            return body(s);
        };
        let this = s.this.as_ref().expect("in a logic fn");
        // A selector has a fixed result type. Keep dependent telescopes
        // with the ordinary lowering, which specializes them in each arm.
        if this.selectors.is_empty()
            && this
                .domains
                .iter()
                .chain([&this.ret])
                .enumerate()
                .any(|(i, ty)| unshift(ty, i as u32).is_none())
        {
            return body(s);
        }
        let x = this.params[p];
        let general: Vec<_> = (this.logical..this.locals.len())
            .filter(|&j| {
                this.locals[j] != x
                    && !this
                        .selectors
                        .iter()
                        .any(|sel| this.params[sel.param] == this.locals[j])
            })
            .collect();
        let rest: Vec<_> = general.iter().map(|&j| this.domains[j].clone()).collect();
        let result = over(&rest, this.ret.clone(), t_::pi);
        let (path, adt, args) = self.adt_at(self.d.node, f.params[p].ty)?;
        let inst: Vec<_> = adt.params.iter().cloned().zip(args.clone()).collect();
        let whole = this.domains[this.logical + p].clone();
        let mut cases = vec![];
        let mut handlers = vec![];
        for (_, fields) in &adt.ctors {
            let mut ds: Vec<_> = fields.iter().map(|(_, ty)| ty.subst(&inst)).collect();
            ds.extend(std::iter::repeat_n(result.clone(), adt.own_fields(fields)));
            handlers.push(over(&ds, this.ret.clone(), t_::pi));
            cases.push(ds);
        }
        let select = over(&handlers, this.ret.clone(), t_::pi);
        let mut names = vec![Some(x), None];
        names.extend(general.iter().map(|&j| Some(this.locals[j])));
        let values: Vec<_> = names
            .iter()
            .flatten()
            .map(|&id| shift(&s.local_at(id).expect("function parameter in scope"), 1))
            .collect();
        let sel = Selector {
            param: p,
            at: s.binders.len() + 1,
            general,
            result: result.clone(),
        };
        s.this.as_mut().unwrap().selectors.push(sel);
        let inside = s.under_each(&names, |s| self.structural_body(f, later, s, body));
        s.this.as_mut().unwrap().selectors.pop();
        let k = t_::lam(
            whole.clone(),
            t_::lam(select.clone(), over(&rest, inside?, t_::lam)),
        );
        let k_ty = t_::pi(whole.clone(), t_::pi(select, result.clone()));

        let m = handlers.len();
        let minors = adt
            .ctors
            .iter()
            .zip(&cases)
            .enumerate()
            .map(|(i, ((ctor, fields), ds))| {
                let n = ds.len();
                let value = t_::apps(
                    self.env
                        .adt_const(path, &format!("{path}.{ctor}"), &args, None),
                    args.iter()
                        .cloned()
                        .chain((0..fields.len()).map(|j| t_::bound((n - 1 - j) as u32))),
                );
                let chosen = t_::apps(
                    t_::bound((m - 1 - i) as u32),
                    (0..n).map(|j| t_::bound((n + m - 1 - j) as u32)),
                );
                let selector = over(&handlers, chosen, t_::lam);
                over(
                    ds,
                    t_::apps(t_::bound(n as u32), [value, selector]),
                    t_::lam,
                )
            });
        let by = if adt.nested {
            Eliminator::Induction
        } else {
            Eliminator::Recursor
        };
        let rec = adt.eliminator(
            by,
            path,
            self.env.adt_levels(path, &args),
            self.scoped_level(&result),
        );
        let call = t_::apps(
            rec,
            args.iter()
                .cloned()
                .chain([t_::lam(whole, result)])
                .chain(minors)
                .chain(values),
        );
        Ok(Tm::LetE {
            ty: Arc::new(k_ty),
            value: Arc::new(k),
            body: Arc::new(call),
        })
    }
}
